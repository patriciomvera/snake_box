import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128652189450264) (lf 999906875724660804) (lf 90117)) (node (lf 58827831877675) (lf 9150566947541339553850) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745161) (lf 1130534360165761072) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 8560262109091584475156) (lf 1007667) (lf 1007667))) (node (node (lf 109960827576454) (lf 13422911560) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362477613) (lf 9150612001129799385178) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 7453160220494521352200) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 101165405175834) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 1026922976333217816) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1130488178797658132) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 8560172030501967134728) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 999910178688843850) (lf 3473717) (lf 3473717))) (node (node (lf 14966595743) (lf 119858310889516) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 134702926397502) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7231799298206673846292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 7969885243834116915238) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 864791188308672523) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 12885606464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044953874296242312) (lf 138001460625470) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056371) (lf 828752501456273430) (lf 2056371) (lf 2056371))) (node (node (lf 11610988677) (lf 9060532310) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 1103463281693196296) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 101165808287752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 101166076919844) (lf 3195149) (lf 3195149))) (node (node (lf 14228299908) (lf 116555078336536) (lf 14228299908) (lf 14228299908)) (node (lf 35738356244535) (lf 1130514567077117972) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 7010528450110397169700) (lf 3408193) (lf 3408193))) (node (node (lf 3422855203) (lf 9150422830154240180278) (lf 3422855203) (lf 3422855203)) (node (lf 14295802051) (lf 1103475378200330276) (lf 14295802051) (lf 14295802051)) (node (lf 8121032777) (lf 972865490375082004) (lf 8121032777) (lf 8121032777)) (node (lf 3391859) (lf 909828291610361904) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 900822189384204346) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 9150566955237920948296) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832722117) (lf 134704670638160) (lf 14832722117) (lf 14832722117)) (node (lf 16645021878) (lf 909828289865531414) (lf 16645021878) (lf 16645021878))) (node (node (lf 1433735) (lf 15301640203) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 1130512367248523272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 7305658325498614562824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408153) (lf 999890387479543846) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346069) (lf 15301640216) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327662) (lf 138001058545686) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7453340379872779288612) (lf 3457353) (lf 3457353))) (node (node (lf 6778363941) (lf 116560447045686) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 1130534359360454692) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176132714901618730) (lf 7305658332095684329492) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3441021) (lf 1044939579503476798) (lf 3441021) (lf 3441021)))) (node (node (node (lf 188423) (lf 900825487650652224) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 8634103163766457532500) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 6493920521460625080328) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 765699907918315546) (lf 1007707) (lf 1007707))) (node (node (lf 10805715081) (lf 954857684640038936) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184567) (lf 1103473177566429196) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 118759605141592) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539877081226) (lf 8633941012189639344172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 1130507970409906202) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568226422340206660) (lf 828753600296828940) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408215) (lf 7453277330577507614758) (lf 3408215) (lf 3408215))) (node (node (lf 100067236438150) (lf 8633941019886220738618) (lf 100067236438150) (lf 100067236438150)) (node (lf 40136939708425) (lf 1130507971483648042) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493358686254) (lf 972878684514615316) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 105557411430411) (lf 1071967774337515594) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 548875) (lf 819749693805658123) (lf 8781560015069509140550) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1053944574500454458) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 138001998348358) (lf 110514274869385) (lf 110514274869385)) (node (lf 13651140118577370775602) (lf 7453178242589612261398) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 221195) (lf 1026937269984591883) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 14630568026) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 8559964864919107715080) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 882790194729222170) (lf 3350935) (lf 3350935))) (node (node (lf 5704425491) (lf 954868679756480536) (lf 5704425491) (lf 5704425491)) (node (lf 105015911211163) (lf 1103472078591655956) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 8191246156226359771144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408183) (lf 127554087092304) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 134703731703882) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 6125012668180596998164) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 8191264187117543702566) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 125357211287616) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 1130512371275055172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 6494001593950499291158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253963) (lf 1106006) (lf 253963) (lf 253963)) (node (lf 20669939748) (lf 137999447818248) (lf 20669939748) (lf 20669939748)) (node (lf 9003002018649834406084) (lf 972865489569775624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 909817295420342308) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 125351037157400) (lf 47830836387863) (lf 47830836387863)) (node (lf 96111964126363120197550110) (lf 1130522263658627092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967062734) (lf 6124985642184786214924) (lf 14967062734) (lf 14967062734)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 8633941017687197483062) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 134702523777060) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 6125057704176870785044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375481) (lf 7305793455477668479024) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 981886982408585274) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 9150611991234194735176) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765605060) (lf 1130525566756962392) (lf 14765605060) (lf 14765605060)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 1106022) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1103500665089097736) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 8191102041038283653128) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 101166882226224) (lf 3195163) (lf 3195163))) (node (node (lf 10330573011789929414664) (lf 16643981336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 860289795624386718) (lf 1130514567211335702) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459491) (lf 7010456379322219577356) (lf 7181459491) (lf 7181459491)) (node (lf 3293515) (lf 8560181053094384680996) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642914) (lf 12214517814) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 134702523793446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764498763978) (lf 8191102047635353419796) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3383707) (lf 107764488208452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 14227914836) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 7305577260705321746440) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 6125057707475405668378) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 1116987273641295896) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 134702523580428) (lf 16644513974) (lf 16644513974)) (node (lf 5973286937) (lf 972878683709308936) (lf 5973286937) (lf 5973286937)) (node (lf 3195179) (lf 891817190561988670) (lf 3195179) (lf 3195179))) (node (node (lf 156132396138508) (lf 900814490319781932) (lf 156132396138508) (lf 156132396138508)) (node (lf 869299194305118368) (lf 137999044706330) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568226422339960868) (lf 7453277316283856453644) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3490139) (lf 891813892429758502) (lf 3490139) (lf 3490139))) (node (node (lf 7046750245) (lf 9150485882748046737466) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 1130525563669954602) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927409) (lf 7305793440084505690132) (lf 16040927409) (lf 16040927409)) (node (lf 116553869885451) (lf 999917876880851032) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688062918700) (lf 8191327255104513048646) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 900825484362317888) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906181) (lf 134704671424600) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007251) (lf 891800697216483350) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 1053958868151468043) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 15301656676) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 7010456377123196321800) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 7969903251635556663322) (lf 3547567) (lf 3547567))) (node (node (lf 172037) (lf 954873077803057176) (lf 172037) (lf 172037)) (node (lf 9224227824150619963546) (lf 1130494775867523092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 8191264170624869285896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 6272640672762163413028) (lf 3506491) (lf 3506491))) (node (node (lf 10805821584) (lf 136350985551916) (lf 10805821584) (lf 10805821584)) (node (lf 1613893) (lf 134704671227992) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 765699907515662356) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 8191327237512327004198) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7158066364012550996100) (lf 981884783653765174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 954873077937373256) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698537163) (lf 138001997496390) (lf 14698537163) (lf 14698537163)) (node (lf 2023543) (lf 7969741119849947774998) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 1130494775062216712) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 7305649318299359805448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 1044925284241702948) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546404981246148614) (lf 704536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691405495) (lf 134700913049622) (lf 106115691405495) (lf 106115691405495)) (node (lf 14966964382) (lf 7010429357724455305228) (lf 14966964382) (lf 14966964382)) (node (lf 3195205) (lf 855785095276511268) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 900819986804178998) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 1130507971080994852) (lf 15369674949) (lf 15369674949)) (node (lf 61030211084363) (lf 7453223277486374420500) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473785) (lf 7969885249331675054128) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 102263910350906) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 128656283091016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120959836651660) (lf 1130534363923857512) (lf 120959836651660) (lf 120959836651660)) (node (lf 136905775325369) (lf 8560199059796312801302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 15704342535) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 1130534357481406472) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 7453250292487068925960) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 96767761317936) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 8412535047308448284716) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 1130534358420930582) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 693631313797922828) (lf 15772442819) (lf 15772442819)) (node (lf 3293521) (lf 972867685371740196) (lf 3293521) (lf 3293521))) (node (node (lf 125355869642884) (lf 1026920777444524086) (lf 125355869642884) (lf 125355869642884)) (node (lf 927851487757353094) (lf 1130512369261789222) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742821) (lf 7453277320681902964756) (lf 7315742821) (lf 7315742821)) (node (lf 128651921014795) (lf 909835988728627270) (lf 128651921014795) (lf 128651921014795)))) (node (node (node (lf 1677795333) (lf 109960223178824) (lf 1677795333) (lf 1677795333)) (node (lf 16040468655) (lf 119853613269078) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8191020976244990836744) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 828753601236353050) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 100061329932312) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1130512367516958732) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354006204616) (lf 7453340364479616499720) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375405) (lf 972885282389688388) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 8412670155297269645356) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1130534358689366042) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 909804095912099852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375457) (lf 999900283486847014) (lf 3375457) (lf 3375457))) (node (node (lf 3288637449) (lf 9150539925943575281722) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 1130507971886301232) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973810352) (lf 8560181044298291658772) (lf 15973810352) (lf 15973810352)) (node (lf 9328836632) (lf 909831583702794302) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 999917870841004112) (lf 1335429)) (node (lf 129205167022243) (lf 8412670166292385923136) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044953874296258756) (lf 138004280049768) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023635) (lf 1044923084547358742) (lf 2023635) (lf 2023635))) (node (node (lf 3020038157) (lf 119855827861590) (lf 3020038157) (lf 3020038157)) (node (lf 483379) (lf 16643981414) (lf 483379) (lf 483379)) (node (lf 1531270608053633044) (lf 8559982879317617229832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 1044919782925271066) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 13422362648) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 138001058529300) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1044909887320621064) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277119) (lf 7453232293481722200100) (lf 3277119) (lf 3277119))) (node (node (lf 12886220944) (lf 837769592020877366) (lf 12886220944) (lf 12886220944)) (node (lf 11953940565910847266820) (lf 138004279853160) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047274569) (lf 882793497827508244) (lf 7047274569) (lf 7047274569)) (node (lf 3309935) (lf 972878685991010346) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 1053942377691824182) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 116561655005256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772377291) (lf 138002265931850) (lf 15772377291) (lf 15772377291)) (node (lf 7986798679) (lf 7453250300183650320406) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 14630469643) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 134702523547656) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470487) (lf 8560027915313891016712) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 891803996422455334) (lf 3227927) (lf 3227927))) (node (node (lf 100065692762246) (lf 14630469656) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372703) (lf 1130494776001740822) (lf 106115691372703) (lf 106115691372703)) (node (lf 23623090256) (lf 666609716033650700) (lf 23623090256) (lf 23623090256)) (node (lf 3227975) (lf 972878685588357156) (lf 3227975) (lf 3227975))) (node (node (lf 303139) (lf 8412670160794827784246) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 134701180911652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 8560027921910960783380) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 1116994971498381370) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1117009263874195540) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 5534689829625983565832) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521802424) (lf 8191327228716233981974) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 16644104312) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1130488178260787212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 7453277314084833198088) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522845) (lf 107764488863812) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 8412553061706957799468) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 1130496975293464602) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520101) (lf 792721504743063564) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424597) (lf 828755801064947750) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952352403462) (lf 9150639002936354357302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1130525563401519142) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999)) (node (lf 100064618266648) (lf 1044943977549987910) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 79174032212100) (lf 1053952273028038728) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 15301640278) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252492816) (lf 6124994647185017716744) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 137455329837244) (lf 7453277323980437848090) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14161191059) (lf 12214255640) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1130525561656688652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644776136) (lf 7453367386077380771848) (lf 16644776136) (lf 16644776136)) (node (lf 3309873) (lf 972886381901316166) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 94564845797420) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 138000119103530) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 720658413683654676) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 882796791798988838) (lf 3514795) (lf 3514795))) (node (node (lf 1333122667527847972) (lf 1116994970223034426) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259970569) (lf 138000521101360) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 972858889278717972) (lf 974931) (lf 974931)) (node (lf 125353654517784) (lf 8560181070686570725444) (lf 125353654517784) (lf 125353654517784)))))) (node (node (node (node (node (lf 155653) (lf 136348502523928) (lf 1044942872669454404) (lf 155653)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485861384) (lf 134702926594110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811091) (lf 6051225692985136201750) (lf 811091) (lf 811091))) (node (node (lf 109960827576452) (lf 116557292945492) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 675614716265152520) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 999900282681540634) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 1053944574500093976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 134700913033236) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 7453376393276635529224) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506485) (lf 1044946174962630730) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 1026915279886385196) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 138001461280830) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7305586274501646270484) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 8560181054193896308774) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 900819990092513334) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 119859653066816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 1130525565012131902) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7453223278585886048278) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 128652189450326) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 1130484879457419272) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 891800696276959240) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 855774099891798052) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 1053958868151468056) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 134700107169812) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376087639) (lf 5682263784414951669772) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 7453250307880231714852) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 1130496975964553252) (lf 15369543875) (lf 15369543875)) (node (lf 13282196222757368004680) (lf 999887088139354132) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506547) (lf 972878686393663536) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483200005) (lf 954865381221548043) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 119860189937736) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 138003608223824) (lf 13624713357) (lf 13624713357)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 15301959780) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1103492968507588616) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7453232278088559411208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 1044926383753330726) (lf 3424537) (lf 3424537))) (node (node (lf 48929945346057) (lf 835608) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327646) (lf 1130507970141470742) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806339) (lf 5682272791614206427148) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 882795692287361060) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 981884780365398070) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151012419) (lf 1130496976098770982) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962059) (lf 7453232284685629177876) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473789) (lf 1071961177267748926) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 900825483422728203) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 9150611997831264501844) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 828743704423596040) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 101165808435226) (lf 1007675) (lf 1007675))) (node (node (lf 11879456905) (lf 1026915279751708696) (lf 11879456905) (lf 11879456905)) (node (lf 12886417590) (lf 1130494775330652172) (lf 12886417590) (lf 12886417590)) (node (lf 48933972287513) (lf 891813890416492552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3408169) (lf 122058140024926) (lf 3408169) (lf 3408169))) (node (node (lf 1812111373) (lf 105564659515436) (lf 1812111373) (lf 1812111373)) (node (lf 106115557105825) (lf 1130511268944838682) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568226422340206628) (lf 7453232280287582666764) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359067) (lf 7969786164642314584102) (lf 3359067) (lf 3359067))) (node (node (lf 819750800901554310) (lf 105565599039546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1130512369530224682) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 999900282278887444) (lf 16040943823) (lf 16040943823)) (node (lf 109960223064088) (lf 118759604551760) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 286739) (lf 819749699509993516) (lf 972886377069412422) (lf 286739)) (node (lf 90068884532267569981440010) (lf 12483084346) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906183) (lf 138002266783818) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023669) (lf 738678309885607958) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1026937272601968724) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 128657491050586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 720660611901636616) (lf 14698569923) (lf 14698569923)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479))) (node (node (lf 204821) (lf 1026926274868150296) (lf 204821) (lf 204821)) (node (lf 102816351084699) (lf 738671711003901972) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 8560181037701221892104) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522871) (lf 999917875270238296) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 11543560236) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 138002266587210) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 7453178241490100633620) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309929) (lf 8560199068592405823526) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 100064618528822) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 12885737536) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328519692063694858) (lf 1130525565414785092) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 704523) (lf 647179) (lf 647179)) (node (lf 20669939732) (lf 1103472077786349576) (lf 20669939732) (lf 20669939732)) (node (lf 9003002018649834406036) (lf 999887087334047752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 90170691551268) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 6845808664) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732417495893935505438) (lf 1103503964429336596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610177917086) (lf 6272559594774731063308) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 9150449851752004452406) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 101166076616740) (lf 13490495621) (lf 13490495621)) (node (lf 16712016073) (lf 6493992585651732906004) (lf 16712016073) (lf 16712016073)) (node (lf 3408249) (lf 882802289357127728) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 981886979388424203) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 125357748158536) (lf 103915460010125) (lf 103915460010125)) (node (lf 120959836651660) (lf 1130534362850115672) (lf 120959836651660) (lf 120959836651660)) (node (lf 206716307046488) (lf 909809593470238742) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7600842271574581133446) (lf 835595) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 1130522262853320712) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 8560036922513145774088) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 882802294725836848) (lf 3244315) (lf 3244315))) (node (node (lf 1261056275853246472) (lf 7084369473998944649260) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1581121) (lf 137998776270870) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 7231817308207136849932) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 909817290051633188) (lf 3178833) (lf 3178833))) (node (node (lf 1026915284114751620) (lf 8634058111277509328950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 101166210834470) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1126030764498763946) (lf 8560036929110215540756) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 100064618266635) (lf 972885284000301124) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1368199) (lf 1053947873035026443) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 9150639019429028773972) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 7453151213295266594824) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 6493992588950267789338) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 11543085080) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1103486371706159116) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901657) (lf 999900281473581064) (lf 8120901657) (lf 8120901657)) (node (lf 3244331) (lf 909831589071503422) (lf 3244331) (lf 3244331))) (node (node (lf 19059081228) (lf 9150485875051465343020) (lf 19059081228) (lf 19059081228)) (node (lf 869299194305052832) (lf 1130522264061280282) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474425541) (lf 909828289194442764) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539291) (lf 909828290939273254) (lf 3539291) (lf 3539291))) (node (node (lf 3288653833) (lf 109963645616186) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964745) (lf 1130531061228175402) (lf 48933166964745) (lf 48933166964745)) (node (lf 1949928) (lf 882786896194338836) (lf 1949928) (lf 1949928)) (node (lf 116557561364504) (lf 1044953873154637912) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1106053) (lf 954857688331354156) (lf 8560262136579375169606) (lf 1106053)) (node (lf 129204227498147) (lf 8412616123096857378880) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502109321) (lf 138003206307928) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 909815095725998102) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 1053958870366240852) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 9150639028225121796196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 7231817306008113594376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 8191264180520473935898) (lf 3383707) (lf 3383707))) (node (node (lf 696341) (lf 109956934729752) (lf 696341) (lf 696341)) (node (lf 9224218816401005428890) (lf 1130496974890811412) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 8560199052099731406856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522875) (lf 6494001601647080685604) (lf 3522875) (lf 3522875))) (node (node (lf 12886220958) (lf 7084387493895012302902) (lf 12886220958) (lf 12886220958)) (node (lf 55531042054213) (lf 138003206111320) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 792721505279934484) (lf 7047274597) (lf 7047274597)) (node (lf 3342701) (lf 828759099868315690) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1089541) (lf 1026920779927552054) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 8412670170690432434248) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772278987) (lf 1103500669249847366) (lf 15772278987) (lf 15772278987)) (node (lf 8121147495) (lf 8191102048734865047574) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 1130496974085505032) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 7453223270889304653832) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 1071946882005975076) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 1026940568519524376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 137999447932950) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610177917086) (lf 7231790286609372577804) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227973) (lf 891813892295540772) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 900819987877920822) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 1103490771363348516) (lf 14295801989) (lf 14295801989)) (node (lf 61030211084331) (lf 738671708118220820) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506553) (lf 8560181059691454447664) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 1053944574500093963) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 136352864600136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14765555852) (lf 5460866824533992112136) (lf 14765555852) (lf 14765555852)) (node (lf 136904835801273) (lf 972859988790345750) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 15704580202) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 1103463281961631756) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 8781415865796572561416) (lf 5973401625) (lf 5973401625)) (node (lf 3440925) (lf 972874287273410608) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 9150404810258172526636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 137999447965722) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 738678309214519308) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 999889283538616356) (lf 3342673) (lf 3342673))) (node (node (lf 6912532515) (lf 8634103147273783115830) (lf 6912532515) (lf 6912532515)) (node (lf 109964519030918) (lf 1130514568285077542) (lf 109964519030918) (lf 109964519030918)) (node (lf 7315742765) (lf 792714903646765076) (lf 7315742765) (lf 7315742765)) (node (lf 94567060045848) (lf 108863999836230) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1677860873) (lf 981894679258415176) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 1053962166686400598) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 8559955857719852957704) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 7453232287984164061210) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 1026920777309929496) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 134699570298892) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564360392) (lf 8191210127429340741640) (lf 14564360392) (lf 14564360392)) (node (lf 3457325) (lf 999906880153960516) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 8634031084182186917932) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 137999716450340) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 8560199054298754662412) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3408225) (lf 1044936279760633894) (lf 3408225) (lf 3408225))) (node (node (lf 7046832165) (lf 116560715481146) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 1130512369932877872) (lf 44535120437257) (lf 44535120437257)) (node (lf 1900720) (lf 909808493958610964) (lf 1900720) (lf 1900720)) (node (lf 119852807421963) (lf 8191264200311683235902) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1044953867785797712) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8634031095177303195712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972888033719779464) (lf 138004682702958) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 6125057705276382412822) (lf 2023603) (lf 2023603))) (node (node (lf 9887652990688889487364) (lf 119852807929867) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 738678308946083848) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 747687708834709540) (lf 3260681) (lf 3260681))) (node (node (lf 14228299922) (lf 116554004594712) (lf 14228299922) (lf 14228299922)) (node (lf 12953559213) (lf 1103486372243030036) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 8191327221019652587528) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 7969741127546529169444) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 8043618185729653817398) (lf 1335331) (lf 1335331)) (node (lf 13490495683) (lf 138004682506350) (lf 13490495683) (lf 13490495683)) (node (lf 66527500738633) (lf 891800697082265620) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 909820588586516522) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630585349) (lf 1116992772475125814) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 1053952271081717832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 129207314800843) (lf 1130525565817438282) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798647) (lf 7453277321781414592534) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 14630871130) (lf 1433739) (lf 1433739)) (node (lf 65425170161687) (lf 138001058430984) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 6272640657369000624136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 909818394931970086) (lf 3277079) (lf 3277079))) (node (node (lf 100066162565254) (lf 125351171489816) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911309487) (lf 1130496975025029142) (lf 105015911309487) (lf 105015911309487)) (node (lf 23623041104) (lf 7969660049559096819724) (lf 23623041104) (lf 23623041104)) (node (lf 3260743) (lf 999900283352629284) (lf 3260743) (lf 3260743))) (node (node (lf 368677) (lf 954863183406465078) (lf 368677) (lf 368677)) (node (lf 1630279) (lf 137999715794980) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 6494001592850987663380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 891817192172601406) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 14227783764) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 720657313366704136) (lf 6376005711) (lf 6376005711)) (node (lf 1121530463204868280) (lf 8560262110191096102934) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 134700912967692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 792708306576998408) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 108864000491590) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 9150422824656682041388) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 1130500273828397082) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430971941) (lf 101165808320524) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490133) (lf 7453250308979743342630) (lf 3490133) (lf 3490133))) (node (node (lf 819750800901554310) (lf 128655075131446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 891813891221798932) (lf 61030076833871) (lf 61030076833871)) (node (lf 100064886702104) (lf 1071965575314260038) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 900799099506311300) (lf 1117002667811340360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 835670) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 882806692369694746) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 900822184887795736) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 1130534357749841932) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354006204616) (lf 882780299124572168) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375413) (lf 999907979665588294) (lf 3375413) (lf 3375413))) (node (node (lf 10805829787) (lf 1053936877918928940) (lf 10805829787) (lf 10805829787)) (node (lf 97322144410151951708749891) (lf 138000521756720) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099005867796758692) (lf 6124994653782087483412) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391845) (lf 7969876236634862157862) (lf 3391845) (lf 3391845))) (node (node (lf 1333122666856742920) (lf 12482953274) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333810761) (lf 1103500667773452336) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 1044916484390387732) (lf 974899) (lf 974899)) (node (lf 9060532248) (lf 909834882237677636) (lf 9060532248) (lf 9060532248)))))) (node (node (node (node (node (lf 286725) (lf 136347495104523) (lf 8560262135479863541828) (lf 286725)) (node (lf 90067113590792198824411146) (lf 1026922976467779642) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 138001461477438) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 6125012669280108625942) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 116557561380948) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1053962166686498906) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 7969669054559328321544) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 7453340374375221149722) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1116994970222805016) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 87970863341588) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 891787498379329544) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522869) (lf 1071967772726902858) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 8634103141776224976940) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 134703463268422) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 7453160227091591118868) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359079) (lf 909818389563260966) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 900819990360948790) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1026926275002662976) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1130531062570352702) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 738672807629848598) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 136348502523990) (lf 139275) (lf 139275)) (node (lf 12550824083) (lf 1130485978969063432) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 909815094786473992) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293453) (lf 882795697656070180) (lf 3293453) (lf 3293453))) (node (node (lf 47830433718291) (lf 1117009263874179096) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638576148527) (lf 137998642053140) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 720657313635139596) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473729) (lf 828759099465662500) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 7379562420672666271798) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1103478676735262756) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016101) (lf 1044923084413141012) (lf 16712016101) (lf 16712016101)) (node (lf 3539315) (lf 1044936280431722544) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630683653) (lf 954865384912748602) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 1026930673049174088) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832722061) (lf 138004279394384) (lf 14832722061) (lf 14832722061)) (node (lf 1693419988264484952) (lf 999900282413105174) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433759) (lf 128652189450342) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1130514566271811592) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 747672310303211528) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 891806195445710890) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 1117021358502264856) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299262110) (lf 1130511268676403222) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 891802891542118436) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 1053942375477067830) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 1103478676869480486) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 747678907372978196) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506557) (lf 891820490707484740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 954868679756480523) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7010429355525432049672) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 891800697484918810) (lf 2056427) (lf 2056427))) (node (node (lf 11879587985) (lf 94564845453336) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 1130496974353940492) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 909828288926007304) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522857) (lf 127555698163816) (lf 3522857) (lf 3522857))) (node (node (lf 19059130388) (lf 7822320301741961707564) (lf 19059130388) (lf 19059130388)) (node (lf 106115288670369) (lf 1130512368456482842) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134550210374361710628) (lf 828755799320117260) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835))) (node (node (lf 3288653861) (lf 7822320309438543102010) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874311) (lf 1130514568553513002) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 1044936278552674324) (lf 16040943791) (lf 16040943791)) (node (lf 109960491499544) (lf 122058139484240) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 999907975236288582) (lf 548883)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 16443179088) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056437) (lf 747685509140365334) (lf 2056437) (lf 2056437))) (node (node (lf 614411) (lf 116557293076564) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 6125012661583527231496) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 7453376403172240179226) (lf 3449251) (lf 3449251))) (node (node (lf 5704458261) (lf 1053947873035026456) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 1130493676355878932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 8781541966586139164680) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 1044953871544025176) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 9150638997438796218412) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 16442982480) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 738678309751390228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359083) (lf 8781559997477323096102) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 100064886964278) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 128655746220096) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 1130534361507938372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 7453232285785140805654) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 1138774) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 1130493675550572552) (lf 169328146415636) (lf 169328146415636)) (node (lf 9002984002601856041108) (lf 1044923083607834632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 972867690203643940) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 128649974693912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 1130534358286712852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967062686) (lf 6493920523659648335884) (lf 14967062686) (lf 14967062686)) (node (lf 3457347) (lf 792723699739787300) (lf 3457347) (lf 3457347))) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 138001058660388) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080077512) (lf 828752501322055700) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424633) (lf 7969876242132420296752) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 981886982677020730) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 1117002666804559944) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13557596300) (lf 1130531064717836382) (lf 13557596300) (lf 13557596300)) (node (lf 136905775456473) (lf 7969903249436533407766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 1138790) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 1130525561388253192) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 8781397851398063046664) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 891809493980594224) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1130525562327777302) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 8560199067492894195748) (lf 3211601) (lf 3211601))) (node (node (lf 125355399856260) (lf 9150566945342316298294) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 138001058676774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498567338) (lf 7453250299084138692628) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 109960223064075) (lf 999906881764573252) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1630343) (lf 1116998270033264704) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 666607517010395144) (lf 14966972619) (lf 14966972619)) (node (lf 25502367852) (lf 7010501423015074758682) (lf 25502367852) (lf 25502367852))) (node (node (lf 1812111379) (lf 837769590141796376) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 1130507969470382092) (lf 16644571321) (lf 16644571321)) (node (lf 66526426767385) (lf 1044936277747367944) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260715) (lf 891820489096872004) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1130525562596212762) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425509) (lf 972878683977744396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 101166210482214) (lf 3277151) (lf 3277151))) (node (node (lf 7046832167) (lf 8412670162993851039802) (lf 7046832167) (lf 7046832167)) (node (lf 57729259986953) (lf 1130534359763107882) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973810352) (lf 891794095449096212) (lf 15973810352) (lf 15973810352)) (node (lf 9060401176) (lf 1044957171689521246) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 1138821) (lf 94567328825388) (lf 8560289158177139441734) (lf 1138821)) (node (lf 129205167038635) (lf 9150485886046581620800) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 138003608961118) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056439) (lf 972865490509299734) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 14228185172) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 7453178234893030866952) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 8560199061995336056858) (lf 3178761) (lf 3178761))) (node (node (lf 5704425477) (lf 1026930672914726936) (lf 5704425477) (lf 5704425477)) (node (lf 9224227823600260169882) (lf 1130500273425743892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 972852292208951304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211583) (lf 828753601907441700) (lf 3211583) (lf 3211583))) (node (node (lf 105563922088080) (lf 7379535399074901999670) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953868501719538221060) (lf 134705073881182) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 101165808386068) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162479) (lf 7453277332776530870314) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 100064618659894) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 8634031099575349706824) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 1130525565549002822) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 8560036930209727168534) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 14630469639) (lf 1433745) (lf 1433745)) (node (lf 34638307680279) (lf 1103478674856214536) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 738665111048454152) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 792724804620124198) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 1053962166686400536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 1103472078725873686) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376071249) (lf 7305577262904345001996) (lf 6376071249) (lf 6376071249)) (node (lf 3162439) (lf 909828290805055524) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 9150485880549023481910) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1130512369127571492) (lf 15369543813) (lf 15369543813)) (node (lf 59930564976683) (lf 7969732111551181389844) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 8560199074089963962416) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 1053944576715079738) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1026937269984608340) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 720652915320127496) (lf 1695823) (lf 1695823)) (node (lf 1121531563521933528) (lf 999881586957221910) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473609) (lf 15704342539) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1130484879725854732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 828759097586614280) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473693) (lf 1044931881311469616) (lf 3473693) (lf 3473693))) (node (node (lf 120409073901723) (lf 100067101294636) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421873) (lf 1130493676758532122) (lf 106115691421873) (lf 106115691421873)) (node (lf 1053967672365564066) (lf 747685508469276684) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3375445) (lf 8191327236412815376420) (lf 3375445) (lf 3375445))) (node (node (lf 6912598055) (lf 125356540198966) (lf 6912598055) (lf 6912598055)) (node (lf 113263121064070) (lf 137999850012710) (lf 113263121064070) (lf 113263121064070)) (node (lf 7315693613) (lf 7969786154746709934100) (lf 7315693613) (lf 7315693613)) (node (lf 94560952975371) (lf 972886383511928902) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 4899151881) (lf 1026930675263766600) (lf 4899151881) (lf 4899151881)) (node (lf 12819226795) (lf 14630469718) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 720658412878348296) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 828755800259641370) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 100062403674136) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 137998105182220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16644776148) (lf 8560145008904202862600) (lf 16644776148) (lf 16644776148)) (node (lf 3522861) (lf 1044942876427747396) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 134701315784742) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 8781559983183671934988) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993))) (node (node (lf 7046733833) (lf 981886979388653626) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 1103492971191943216) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007735) (lf 8191264177221939052564) (lf 1007735) (lf 1007735)) (node (lf 119856096296984) (lf 891820483728162884) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 1138823) (lf 837769590141796363) (lf 1044957166320730192) (lf 1138823)) (node (lf 8633859947400709554314) (lf 116561118134336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1130512370872401982) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056419) (lf 6272631657866327261206) (lf 2056419) (lf 2056419))) (node (node (lf 9731940485) (lf 119856096297046) (lf 9731940485) (lf 9731940485)) (node (lf 12550856883) (lf 1103458883646619656) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 747685508200841224) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 765702107344224292) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 981901273039798296) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565801365676) (lf 1130507970007253012) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810651) (lf 8560262102494514708488) (lf 1810651) (lf 1810651)) (node (lf 3326271) (lf 6494019616045590200356) (lf 3326271) (lf 3326271))) (node (node (lf 2617548835) (lf 837769593094619190) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 1103473179177041956) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032805) (lf 909815095591780372) (lf 8121032805) (lf 8121032805)) (node (lf 3482023) (lf 7969903260431649685546) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1117002666804428872) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 1130531063375659082) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 1130507969201946632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 828753600028393480) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 91270203179046) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 1053967664244621336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 1130500273559961622) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 1044936279626416164) (lf 3293511) (lf 3293511))) (node (node (lf 6778363941) (lf 8634031089679745056822) (lf 6778363941) (lf 6778363941)) (node (lf 43435608825923) (lf 1103503965503078436) (lf 43435608825923) (lf 43435608825923)) (node (lf 109412288176133265261609034) (lf 828753600833699860) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391869) (lf 909831590682116158) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 12482723851) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 8412697198885266473044) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 6051198663690790535176) (lf 7449747535) (lf 7449747535)) (node (lf 2056315) (lf 738678310154043418) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 137999447851020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 7969786148149640167432) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 111063023747146) (lf 3227943) (lf 3227943))) (node (node (lf 981886983952621706) (lf 102266124582956) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691323553) (lf 134702523695130) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 891800696545394700) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 828759099599880230) (lf 3539285) (lf 3539285))) (node (node (lf 95668720124038) (lf 136351656640566) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933166964805) (lf 1130500274902138922) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833839) (lf 909828289731313684) (lf 61030076833839) (lf 61030076833839)) (node (lf 102258473893899) (lf 111063023091786) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 900799099506311300) (lf 1117002668079775816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 15704342614) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 828744803935240200) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 954865381221548056) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 675621316220600340) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 1044943975939375174) (lf 3391797) (lf 3391797))) (node (node (lf 10805829783) (lf 1116987273641639980) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 16443179168) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 6272568606372032331796) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 7453376409769309945894) (lf 3424613) (lf 3424613))) (node (node (lf 1333122667527831560) (lf 8412697184591615311930) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933703852041) (lf 1130522265537675312) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007715) (lf 1071938082557263892) (lf 1007715) (lf 1007715)) (node (lf 9328967704) (lf 8560199085085080240196) (lf 9328967704) (lf 9328967704)))))) (node (node (node (node (node (lf 548869) (lf 1105944) (lf 8560289157077627813956) (lf 548869)) (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 138001864130628) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 828747003898052630) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1026937272333533268) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 1117012562409209946) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7453367395972985421850) (lf 3318163) (lf 3318163))) (node (node (lf 172051) (lf 12482723864) (lf 172051) (lf 172051)) (node (lf 105015911276699) (lf 137999447916564) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 7969885227341442498568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3359031) (lf 118757993939024) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 138001998151750) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 675621313334919188) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 7969903258232626429990) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 954863185621057590) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8634103152771341254720) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 1130534361105285182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 8191093041535610290198) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 136347495612427) (lf 385041) (lf 385041)) (node (lf 837769598262853778) (lf 1130488177992351752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 87970057682952) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 891802896910827556) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 14227767320) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148511) (lf 1103500665894404116) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 6051198665889813790732) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506497) (lf 7010555471708161441828) (lf 3506497) (lf 3506497))) (node (node (lf 11476967587) (lf 7822284278442500816950) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 1130500274499485732) (lf 14295834821) (lf 14295834821)) (node (lf 15638241481) (lf 1071944682177413140) (lf 15638241481) (lf 15638241481)) (node (lf 3252619) (lf 7453340386469849055280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 102263910219834) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 8634103157169387765832) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832672909) (lf 138004682096720) (lf 14832672909) (lf 14832672909)) (node (lf 206716307161192) (lf 882787995705966614) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 136348770959462) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 137997836746760) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 7969741112153366380552) (lf 5973401685) (lf 5973401685)) (node (lf 3522841) (lf 909820593955225642) (lf 3522841) (lf 3522841))) (node (node (lf 1261056275853262868) (lf 15704342552) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144030826654) (lf 1130512368188047382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459523) (lf 6125012663782550487052) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 7969885242734605287460) (lf 3244363) (lf 3244363))) (node (node (lf 94569074278532) (lf 1116992771199778870) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 1130500274633703462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 7969741118750436147220) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539325) (lf 909834889216999492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122439) (lf 105558888153099) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 1117009263874326612) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7231790284410349322248) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 909815095994433562) (lf 2056411) (lf 2056411))) (node (node (lf 792721505079361672) (lf 1053936877918584856) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 136352328261814) (lf 1130500272888872972) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901705) (lf 101164197216264) (lf 8120901705) (lf 8120901705)) (node (lf 3162411) (lf 130854233047150) (lf 3162411) (lf 3162411))) (node (node (lf 19059130380) (lf 900814489246040108) (lf 19059130380) (lf 19059130380)) (node (lf 869299194305118384) (lf 1130514567479771162) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 7453250294686092181516) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440987) (lf 882806693175001126) (lf 3440987) (lf 3440987))) (node (node (lf 2617548809) (lf 8043681238323460374586) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 138000118448170) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407344681134) (lf 7453340371076686266388) (lf 131407344681134) (lf 131407344681134)) (node (lf 116557292929048) (lf 127555697705040) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 1044943972181082182) (lf 548899)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147913) (lf 16845832272) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 101165808402454) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 116557561512020) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 1117018059967348836) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 828747002958528520) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3514795) (lf 909811792493494298) (lf 3514795) (lf 3514795))) (node (node (lf 5704458261) (lf 12885426200) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029082) (lf 1103473178103300116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 909801896888844296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 1044957170078908510) (lf 3391803) (lf 3391803))) (node (node (lf 105563922088080) (lf 128654404042796) (lf 105563922088080) (lf 105563922088080)) (node (lf 8338874188302428700867) (lf 16845635664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 747685509006147604) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 972868784883367974) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 981884780365135883) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1130514570432561222) (lf 13893198019) (lf 13893198019)) (node (lf 2007253) (lf 747680006884605974) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 1053962168901124186) (lf 1187979) (lf 1187979)) (node (lf 20669825044) (lf 1103473177297993736) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 828752500516749320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 999889287967916068) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 136347495612440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 1130488178931875862) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177917086) (lf 828743704692031500) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178821) (lf 7969786163542802956324) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 7822320307239519846454) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1103486373316771876) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 7010501419716539875348) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 7453376415266868084784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1026922976333217803) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 13422608456) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14765605004) (lf 1130534363252768862) (lf 14765605004) (lf 14765605004)) (node (lf 136905775456441) (lf 8191264178321450680342) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 1117021359777448042) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 1130531058946473992) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 7305676339897124077576) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 909823892490108976) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 7822239236948668891180) (lf 6107389979) (lf 6107389979)) (node (lf 21475369022) (lf 1130531059885998102) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 8781559996377811468324) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 119858981978166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 1130507971215212582) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1126029114627145898) (lf 828759098391920660) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 125353386082315) (lf 1044942878038360132) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7969660047360073564168) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 7453223280784909303834) (lf 2056413) (lf 2056413))) (node (node (lf 5570207763) (lf 954863182198259736) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1103490769752735756) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 1071957875511640072) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 107762877595716) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 954857684774584364) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 1130531060154433562) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 7453340366678639755276) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 972878685722574886) (lf 3318163) (lf 3318163))) (node (node (lf 7046750217) (lf 8634031091878768312378) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 138001058758704) (lf 48933703852101) (lf 48933703852101)) (node (lf 1949872) (lf 7969885233938512265236) (lf 1949872) (lf 1949872)) (node (lf 5771558923) (lf 1071984267011932264) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 1204357) (lf 981879286095626284) (lf 1044946171204337738) (lf 1204357)) (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668906121) (lf 134705745166440) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023651) (lf 999887088273571862) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 14227767307) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 136354743648356) (lf 450611) (lf 450611)) (node (lf 1531272257522515988) (lf 693629114774667272) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 8781559990880253329434) (lf 3211529) (lf 3211529))) (node (node (lf 10000416900) (lf 1117002666804314136) (lf 10000416900) (lf 10000416900)) (node (lf 12953559227) (lf 134702523645972) (lf 12953559227) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 999873890375827464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244351) (lf 7305658340891777351716) (lf 3244351) (lf 3244351))) (node (node (lf 105563922088080) (lf 7822257256844736544822) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953940559313576148996) (lf 138003608764510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032807) (lf 855771900063236116) (lf 8121032807) (lf 8121032807)) (node (lf 3285391) (lf 909828291207708714) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 100064887095350) (lf 1409359877) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 9150539933640156676168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15772246211) (lf 1130534361642156102) (lf 15772246211) (lf 15772246211)) (node (lf 8121147447) (lf 828755799991205910) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1130500272620437512) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 7969732104954111623176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 101166211137574) (lf 3211543) (lf 3211543))) (node (node (lf 86871553228934) (lf 1117012562409111576) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372719) (lf 1130493676490096662) (lf 106115691372719) (lf 106115691372719)) (node (lf 23623090264) (lf 7453151215494289850380) (lf 23623090264) (lf 23623090264)) (node (lf 3211591) (lf 101166076264484) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1130514568150859812) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801099) (lf 8191093040436098662420) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 8191327243009885143088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1116994970222805003) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1053958868151484500) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521933496) (lf 1044917583902015510) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957257) (lf 15704612970) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1103464381473275916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 7305703361494888349704) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 104465953980478) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 7822257251347178405932) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421857) (lf 1130494776270176282) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 765699906978791436) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 8781650068370359042084) (lf 3391829) (lf 3391829))) (node (node (lf 6912663591) (lf 12214648886) (lf 6912663591) (lf 6912663591)) (node (lf 113263053914246) (lf 1103500667102363686) (lf 113263053914246) (lf 113263053914246)) (node (lf 1639370194860933164) (lf 8560081965106489327636) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 94567328481304) (lf 999907981276201030) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223309896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 1117018059967332438) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 6051207670890045292552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1810621) (lf 7453250302382673575962) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 1053942375476805656) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 1103503963892465676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 7305793433487435923464) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211569) (lf 108862389223494) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1026915279752052780) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 137999850668070) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 5682272796012252938260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490145) (lf 7453340380972290916390) (lf 3490145) (lf 3490145))) (node (node (lf 7046832137) (lf 1026922976333447226) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 1130514568956166192) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 8781559987581718446100) (lf 974947) (lf 974947)) (node (lf 125353386082328) (lf 7969885260326791331908) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1204359) (lf 837769595577647158) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810634) (lf 1116998268757917760) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044953874296258696) (lf 1130514569895690302) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056403) (lf 6493992586751244533782) (lf 2056403) (lf 2056403))) (node (node (lf 11611021453) (lf 125353654517846) (lf 11611021453) (lf 11611021453)) (node (lf 12282388643) (lf 1130480481410842632) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 792721504474628104) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 792723705108496420) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 1026937269984591896) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 1130512368053829652) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 8560289124092278980616) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 8633913996089433210934) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 1130494776941264932) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258185) (lf 87970862989332) (lf 7047258185) (lf 7047258185)) (node (lf 3359091) (lf 8560199070791429079082) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 900822189115768890) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 13422477384) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634058124478159274122) (lf 1130534361910591562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 8560081966206000955414) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1130511267736879112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907479) (lf 7010510420318724866056) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326231) (lf 972868789715271718) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 1117018059967332376) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084410014100092207262) (lf 134702523662358) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 8559955859918876213260) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 1071957877390688292) (lf 3342663) (lf 3342663))) (node (node (lf 827429) (lf 9150539923744552026166) (lf 827429) (lf 827429)) (node (lf 47833655337027) (lf 1130525563267301412) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288167125515646877738) (lf 7231871355800711905300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3416479) (lf 972881985465417790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 12483387450) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 6124985639985762959368) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 747685509408800794) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 819749693805658136) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1130493675819008012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 855785093397463048) (lf 5973385241) (lf 5973385241)) (node (lf 3260711) (lf 12349341776) (lf 3260711) (lf 3260711))) (node (node (lf 981886983751221386) (lf 8412580083304722071596) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557171377) (lf 138001058578458) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 909815095054909452) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 7305703377987562766374) (lf 3359063) (lf 3359063))) (node (node (lf 100066766635142) (lf 7379562422871689527354) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729259987013) (lf 138001058709546) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493627121710) (lf 101165002522644) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 102263909990424) (lf 1044946176573243466) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 109960357789828) (lf 13422878792) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7231799291609604079624) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 909828290133966874) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 981886979388424216) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1130485979774369812) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905947) (lf 8191237149027105013768) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424565) (lf 111061412479050) (lf 3424565) (lf 3424565))) (node (node (lf 12819112095) (lf 11543429164) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 16845832352) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 828744804740546580) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 891803991053746214) (lf 3457381) (lf 3457381))) (node (node (lf 1400875) (lf 8634058113476532584506) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1130525564072607792) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007699) (lf 8191327227616722354196) (lf 1007699) (lf 1007699)) (node (lf 128649974185995) (lf 972885277557784644) (lf 128649974185995) (lf 128649974185995)))))))
set_option maxRecDepth 524288 in
private def p31250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438a895d077186944a607480f121e22d62893c0f10df1449622a8686a24743945af5121809601e237cc6f90159447e3d386b8a23b1ae43d386ac8df31abc833812c8d0f02b435882830d0e1be288dd11916da05dc597511982de05cc5a651178112022c5ac511581b20354563511380a6071a888cb5b02de2cf2887c08f21bd44363db86b4a21301ac03c5107815a43868708694a20b12f409950c784f201ac16181da980319a433291088b1319c433486650b12441c0478c01218e09e4882824d221306b411150fd8cd20d641618340a18f30045e0910721fa2f6c0f38ad10092412a600d1070b12091c600805321fa431c5ed81eb2211431e0358279034a431c0ed510b82de04b2884d04b15a1441e2c49103220b43bc5cd51038ce219a4332824f04a6024c13a90fea1fb162433886690cca02bc05980b5068a0a2c87e824f2203094c87fc1a7044543f604f8588985b199c3329077088630dc6168c4706e60f6c87c8c4f08da14ca87dc7b70e6943e622c806502e602b435686830e72148c1e350f78f721aaa877c17f0cd209bc1ae83448b13162460d47858ce219a43c250d98c421854034806b05b643622c4c589018243445cd45898cd243bc2c48c0106b20d1487ac0b305254346334817f06b60d122c4c1d117da16241138bc104522bec029808f21ea2b4405190d1058607ac5ed50f580a643ce06d8078a1e3061486650ef8b1207445f680b5017609bc600822704522f0457d90ed80a6028a875c0f3026916268778c1b06b2300487585890cd207245e081e517b643b41618348a1df43ac334834521db162413c826f17b630040f281c91781074633486650126074282dc09520b51b8634386e0a1d705fc5cd50e9809201e2873c2c50269438e334866721c5074613a821e8393072400c81d0a1cb19a433390d781220572209c41300fd16262c490d921ad438e07d8160a1c31edc35450df80a2028a86ec6670cca119423090db986e41dc61f50d98cd202fc0608348a1af162486890d904f209bc5ed8c0103d6435c56850d98b124344334834121ae2b4460d8359180207ac0f88bdb12d62f0286bc69300f1434633490c5816625e605a834892d706940ed407f80ce01fa2c4c61d0c1a25ac2c48ad100ce1a4c03f8417082615ca2c4c5890c2a18344bc8c510cae0b0c0f78bda9897129c08e49798b1225ac3298c1a903701ac13c81a503b916262f589910b1218d44bf4785816a038c1b783448d271874306804d009e15e22c4c96b098a163c2d3896d0cca263c40d86450f521a4c3c2898b0a8a16244bc8ad1188e0f6c2f78c2d01c6013c03e497987ce311a4b5c6150c1a312c4bc90c521a21954628896b07f6311a868c5a521a14356036837d07a5434e00d802f038d43464bc8990a18b169c86247bb8f7619b2862c61d0c1a0ea42b94979a18a25e2867c0e100f143363348667219302440b0497998962d448648c510cce25e425a84b7189e30dc0c690cb88e214ca4bcc59712f143265a88c4b0cca163c4c7898b0a8a18cc32387a90d261e142c484b712fd431e1618c1aa18b0b1460d43438b1e17aa1a0c343018a0d02385c0c706891c2631783a70a3e12a2348c6910e151a2e17b870d0e1e1a4c34586fb0f521c24154864703d20af2854d0a90e1906be0d781b10c51430e0eb8e30a183125c3ad86490d1f1a3c3d950bf8c66165432250bd829e059285dc2ab21731eac37ec7bf0df91a363d6868d0e460d3285bc27f069919f633e874b08f142d60c683452167032429850ab8cda14e485587bca16318fc31582e10cb142be83080308e0f1f2438350ad8b5617aa855c7bf0ee51bfe37f834f0d1a1c8a854c7c90df5418e33690630dfd429e28e8678a14b04ac15f50a3852e075c15e50a18da61d663d787588ec71d8c3e486ce8d8b1a3c362509f80ea135c642509d8ed21de4388509b8eaa42663e48762a12f18ac2d586548ebf1d543e4875ea12b1b4c849c7af0dfd0a26148828901954246015802d0aa9423e0d9827704394236139821ca117147c1d88448a113147421c8448a10f1eb43d78774a10b18b42b9508388fa1252840c1a9034e41ba83fc47120a141f6033907b81c601e283cc0f7022d41de04a846b070a10fa83ac0f3022d41ce8398d1507ca341a839d0691a320fa46825071822e00ac0e643138cd20c64189506f8cd20c4a836c31b0cf141ae05b80c7032141a61fd83e31a150f3e03683ce80f7019c070807aa0cf1e5c35d50658cda1df4831c7af0f8141860d481ab0c51417e036846b079d417604a8665159a416e236843ea0b3194c27d505781c241560be818ea0a711d4065448f81f2123a828c1810a55413e070817d03214136070904b80ce01e2824c0e100ce104c03d4199816202fc0ca4193833202cc0c9465b8c56196a823c0c50329411633286691419410e03380e300f94106033903f882a01f281ecac50a022b32296c181032114a629680c70a5140ee336834d0f7a1efc39050398c6e13ac32450378a0a40d6336876320671f243dd5031835a086a817c6470ac61eac3bdc7bf0ef540b631a84d90c9140ae080815aa05318dc3245027890e122401850258c92408e2fd82a8a043198c14d832105e9407e0d6827303c5287e330852309021412508c4d109ce28424d8c4d109ce26c250aca1f099e28520fcc1d703f1) (ReplayFast.packedGroup 6 0x461a387c7bf0e1d46663cb86ec9603438c599813f23322c1a3cacb5323822c043ca8aa723ab019c8d2c04b219d1e56332879514f941ee14c90ba8f2b1e545ad81f716de2d7c83d865302ba07ac5ab82c9165e199c29484f916da102c25e8b64a0f71e545ad81f116aa07dc5b791c11602015c0f58b57034a07342b8866f0c1a187c25481208f2b4704580879516d7019c025907a8f2b2a9c3ca91a50f2a0574310861516d60b641b28b52a397015c0d291a7851a071a5b5d1c1160203cc8d38b5703ce47523cac15d0f2a472c5b591a70c42185416b8b5703de2dbc32982eca34f05741648b5e96d7472c8c3807316c2017c8d3826d16a60394149822516d6063a8ebc75318031c7c3534b6b965e05d433280b9030230045b68b59222e09845b58b65097a29f25b5c06b0cce199483b8b6708c202b435587b90dd2081c0cd81dc8f2b2dac8e5879507fa2da28e5d0ef16a51e568e58b6f16d647045808b610f2a2d5c8d381e701e647565aa91d380ae045a8e7c6ef0ede1a923cac05f02ba09b48e791d10f2a01dc0a18b5f05922cba3cac6950f6e1e542f48b6916e209a422e85dea3a3035c5b451cf806a00e456c8b55239b037c1238292a397183430a858f0caa0bb45af51c7811e037c12390eca38b1eb439151c18216461a8dcc1ad04e6088a8dbcb5703d62d6a8d4c10b0226248a870c26d03b5234e32386938cda1eac3df87bc82bb057446991a323520c7c33886650d2643841b58b5321c62ccc15b8b7710aa2dcc0dd828d131d438633288d70cce19a48db9187238a4384095817d165d43868c388d3027647140958b2e8d271a4c8e349d3815a438403b46938cca20e433391c10cd21a4c8db8b008d27461c34988d3027e274c597817d0275274e33288390cce46e2349c6930cca20e43338669236e2a9a349d1c101c2234c337860d0cca187c8c38079009a013c34984af13a626f40df810f1619471e33288392382057446991a323520c7c33886670cd20dac5a98b0721c62ccc8e38aa901c601e48e4c01702bd471e332813f11ed47063338669238246560489194a38b199453e51c39666050c55448d38cca234a8e0c15d234646a418f8671210e2cbc8c391c1154e019c025807901c603841b551c182862d7c5a98b6b06ca2d6c0fb8b6f0ca60ba28c3c665128d45ae05980bf2241421e03480f3027125ae0bd8b328d1f1a3c3ad485584da25aa345d0870a6d05760ae8b61180a0b8c345836517051a2e338919b06d50576334868b0cca21548b5815d0cca19a4580810b120545ae8c38b5f237e45ac5ad51bf8cd20d641a0468b8cca1a2c4ed476584fa17ba386c7bf0ec91a2e14d865d0cca1c3454d86370d1505763338669030a0572386c29b0cba19a417b870d0f921bec8e08c0516be06141a4827904de2f348df8beea38319bc306861d0cca187c4a382a9055606dc0df8105021e2a5453685750ca612aa8dfc1e5055146f631b8647057a07b41a651bba23e1baa8dcc669236f05ec0ae47ad8f5e1eb28dac6b1015946ce5b090e3168546c65a091afa1c62d7a3abc7bf0ead46b614c82aaa357088c5f051a38696468c82251a98cca19a48d189e0a34f2d5c5b086210c2a19943348b2f05be0adc8d1899ea34b0d645af51a38cca468c1908a2ca34719944ed51a185320aa28cfcc1f08c6309a8cec1850691466e0bd90e4a1c7060c87151998122199c3349194a32f02443338669006e2c748cac0f502bd464e06e910ea31f0a6417b870d0f921ea4323518596b216ec5b3511ba23645fa3c2c0b301c21e1288dd16b04fa446c5e681e503d62eb455d804d230940f681e8aa6a23719a413e918f069245ac86c81d10cca0b3c2f381dd08aa11d401590f1222e446c3348349059e0d141a58b4100c22f7c607825701b21a1a8c7c27d0cca4632894c25704b22f0a882c06117d22f8c8948177220945ae13f916b0bde09f4868918f23230b0c5bb518f84fe17bc13e86650cd20d248c6c0c70bcd4576232846122b9462e3348189058a0d228c4c1f1173d44f606d913ca30f03d48785181834a071a86fc0b30172437a8b5d18122fe09f4868916b230b019c3328079230702dc2f350e780d206248735181a2fe09f486881eb1551449633291250bcd42a614c90a8a29f453c599517f84fe17ba8bec12d01e203ac580517b840e45e605690f70dd11b9e3db86e6a2ef199c3328be520ee2f8a8bac17f21a20d6c05a818e96272cec5898ab322e704fc096517183ca07ac556516f82fe0d6c8b6c0e1031d45ae00b8049009643c48b4cadd160e058c5a951678312459616291628d331e9c34c516380d204ea8b0c6670cca2b1483b8ac0a2bf16ec5e9515d97a641dc5e8515b80c202b488e8132a1530aa485482f6a2b31f24386515786fe114a8aac6670cca454e83b8c30a2a30aa485cd0b90c8d453e0b78b52a29b012c03d514b8cd2188430a817f21a20b6c1a4514997a6161c61746a18f721a828a3c6670cca2d5c5b3858720ee2d92819c6090cda40cc3cf51459862450462151438f721ba28a0c471226944fe35487b70d3d44f6047804901451ace2318467185d1a2639f80ad0d121aca341c6830d5a02b289dc7a70e7144e6031806517a144de1bb84bd079944d63338532a267161c1e451318056088a897cbf720ee2fca896c5bb06ee140421650e38122)) (q (ReplayFast.packedGroup 6 0x2e7e333866923620c84501468796ee06045ec915d018a048c8a58bcf065a2d5c044816d018e02e402f86670cca19a45cf8bc30446087c0178225087e2f4c2809207051a2f1c06a825b0d0d481e3338a22973f2ddc062812322962f3c1968b570cd20bcc4f180c502462ddc8a58bcf04c206045ec915d173e2f1c1b28bcc973f0cb45ab808902da02cc05c805f01aa1a1c1128229044e2b8c8768b9ea40b031c06286652407179c2f75201851a0daa8ffc2f3065147f63338528a357031405c86650cd2066c0d191aaa3f72fb41108bc0865b0cb406280bf0172199c334815f23f300ac0ee51f784c2095c5f84901818e031433284630bce313a196c32d12014576333866522b947d61348beca3e700bc0f151e987c20f2286ec0c7018a301e33285e6865b0cb40bd81eb16f525ae23490dc865b0534580818503ce07bc196896b1762304c612496b818a0cb40bd81e703de176c0a68b01030e2dcc04581a323d216ec603896b239a2efa8f4c17b1837306c5cc51b18cce273a603c17b03ce176c0a68b01018e061c5b981a3011602e433786670cca16ec4b58c07187525ae132896b02f605b402f86670cca11a405686ad0f4e1b740ec858718332e2c83b8b86865b05ec0f385db069630641968b72a2af1abc891c7970e312dce5bc822116e5176e06b8b8e865b09944b5814d1602061c0b680c7018a017c2ed87970e320cb260dc5e9173530660bd8185170525ae0bd818512d60adc5c14c1384422f8406380c5017219bc3338665239a17a461385bb183e301e8ab843e962b0d2c588c225052525ae871896a8dbf199c332846108ca2d2483b8b468bb7097c0d1808b0cca1abc36f80ad03b2176c2f390dd189d2656334826f2339001600286670c421854332866900ea01cc0388b1103d6079c58a8bad17de30641108bdf180e02ec06080c5019209bc1388c0505ae306c4ca8b41236204d4179802b002e00b421f8c0b038e16ec14291a313c1265612f81a300be0adc0a18c13132a448a603c22117be097c0d1805f0c4218545bf90ef01ca301416b91e916820adc0a18c13132a466c5af499582ea022c33480f105e62654208840b180e303c604837308b243de00880ad21ee19fa8f4c08b024601a40be91b1026a05c4179802b004a005c0658455038e02b411286b1040a43fe3b786ee974f19943348ba717ba024c87f4b15962207ac3218b1516f6190c5888b1523d247c65c1835905d947a68f4864316222c54174831f0c42185416f90e320ea471c8b451ef81e6479283ac05720e947b619686650e361dbc35880ad08d243748f5c2710bcd08860d38220a3d3190c5888b1503ce2dca8f3c06902714796034818b026d2c560f58b07162a2fc41ad82ec962b47940858b14a3cb0c7c310861505d20b7c8f0c06901e64782399c7a70e6545d60e481cd034e093a588cbcd162245d45bb51cb81e6439a588cb11179a190c8e580f316ee478e03491e182fa04da8efc71f0e7d472e310861505be0ba28cac08f0cca19a4120821ea32341d416f4b1182162c428bed13f015944460298243218f069c0e34b0d8d5602b2583c36505d92b9e13885ea9203466c5bb485597ba0bcc5f847178126461a35ad1c506a515ce06f8292844319943348093047a0882002c5a10b3a07bc0fa81f70b1e45f42b9890110aa00145e68bc706ca2dda002c2b10696017c58682c9058600145ad8b1522222cf45f880ed006e04fc09686b50d721edc3d386950e2e01dc05380cf06522b9c179808f23bd00161b28b07218e00148b491c716a9431e09f8b32961b01ac5d68bef034a09b40ee48558c86431c0358b0d00d621545d381a503b643c613d85ec90ab01ac42a836516e5431e1748bcc920315cc2c786430cce19a40488901218e2e7c5e391b9051a071c015815ea18f01ac1748b0d975a21545f74901829a2c0487180910c1a18743349191230e43c459b8ba70aea2c345d1813f12020a3486351918c4218545e68bc706b20b7a878d19b237243c40e386712322091c5f782c306d546460489187237243c40e3867123030a3412745738cce19a48ca8572a18f080447145738ae623ec5d38bef178e2ff60d290c691f70d648778b7e8ae7190c8c886710c4218542b98367179a2eb416c91da8ae7190c2c791910c1a188430e86150cd2472c16f918116b62e9c59e8bf100ae06940e6857302420eb42538bfd028623ec3f282f323bf461c5ee518186ca0a348c051c3a3862e4a8c0cb7300ae46028e5c64305d146468e591df05d246428efc0f300d2062409a51cba3960b141678bcca39703cc8c882c923a62e7a8c8c67106ce2f348e58baca2fb07bc0fa81f70c860bb45d68bef179a2b760d28ad584da1a6e03581dc800b2b7456a914f0562017c5bf8077000a1a6c833917c95bb033c5bd8b73238e2b72002c60d0c3a2ce459b8b3d034a00140e381c900b615ca56ac035006e2c3456a91c7162900161588225047a091c8c8805f16662b7435d80cf00092b9634c86a28d7703c409640058112017c35a86bb0f6e1e5c34a86ed00ee001401a8ae515da09848eec2f30409141e24085230a0d476633491d8a3b701ac42a51d9830a09bc1a251c981160812878d0e30c42185401581a521e20b7a8e0c28106a546e604886670cd24722580c79523362c028c3c6650cd246e2580c7951602) (ReplayFast.packedGroup 6 0x47ce2158c1ea08b199c3348c1985e6280a15dcb15065a046438b911702da031c06280bf0172017c3338665183205f40bf818122ba48346228901015a1aac35787b90f2e1b2437487450e3243748f99077242a486c179865d097e30ec27f904505760cba90dcb4d0a022d2290acc4f0a02436a8f9c717188a0bcc3338665186a1404617832f087e0ac48f9520da41a09841318c07184d483638b8be1180e46fa896d1bf225930668fe8c18897f003c25f51338562078260ccb97162a199c33285011831240606380c50cce1994603896b186a240489950db8cce199486d515d8cce199460e8c2320ee140460f4c45a2ee14045f44b15a42a48346228b1521ba046438b86670cca05fc8ab8be1184e486c5a184bd183e16ec2808a72a25b2f841318c26988b2c548ae90dd065a046438b911702da017c0918189188a2f846138263015a1aac3dc8745243644b460f521b8232031c06280bf0172199c33291b0a41b48349028119243343f45bf520d97062c568ae90dd065a046438b911702da017c8df80ad0d5e1e5c3b69215241a05f40c08b15242f199c3348a0305e62cec5f484bd0a4d2c5690a814f017e0314059816d02320cb438b9117240a457486e91bf242a48340be8181162a19a459d84b917d1485686e8119018e031405f80b90cce19948f891b1a36210fa909c4a709f5483e1798b14a41b483c19681190e2e445c8ae816d00be43748df80ad0d561ee437486c90b660bcc0a9800b040a089490645b382321c5c5bc42bb8b6616e415d5211827e04ba907c14f02321c5c86e91bf22ba4814196911702da02cc06280bf162a2de2906c32d02321c5c88b915d02da017c86e91bf015a1abc3cb8719240a02cc06280bf2417078414982b106960ca258ac05f015a1abc3cb87190d561ee437481dd03c2066c1588205162a0ca2904c6670cd2280c4fd850123eb12f45a451f182321c5c19691ed960247a68c28b70a3a316ec21651bf84c247d28d8c02f03b9076e15881daa2bb43742338459188d455e8f88c2302fe2e5a8a5d0fd182916de34c874e897f16ec214400f84c20bcc006800f02a6109410544b9897a27ea15dc2bb056a40ca178c0f10a0216dc2d881530a4e0bc425f84b9206544ce83b8c3aa25712f48ad46b38d6630dc22f8c3e988b308c0c58b4298571aa40564bbfa3ee096c5f04ba78bd231125c9cb5b16df17a45b74119818e199406285e702311a1e2f48c24823304640c486870dbf1b7c1338269179d1b7e5ed8265184d1a1e08c817d17361a1c08c818917260cb433386650dbe2f646118b6d174e2fa41798bbf08c6119c60dd12b18752efe5d38be903460cb45b6808902da031c05c805f0cce199405686ab0d5a1ee43d386e90e72082c2dd8c3b20ee10fc61a837106fe161c8f48c2a974f031405c86650cd2088c56fc1a703ce2efa36fc11902fa2b7c36f8b77018a07ac5a2c1e7174d1b7e56f832d0dbe46da56fc4690d0e0cb40b680c70172017c333866515be2c045ab8b45222e2d648c280ad0b7641dc21f86ad228e2d941b8837f0f4e2d8c39c91e8968b0cb457fc22103ce2d5256fc11902fa1b7c5bb81e716e520860f38ade8e6b199c5f2850115111b7e34380b9018e199c3328119031205f4234816d00be022405686ab0f721d1435787970e321b7c21f837120ee1ab43d3873916ee2e3c5c383e722651b7e044846902da0ae460f8501085716ec21542b98cce1974332866905e6280c1978a0d0a0213fc2dc85b317a60ace15c82b320651a1e08c817d0bb5046634380c5017219943348b3902322cec11181a703ce2cda08cc687167204645a881eb03de2cf42f48b4e82331a1c59c8b93169a1b7c1968b2f0cce199408c8b490a0216ec545411990420cb45978089018e02e402f86670cca41dc21f8b47005a006c1b8837f0b0e2d1401d83e107921cd439b87b70f721cbc33f839500221244076811915fd2eb6332866914112e4e0c5868703022cca410c0c501721994334819b0346088c59d46878c421854091868718362e4c18f82df10412dee8ab80ac90430adc132832d02da031c02f81eb16f62d4c9048b5f16b60d948e8882123d92dee0f381eb056e19a45d68b7b16e6304e17989a2975b079c0f582b7018a45741798ba717320d940a7920697332f7c1108bac97271a1c091832d018a47c49058b9317062d8404481eb03ce07bc6028bf106ca304a5c9c0c5024647c4905868722960cb45a980f1011205b40f581e703de2dfc5bd8b7317322e4c8df4c1b82460cb406291b123e2306c5b0914b16a547c60c0818d1705306e078808923620d2c343812302da0314334920b03d6079c0f78c1322960d045bf8b7b16e62e645c9c2b10bb6097c60d846922b612d45c9865323e1304e0b680b3018a017c8d58bf1176230941498221239a17a4609822517c22bb4613825f019e11a48bd47a18f7e1e84304520b9846452c5cb51b186961a1c091832d0c42185418f82df236248248fe808904ca05b405980c500be07ac0f381ef17fe2efc6268293044247342f4822517d22be46278c4303460bcc067845d22f20812904cb6d03022d4a8d8c2b72362148c4e4515d8cd2268a343c123065a031c06280b90cce188430a86650cd22d5c5bb914b03020b7c5e78bd90d0e2e7c2808bd320ee10fc5e8802f097a088c5e182f313f5))) (q (q (ReplayFast.packedGroup 6 0xae604986a90f6e1a7c15980890cca19a41359195043e2be411285e085670cb415c84b9171e0acc06b8c210d0617ba159c32d0bde0cb44b5808902e60ae415984b9171e1624131805f015a1aa43db874b18521994333907717822082614cc21181f43f46074c2780be302e05686a90f6e1d2c5e0c3e708f12e3e0b9808905e611dc5c7866900e6241a5c7c26112d6017c05686af0f2e1c640359133065d2bee05686ad0f4e1ce49114683a1de2e3a25cc32d0bde0cb425c85890cca199c15990770cd2053c5058683104330748778b868d07161c5e790ef16ed12e615c82f3097113fe1bf80df08a512e63348afa8573046433482b909721c5c6228be104f20d241678b3b097a053c4fd44b9857212e427f827504d616e65e781eb17e113fe25c832d0572162415981190cd213fc2dc86df04ba099c1a28bc706b22f322dcc665012a19a411181a7043e08944b581730112017c05686a90f6e1a7c2dc45898b12309a25cc2b90cca199c1599077065a25ac0b9808900be2fb45e18be104ce12e427f8683104112e61968bed1786099c62282b3012a199c33280c9087e0dc425c48218d72046433483490562441459d918b17bd0ae615c882104d60cb42f74afb8a4627ea410c2b3012a199c33282b9019210fc1b88255188a12e625c8be685730cb427f82b90e2e3114358c71717ce0f9c4b5808902e6017c8df867c89ff035406780d717ce2fe48ca8af485730cb418f86df0cca0acc04a896b02e6022402f8669015a1aa43db869f057213fc10f8223044a069c2dcc5ef232a16e42f0c035013516e64108ae289ff0cb44b5808902e60c7c36f805f015a1ac43b78799188a2f0c2c385e08573025404481190cca19a45f6821f044608940d38bc1185a00e404d8afa85670cb4280896b02e6022402f8c3901ae0acc12a80ad0d5e1e5c38c82bb17ca0ae460f827904de47ca15cc2b908ef09b42f742b98a020ae461f42bb84d617ba159c5011872035c1968c3f09fe25ac0b980890232017c15d847717ca098c05686ab0d5e1ee43cb86e90e320acc03585b9183e17bc8778b8a8b7319a4179885f01962e2c07285ee856704643348bd30566307c914834485672f4c0d1826302e6022432e82f3040a082c19785d30b720aca23bc6650cd247c215dc5011872035c1968c3f12d605cc044811900be19a4061847707760aec5f28263015a1abc3cb8719185245741a4834524522f4c1618c0aa45307ac605835917ed30a62808c3f04c605cc179832f0562078415cc17304c60ae215dc0bd0a02199433482ba865b0cb4614846f245148ae34c86eaa45348a46034c29865a30a4914c27104f6489a614cc29180d489e5ff81eb17b1467e22b805f06ee467a90ec05f233f0f9c1e44c29865a30ec62180bd08e630d46148c2315be2fa490e919f223148763348119068a0f9c1968c3b01ae022402f921d04ae2ffc912c3591829487622b867c98530cb42398c3507ce02f422b80d70112017c0b88adf17d2098433ec0ad0cfa1aa256fc6650cd2461c1118adf17b10cb6196827b04e2095406480bb0a02199c33291f320ee10fc1b8837f185248265ea81eb17f130a60b9808900be035c22d84b9015a30a435483f30cf947ce8f98bf6865b199419685e6a3e707ac5e9515585120d6486c432d829e0cb4280847308de30bc8aa9208865b1994912832d04c214040b9814f0112017c3328c3901ae116c05686ab0f721ba42f380bd01864872196c5010cce19948f9832d012a11bc011843ea44b11bc2f3522388b6017c1f385230795487605b9223243a0812911c19b034607745e9521d8cde089490280a300aa1122902c66f089d0cb628091f3162a0cb48bb51f38cca19a45f291f181260aee8c382baa33f462c60a5155983e09f48c58c0a962b19a4049866504ee088c017866708de10fa196c501023219bc33386650cd20bc404a846f087e00bc1b8837f08a60cb425c8be704ee088a25cc08901ae0f9c87c432d8cca19a412a825b0196088c06f8bdc85e319943348be50126461c13b82bb84462f4c0d381e7176d046619682bb01ae2da425c86670cd2280c178817f0576035c08c82f31841046608c82bb01ae240638b8be6897312e415d80d722aa30e417885010576035c0c08c428bb7199c59d8be90b6712f453a44b985e206040be817f0576035c08c871717ce2d2c61082f3188619a425c42f18bb60aee19680c7018a199c3328b1505762d9483b8c0723e10aee58a832d02321c5c88b816d018e031402f82bb0b6605f40bf8181241a240405686ab0d5e1ee43cb86c90dd21d143b68c070cca199c902907705e2467c90e80f102a60bcc8f9519f96a2467c61342f18cce19743328be122ee2cec5f48bed05e22a2a902cb4717c630748cfc0f105e6054a2d9d0dd240a063415d8b150cce199433485b32446489483b8c19233d489661b86b308ba4552911c5b321ba03140638119162a48140c6920d03160aec1968717222e05b402f86670cca02b435587b90d921ba43a28b9b170e41dc90e80f102a60bcc5c1521d96862d2400791d0a40b046438b921d21ba0314063920d0b12098c90290fd17bd487686e8119240a2c5448082bb065a1c5c88b816d00be02b490c921ca4431c5c5ef521d8d561ee43a291172439487e2139176a43b199c3328b791736411460e9215a0ee) (ReplayFast.packedGroup 6 0x2548d851d18d62001c136806b0566046433391d101ca22ec06551d1800e1c5c15986670cd248fc50150fd811e02542274c4d800e09b460386b1800e1ac48779218981311cc6044c2986ee4742612c3c7001a0ddc0998b489667001c87e92208e33199c3348a028d631ac438c817117be11c460e47198d62001c38b8b33225a0acc044805f0cce199405686ab0f721d1438c8c0197c2307490a85888e33001c05b82b302321c5c333866914060bcc0c88b788d63001c08c86b102e205bc6008b428d63001c38b8b33225a0acc044805f015a1ac435587b90e8a1c64611846d183e306e1bb84268e33001c38b8b33225a022402f80ad0d5e1e5c38c86ab0f721ba436486b1016e09b403582b318360bcc0a9800b040a08949054c1b8e2e47f45f446b19666001c15981190d62306c600cc011809306e33385b316851ac604480b7000e09b4035920f0d62001a600c06b05924384015813c9667001c38b82b30112017c23a846f08e62f7c5998c1d17c630bc1308beb815a1aac3dc86c90dd21d140074bdf82e205cc6114b339666001c38b8bdf180a2e8e1599044966711bc23a80b7000e09b438b806b0112017c59980ad0bd207740d28ba304c230940fa8bb097472fac0fa8ba29667001c1f3826d00d604640f082c9176a2e0c5cb8b33097a491247dc11911f5001e08c800711f709bc33488fb0689001e0038c21000e0acc333866917aa280c1798be70442079c5dd400f801e109a5d3c581174d2e6639b8af18f721d12343c09304d6032a003d1fd0d0e2dcc0038bcf15e230725b9c6670cca116c22b8c1a800f001c34382b30232199c33491950dbe30040368b73140622ec1798bc316ee09ac07280ca96e702240b8805f015a199c159866916e6306403686ab0f721d14159808902322bb490f4b738d561ee436481710566022408c800d02a6079c1798b9916e603945da4c018cce19a450188b705e62f8c576c26b15d92ce606f80ca95db19943348093043e1cfe14780ca885703940c840078d0e0acc044805f0cce199405e80c908aa1cfc6118c1d02e641dc2398c1f0dbe162405686a90d561edc3dc869f0e8a109c0038aed08562f82576c6650cd21a0c10f8b3915d92bc6332866720ee19bc0f38bb10e97471c227473f88aa1a1c159808900be199c332866902e22bc436f80ad0d561ee43a2873f20ee1d2c60c866f084e490c8bb474b8d0e017c1598af108aa02240b886df015a1cfc3a583d901860dc41e9474b8d521edc3a5845508f12ed61b2818e8e7f0acc333866917a2280c179873e95e305c422a80c9017a0224332866908de11cc6178bd104ca02b435486ab0f6e1ee434f86c90dd21d142138007001e2f8c341821f15e22ce6112809a8e7f2f8c0f3822117691a1e15986670d0e465439f8b39179d1cfe34391950dbe1164044805f02e2302a343c2b30cce1cfc5e786871673162459bc58715111a1e22c82b3011211bc60f8377166e467c2c08686966f1cdc571c7b90e8a109a56fcaed0d062f8239fc4590112046402f81710e7e1b7c05686ab0f721b246008adf15c6030c159811924812b7e044817100be02b435787970eda032405e82b3242e2b7c11084bd166e079c59c4c018d5a1e9c39c86ab0f721b240b880b707ce116415980890232017c1e383cb001a054c1798c290b0e06445bb473f82e2032406180bd08b2022408c805f0cca19a439f8c01015a09841328bd9178612f41118b39005604da600c73f189a11bc22c81190d561ab43dc87a70d921ce491e921d0bd22d3c571c0b70186188430a813b032e0d9416b473f88de05c406480bd07ce1164044805f0cca19a492280ad04c209941788bc306ee1a0c10f83c715c6089439f8c010bc1491602f86ab0d5a1ee43d386c90e7248f41e34c4d88de05c422c808900be19bc62680ad04c209945e192438d06113a626c46f01860f9c22c82b30232017c35586ad0f721e9c3648739247a0f1c90e85e924822d3e5a7858117b212f459c4b4f989a12f45a75241826e05c406480bd01121994334802b01d2088c0a9923f85e62de291ec17105660224006837702a60bcc178523b815a447409752398cca48de13e85e6a46b07ac5e8514f829a19a48a78b8324670b3c1a452318cce1994917c095087d48b615b92258b76267a911c06b04da032a8fdcaf50d062f9a8f8c46d2412465633291eaa2bb44cc299514b8cca09ec2f342b982e2022415c513388e211d461b4c2d88ea311a159d1fd056530a65f68093230e2f6c0f391fa971f115c618482184b609945e344bf8cca12e613b85e6865b199c08c84750a650ae607882b722b50ace19682b3057212e45c78c23097e20825c7cb8f011205c4332866720ee30a46278c3508ce098c02f80ad0d521edc3a58479188512e615982b917d202548c38bd9185a12e2614c6650cce41dc6148c34985b02541358ade98530f9c62142b985660ae45c7c0d718852be62c38a088d0709ac8ca42b9865a0acc61d82b918461a0c410cbd9229617ba341c2b3097f12e408c866904de48941a242b9865a0acc62784630112017c0b88269015a1aac3dc86c90dd21d1415c8717097e2fa215cc32d0566313c231808902e2017c13480ad0d561ee43748bd905722fa42dd82f30346082a15cc2b317b20cb46278463011205c402f8269015a0ae425cc1eb17fd)) (q (ReplayFast.packedGroup 6 0x2f442482710232017c3338669109a2d94045826121c605840568b4701d203d43568b1f0f4e04fc35c812d12020adc5e848fb800611d423784250cce23ec5b38c3b21c616cc5a448fb91f6030c05e82710232199c3348a0114e747e40b04a0191f61c5c0018475085a11544248b5904c20cb247dc00308ea10b42378455017a212413881190cce19a45008bd30d522d9c61d8265011623ea500c00308ea10b422a80bd04e2046433386650cd2280487181610056088c5398261150b09945e14a7386ee02341f3884900be001c05686ad0f4e17a439c8b4f078d28060018475085a11544248b5704ca001c2c08b6e884b000c08c842513cf43945b0496b811e113a212c849084a465242ac42d0cf92126001811901ae43945b44425800611d4216847308de115406180bd10920984045811900be199c33480ad0d5a1e9c35c8425120221545b48c0121c605845a580e901ea12f49088b249203000c08c805f0cce19a45b290e302c22d1c01580e901ea2c7c09f812d0562438242ac0030232017c3338669065a2d9c61d90e302c22d2407480f5097a484459044259092022c130800308ea10b422a805f015a1aac3dc867f08e611bc05e842512022f5442a8c38884b022c0018b010232017c333866916ca2f4461781610346109407480f5002200dc58f4901800611d4216846f08aa02f408c86670cd20cb45b38c3b17a623ee8718161169203a415b912a9093000c08c88490e2e43945ac45b98006046433386650cd22d845f080910b7121268ca88fb04e2000c05e846f08ea11cc424884d0d5210b4132885491f7033c06b91fa90ab023422a800300be02b435687a70e720cb45b48c01174e438c89b8b4a909b000c08c86670cca19a45b285b917c5212600181190cce19943348b570b722f0a354c0030232199c332866916ce2f942dcd13102c110b60ba8179169a438c5b6432d811a309a178cbe504422eda003c05f011a1a248cf40038006035406b8bf911f6001a159cbcf0b12199c3328c1d0b0e2a12003c00301ae033c06a8bf918422e8c8fd40038d52001c00181190cce19941598c3120ee30e423091448567001c22a914b0006117c2328c3923e2310a076cb9f240d002e61890771871001e00385ef00160bc400181190cd209f41a480ed04ae0acc158808917aa0b3c8a58b4b15c63004078816f22550ace0f582f081db0bc40018be70126461c196400b8d52000c2dc808900be0bc4003842d0e2e2efc05686ab0f721ba436489011842000c15980890cce19a4179884d02a6002c0768205044a08a41138b2515ea2eec8a58057016e028a358d15f17b51aa600385ee8b7305c4610442d85e2000c196c1eb17a90bc6001800717f1000e001845908ba115c5b9832d21b5080e17982b7133500163338665225d000e00385ef00060464334800504fa0d24101914b05863022101c00704060bc491c420397e611cc91c40058006001c159808900be080c002871722962efc23a846f08e62f7c6178c1d17d62f8a002c0030406001415986670cd2306421644bf8f421e1a216c003040610b4178c4732469080e00382b30cce19a45f98473097e21545014003800e17bc1018665246e080c8a581190cce2ccc1f380070112017c17891f7015a1aa435587b70f721a5436485b900060bcc002c1eb179d000e00382b30112017c333866913ce054c00185f300ee16ac0028a008b73022402f800723ee02b435587b90d9207fc15981190cce19a442a884902a603a40788c4c85e30bc4101842d8cca12e435842f1800e2fc45ee8b1505e1080e00385ef0b72032408c866908ea080c5ef92332231080e23784750b721c5c06483e7000e0acc08c805f0cce1994334896b068a0d241a582b105860b3c5a2842d04ae2cf4539820313e910b61f380070112017c05686ad0f4e1ce435c8c25167a305421691f4967b2ffc25e8b3c968b0eec5f48be516760ddc88284bd0d7e477c1e3496b87ce001c044805f180e11bc2dc8717000e0acc044805f17c22f745f2825b115d16e600385ef000e11d42dc8173244d16e623a8007244e001c4b581ff0b7244a412f8bc68b7325ac08c80c90cd216e41a2834b08de0f9c003808900be02b435687a70e722d14216922917a510b6044805f015a1aac3dc874505660ddc216912504021c625a2c0c900be2fdc1bb83c717de12f48c58b3c92d719a406485b9017a001c044866512d6088c0d38c29168a09648c44b458192001c5a24c4d826e2cf2614c665019202f43348119068a0d2c4b5821f044a017c89280c9168b2d145e345b988de001c61485b905e3001c159808900be208417888af815a0ddc4574c2987ce001c044805f180f47dc33e496b97ba1ac60f58bc2800f0464003826d0d6211546148c0712d6199c2978c429853115422c845d08ae452c86d4c0f988e2b8e2398c308d631ac40038c0f15c5300623a8c4295c71ac461082b30cce19a460c86b11202001a457cae30d551ac6003826d0232199c35888af02e2453c8778b338a662f7a457cc011666001c08c826d0cd20d1435882b30cce199438c9155051a22bc10088169803022402f86b1000e09b4614920d015a1aac3dc87450e2e0acc3338665189a47446004c298d62001c136871700d60acc044805f0cce1994626912d015a1aac3dc874523a22f842c48c29183e) (q (ReplayFast.packedGroup 6 0x12f428089c303ae29c2076c0050cd20bcc2ed80ed24361ac45e98c2f18760adc25e899881db199c33480ed133627d41b288ff02562d02358c66f0cd2486c2808bd9186a0adc4cc84b71892113c22480492091176e38c85db1715080e310861505be000c333866915622a9455e903d040504ee13886210c2a0b7c001866f15662f845f28bc31676019c07182b7027611cc354c96b019504ee59d8667000a2f8c5f484bd0a02270a003c00702760cb22edc501172d13fe17986650cd213fc2dd8a0c89ff13fc627432da3d21e5209dc007065a04ec3588b8b000e0cb42ed91410cca19a435486c9979e30742c485870b761ab6159814f14111aa617986650cd22e6c2dd8a0916ee161c5c3413b8006199c332866915622af45628ad105e616ec4ff903d22822be45604007a32a1aa400180070d622a9a007c6ad0269001e23a86a90006003c00386b11599003e00186b11589001e354832d000e445c00787b90db604ec358c069026e1ab600b90ce827711cc89c806900062ac456081a302760ac40ec85810bd22b3a007c50108e611543a2800f18363072007c4550e8a1ba43648501001d1aa63548b528b6716cc06546a9a32a0cb423a85db97062e2c2dccb9709ff0bcc2808718887f000c554432d96f2000c8278ab282332f8c4f387348107013c04140e9809243ca003c00704c2097c5e74007950a2f82002c4752329000e08c90e5000a001c08c866904f20d24161800316bd002e8ec899506b20b6a003c6b101d2001400181190c421854334826f068a0d241ac91af05b5001600180050d622d82002c007001600142f7816188de452a002c0070cca199c00590770846058491a800482c3001c005832d0cca199c04a81190c42185433480e921c6058416f802d087e176c2368b4b17aa310c15b8425897a2722196c003023211bc918802d219a46da0edc90116a1002e00580070bdd002e005914b000e1ac4074c003236d002e00380030232017c33386650cd202f406180c908aa11d42398849085a002c8718161005603a407a8223084a0cb45f98c2f168e2c7c046813f015a1ab43d386b903d604b40ed8bd0865b001c33480c9017a199c08c800b02c200ac06181dd065910968fb8bbf17b90cb6003920923e611540038821000611d421688490659002e0018475085a2124239845516b62d9c5b48b6504b60cb2003c0031602046402f86670cca19a4212800716c246cc2c4809102c2465c01680f5163a04fc005808b04c616ec60f9077087e307422a846d1092308461183e702ee274a005c0070b7209ac5f04007884a046433786670cca002c003871721ca1aa404a843f09fe488a003c00b0006046433386650cd2001c426809520ee10fc5b2802d02c12136003842500160464872800302322d94354806d15d9001e00581190cce14cc21286df0016000c08c805f0cce199421680070846025421f802d06e20dfc8668b6316e2451c1f084670792232c39c87a70d5a212405640078232001c872884c8d6304648724007884a000c21686df0232439406b83bb0d66000c5b88b5716ce161c00346a9800647b2005c42500062c0433386650d62215421686a90e2e46fc5008c0f17ce16ec0054a0181861c5c42690e30cce19a405e811902c200ac074885508aa4384158884918862d2c5f384bd0116456a426c00316d11aa600186b110aa10b406480bd084a046433386650cd21b7c4268b6921c6058401580e901ea088c8a988490d51215606480bd00062c0408c86670cca19a4616846d16d230e40b085bb0056088c5f3484d884a1ac40018c4716d22f54621858721c62d2c25e8a7a8d63032406180bd084a000c08c86670cd21ac4426842d14021c5c8df8a7310a9280600186b1109a10b421286df1401213606480bd00062c0408c9133228211b442685bb185d280606b8455019202f408c805f0cce1994334885521c6058401580e901ea088c354842320ee45dc5e88b47163e022c15b813f0df11aa622a80031602017c354808b015a1ab43d386b915c616ec5e98b4914022c82571c05f16a22cb45008bda8d53115406480bd00be01bc3548bc31676023415b80ad223a2c4a42ac0d708aa032405e80031602017c33386650cd22d945b89077230a2d9c1108683043e02345aa8ad9044a02b401c913f01351ac606480c3017a109408c86670cd221540b0802b03ba176e33480c90cca02f4333811902c200ac11180f501d2438c0018b010c42185416f85db08da1ac40ba8b51169224062dd8b3a8d6346fc06b845500062c0402f890113ce022c05686ad0f4e1ae4358805f0b0e2d445968a01856e45ca480c0d708aa001c5e988fb91f62d222edd0e30c42185416f86690192199405e8667023205840158223237e0f9c06b84550006017c2168a011202176c045867c9403313c5ec8b4d0b0e23ea480d1bf01ae017c48089e70116302a4f3cbed0b0e2f0a480d1bf01ae017c480808b15f524065e18b3b11f70adc4eb485587ce035c22a80031602017c5b8826911f61c5c88b918508da215247dc00316e22c043338b570b0e24048c2846d11f62a22480c00315fd23ee0018b7116ae161c13480d708aa017c2168b6d11962bea212c0030232279c21291948b6719bc87e4425884a000c333890111f62da460090e30b662d2a480c00308ea10b423984550186) (ReplayFast.packedGroup 6 0x1b6e0f58cf08d9339cc357cc9503d639e2231c15308c6082a310c65309f118360c085308b6741ac2984463a3321b321e8c2b71c7607ac640432d8ede1c6a101c67706cd04ee7d081eb19c903a67b58079856e3902005c0070c42185403c90e3001501e608c800700f203a487780e321b216ca074c00721b203a208cc00721de10fa03cc2030cd2001c1378359068a02cc877843f052602fc874867105660942003c0072336001c21f91b900ce01e405990e48067000c55d4007800e1c5c09d8b67065a04645b2806508be0f445a98b5b16c22d7c0018aa701c21c5c5ac8261222e01ac0a8807916aa005c0198049044e118c56c8b2f01a205d407643d18276001c0018aa700d6038c38c413b8276001c1e88003157a0384035871888c701ac0be82c9026904ee09d83d10bde001c0ee80190e2e481406e808f0ce207740d2824d0145077613d869a82770f4400387170c1a44b4357813b04da01ac364801903b904ee1798717222e000c562813b03024504560837700062b442dd846301ca09b436d8293044a0824377876f0e9210a2306c3d101ca001c03580030c1a1c64562460d800e0f44072806b0d5e183438cd0e924091aa60be80ca8c1b04643548003158248141bb811900062b0456385e9159e0f9403282f304c203941368717222e1834333861d0cca19a436d8293239a08945568575033e477437587a70e720f242f38475207a164c4fe46db80060d9455d46af800e0f4438b80030cde2acc35780030e2e2acc364c0e522111ace0d281cc8d6302cc05b85328d5f0124027845087a347f41e846ad81c643a2354c45f171d0f465c183d1171516e68bc820a87a3001c38b85b916f10466239914a800f001c00183d1154d001e00381190d522f3c5f88003157a05440f28bb08d5304645c1468380ce013403e45db8a0640ca2d9d12122d1162604986710cca19a4880821e8233001c2f78671000e199408c809304ee19a410f8223034e094c01080190b6643cc33482770cca024c11181a70b1116ce00190f3156d1626001917115610bc6062918c8233000c08c8ac505e22e2a27fc0d908b602b2212c6af01590466003811907a3081490242f1a40a0886024904c840b012403390f282a301348264119904205c4044800315622b1c5598ab700c6036422b82f3034602b435587b90dd208141128229044e2a7c556808f00a610fc06e80a2800f19943348007017203140b6811916c22d9c5ab808d00c609940a8832d16e20884341821f08c62d5456c8225007e03b40698b6882a309fc5c98b5700062a9c0f482b316a9046600381510232000c55e80c7017e19bc224837d08120f42159c04d20f9054608c8007018a02e400186210c2a19943348151158a2f4c15982df16920adc2128be504461ac41788c3c884b19a460941518cd2001c062866501721094111821f044a1a0c11084ff023202240b68150884b001c310861505660b7c27f8119084a02cc05f920500921aa42f541518d92054227fd0dd000d0bc60f482f08567001c33280c5016602fc05c866902fa0acc111801900f210fa159c007031619bc05980bf027643a4227413b800640f48228ab28233022400380c7227246543598119183e2f3c2c48c1d23560ddc2c3813b168603c415985bb17c22b7c1108bb1007e004433f87b90e6e44dc8ab42b3979e031c8ca8589183a161c33286690d5904ee0be8b828233185400380c7232a188408c8bd3187e452409d82df11f504ee0be8b8a8233001c06391950c2a188415982df023206049028683173604ec5bb82b70bb60bcc59d413b8cca19a409d82f3244910960018ab305e6109208cc007018e465433784ff24860462159c007018e465406280b90cca19a40c582b309fe16cc08cc11917d11b262f586b181c6008400c86a9881e01f22d9c5b3044505460018ad108c62ac403181508b67038c0ed42b38006199c5588ad1158240f459b4007800e080e341920483b7008400c807882a3000c5588ac7155a2a7c132803f01a603b68be809a800f1994334800701da0cb40b88bdf183e2f3c5f08589228216ec60e82b30b0e054450440ed81da2d84002842c81db00145ef40078006001c076832d040616cc0ed8abd180a2e0c0718bb483b7188430a82df0cd20bcc0ed8bd316920adc4d141db85e60eec310861505be199c33286690d521b2435889ff03b616ec15b8bda8d630eec35486670a661ac2364c471208a1ac6280921b056e2f62354c2f30cce1994334899b133e14042dd915d189d16ce10180ed065a199433485b30d92307a2d9c61501da080c1968621000e0b7c33482f30b662f4c5a48c3f22920adc4ce45b3840603b419686210c2a001c16f84ff226a0bcc21286a90b66199433485db17b616ec8d18bcd06ca2782354c2f3084a16cc5bb85db856e2d1c5a881db0b0e2eb22d9c0b7018619bc3328669133e26742dd8bdb186e1604227844918a2012481f4425800619943348ab1154a48b4568420381da0cb43108615000e0b7c3338be117862cec15b813b0776432c3338c45139d04ee5f189e713ad03b63108615000e0b7c001827101da2d84553806701c604ec23985b282772d5c59782b7000a2d942128b6c81db001c09d80ed00da11cc8a082710cde080c07186a881db188430a82df0cce001410180ed183e2f3c60e8c231686))))) (q (q (q (ReplayFast.packedGroup 6 0xac435d8e851c12118c39a46bb8346096435c86ed224607ac38a86bb19e11c5612c82f302e20cba35cc20b040e0bcc1148d6e85bb0f4400786b905623e9c73c81711f2a0bcc13081a305b91ae610283d10d721c6236ec3d909f11ae61e882050d72003a36dc20b22861c5235cc6db0562068c12c81eb192a0bcc0b882dd8e36082a16ac2d50c360b721e8c00f056239cc7bb8f5b1ec20bcc13083d11ac608a410486ed22461b7455243d19eee3d6c7b0800f056208146618ebb1ce60f44716817d02e20bcc06e8261031e1ae41a586ed22460ca2099c17902651f0604490f881db021c07647bf8c6e463a3dec0d917810ae613282b88f73118489b47b78b1e41ca3d7c05720e11e9e5088a148bc3021c2f047a38cc642a23cec00320791e6e1fe90688f33199c82e407780be01da2e0c65f0b8116fe32f85be8b7b197c2de45058cc2141204dc0870135081e0458206879301941e44429811a10a21e3c065078d0f3603283cc879701941e541d980c60762097c061025d04c60308130825b01840964427811a109a105c08b04150bd633182f48a13198428442f98cc60be217bc66305ed082604582088f1f01a489046c38f5e1b0a3bec7af0ef91de63df87a28da31efc36846818f4e1a023a1c7b7185519ee3db867a8e571edc3a147298e561ca2389c72b0e251c1639587048deb1cac37a46e58e561b9236cc72b0db11b1e39586c68eef1de43bb47698ef21da23adc7790eb51b5e3bc86d686f71e741bd478d8f3a1e3a3c4c79d0f111d063ce87408eff1e743bf46858f921a1238fc7c90f19175e38f85d68f2f1c7c3cd47538e3e1d4a3b7c76f0f311e2e3b7878a8edb1e5c3b6467f8f7219fa398c7b90e6119b63e3866c8f4b1f1433647a38f7a19b23cfc7c30cd91e4e3e0866c8c131e94304472d8f461822342c79f0c11175e3c985d686f71cb41bd40118d0a0042340c681002119fe33f80108cf719ec0084aa585e605c41308328954703c4030910a953f01ac87045078cc2141a542c093211d29ce049908c94e3015c83c45758c5a15d22e5c6650b95078e03581e283bf01ac0ef41e180d60782111c0930445086e049821a843b024c10e421f8126087a504c09320610c3e334830e8cab18ac32a44ab8c5e12aa289c6670a25173e33285ce8a2b199c28a45178cce145a288c6670a2104f6034813c8103019c04040a3811e028a09bc069026d15ee316857a8aef18b42bb45798c5a15e2258c62f096112b631784ac895318bc25444af8c5e12ba2e6c6650b99172633285c880fb019c03e46578c56195a32cc62b0cb10c563348314862319a4188430d8cd20c32500c0912055056e048815a82b302440ac415f8122057a28cc6670a310f4e03683d287ab01b41ea400b8846002a216c171085927fe001916093fb0e1482f49f5809a410a4f3c04f20912786035901e93a7000c56849c380062b324cec0031595266e0018ac69333000c562499580062b024b5c003157d24060018ab691f7000c559485580062ac2426c003155921260018aa49043000c55146e980062a7a292c003154d04e60018abc826b000c56740ad80d21492007c0ad001e1ba409c81351cf104e636681390e6a39ca09cc0690d9604e23cacc6b02c6315a3a4cd630e8b058c6e1473982fa01a487546e9815a1ba476783c382fa0f0a37bc55100611bce3ce86f28dd3003c37486f71d751cd60f58c948def07ac65246ef86360932374c0ad0d9b05f48b143c381ba064209acd6907863b3c034817d02690f0e07981631ba1003e056800f0786399c3658069026a45ac36446cb81e61b266af81631b39003e034817d001d0f0e024806921e502b605683c31eee3e9c77586bb83ca1aae0a88f408a4b012486743c3878639e47b08f951c7602240b882f304ca068c15b8734878708141e1852503ca3c8c0a88ec68a4b1494709815103ca388a292c4631cce0adc0ba81a30116096c179820b0dd21ee438a91ff06960b8c76e446388c6079427fd04d009a39ba231c2b702ea068c045825b05e61cd21e1c0671ce6358c0b18ebb234a370a141c17100c60adc35d40ad815a1bba0a9c08908c502b614183c31ec23d6c6618e731c5a022c179817101e214940a98ebb09fa035402f808b04b6037435c86e90f721aac27f80ad1f12115482844ff8dd21ee435584fe8d73022c047820b0412067c11290ed1e311496179808b04b61b343cb86ed041608240cd819f044a444c78c43d181e205c406a805f05e6022c12d83d102a604cc7c48ebb01ba14b2099c52502661af4196832e8a4b14945bd832e87a3017c04586cb0d9a1e9c3cb86b90dda1aec104813f044a3aec8c98dc287870f441e146af80a2045a1e1c6af04ca02240b883c305e6068c10586e90f721c548ff813b06960b8a1e1c7191f290a0e37783c307a23d847ad8cc31ce6358c12d808b05e6035411482090dd21ee437b8ebb05060d2c0c9428384b60a0a27fc05f04b613fc7c243c38d921bbc044817107863d847ad8d6304b60bcc11482090dd21ee438a91ff0dbb0d2c0c98eba878705c4044806304ca1ce466c8f951c7635a417981a301e2033c01a820b0dd61ba43d387b90d021b74355801103b202b41b883c308aa3ebc1ebc06d07ad1ce6132817101121c6417981a30e6b082c38dc6e90f721c54197471983d63342377cf771f4e) (ReplayFast.packedGroup 6 0x3a34743837d00b615c41dc84a3089d0ef6015811686e33a1473f81ef1d2a079c7378d4f006a097c0458063077a0dc403b86950e8617a4747845d1d2d0ef61b2871486e339fc0728d4f006a362c55b83d904be068c0458063056e03ac09686b720ce19fc2128371077a11541e78e8c96430d7c33c4b1f83ce471c7374ab7962638223c7c4ff0412003c3c780df01ca3bac12f81a305e6082c375911f03ce0a0c58f478f89fe08240f3800f0f1e2adc7a08fbd1ade3bac1b281631bce1c56176871505c52ade007820909fe079c3c7825f03460bcc10586eb223e0a0c55b8b1f8d92384c83a8ea8956f082412f81a305e6082c375911f05061bb48918699001e13fc0f3878f156e03a482a8b1d83de39447208d45006a0bb403b86531c9a0ff47254ab7956e2aec589c17d17692ade6a281631b091e3e3c791c71e811e3e12f81a305e6082c375911f05061e3c55b91c71d512ade0be91c7176a3cd23c7d1c71c4513fe104800f09fe1e3c55b8c949603116c7474ab79cce45bc73f478f8f1e2adc5764afba28611745864aed99ca32941ac83d095bf2bb45864ad995be0a4a55bcad9156e2bea57fc54b21092bee04b8afa956f45bc8ea8ab695b32b641028afb8d721b2257cc16f1c252b6656c80ad1ad6413400b90e695b305fc137916f1c82097c0d1806302de2b646b54aed8526450c56fc225040d2b66033808b011e44f4065822508aa45ea27fc00f09fe1e3e07180e5194913fe104800f0f1e3a1464a8e670442353c27f8e0920ae2b3e1b28e7e89ff0adc0ba84ff23aa362a27fc25f034603ac09686b72286081c11584fe8f1f08240078acf15a2025c12f81a30d92329477582f304161bac88f82830f1e384a568c09704be068c0b18ad119e21e54179820b0dd61bb488f9123050603a482a8c8095a32b448ea8de695a3097c0d182f304161bac376911f22460a0c568905706ca03a46ee4ad1a3aa3612567c00f0412097c0d1808b00c62b3c5688af515b233c462b82f3011e082c3759143223e2c341418455190201a4065818b1a22116c6874ad984be068c09d8aed1add2b46567820904be068c045806315a233c462b82f302e2023c10586eb2286447c586828308aa3204354c0690d512b46104825f0346022c031800f00ce08846b782f302e2082c3759143223e2c3414184551a8a05f482b80cb0fbe0d8c1884acf8412003c1388ad9159e33c462b82f315be09245684acf84e2097c0d1806315f22b3c6b84af9850e44f257ac1711dd52bb636482f30f1e082c6a286eb15c7447c1414adfa27a329256cc00f208e0a141b28d6b227a3392567c08b1ade35d4179817108ba16e2104c00f04123aec0728acc841339cc7bb8f5b05e609843a48cc3159e358c067800f02c63aec6e180e515b22b7c14982250e72082256fc00f1d760d947b54ad981ca3ddc02f80c515b203a40c74ad99eee05c4130808922462b642124739a1fe1a942f040e986960d9455282b10e7203a256cc2711f1a11747c24ad1862217344814acf9d761d24661800f1ed63d6c06f8e7306ca3e1406b8acf07a23dda567d1c71e32067c044826105e605c4105914301be017c5868f8508b614b47c44acd86ba0f42565c0d71f092b1612486788e9339cc56287491d752b1e1a3829d20dd1d268ea8748958b04ec0074335866a032a3e2c18d0f892afe1b983c68d5b178c065413b80ce1ab2007c00f1f42003c09d8f96859b0b4c16686288f8b09f482947358a96173a09dc00f027639fa38cc37d08c711c41e7400f801e118c38c8f611d9e39e46b4916f19b2058c6e88bf517ee079c0f78f2b157e3ed238dc51f09551c6638d800f0e32399c8b787348e331c6c007813b1d8e45bc38c471b9ce61c6c7ad4463801e1f142318ece869b0aa437e87210699004683380108f8b08143e287191eb52b0e0bf91649583092c33c4ab3a2b21eea3e2c7c5040a07ac09d8c94954718ac33c47c58e3639ca3b7c76f0bbd04ee38d800f03ca07ac0f68aa302762e2c5c48ca51d523b74781804d0f8a1b2209dc1ed03d6079455991d513322b0c659813b1a262afe02b87c4957b0df41eb4ab395662aee6b58ab782c63772559d16f0f292a8e0f58aa308c6088409d4ab18a3e19e2556c47315530df41e74aa7809a412a551c2051949285613e8346942341942b3471b8e363aea3e4c57107711f1e0c491628f8b1ebc53881170ada03e431482c70c9e0ba23a2c2c505c51c6e007871b1ac608a40688745198607dc7b58f8b06b6358c01a8749239638b417182ed0562194c7c3814315461adc350809a8e8b47543a247c38cda1ca41a7438387060e04314471b9ed6003c231c35b01ba0f460bf818e85bb1c1c37d400f801e0f4416e84631cf23e546b48ecf1f4e068c0b18dd104c20bcc158817104161bb489183290696475409d8cd903ce3cac17687158c7e015c53891908d73012c825446388c63b1c2318e6707a2003c15881a304b20b7435c81ed03d60794376912308c6329476e8eeb154a0d2c3648f031d52012c3d782ed0b5201fa35cc2070d7208a46a7446387a2118c0f281eb1e46054466846bb81e604da355c40b07a9118e1e882dd001e0ac423186ab03ca07ac737815119291aae0d182590d721bb489181e503d61aec3558cf08d7707ac0f28aa50696415c65990750f29118e1e882dd001e)) (q (ReplayFast.packedGroup 6 0x152c2ba4acd8cc6022404587bb0532456417c4acb842a0c32561c28d0bdd2aee14c82f8956f13bc84b4795834e08723a4c1bd04711d1634986488e871b4438ac089010e059a37bc5070dd61d9a376c7ab0eae044c24b46eb8f5a192236dc5410b7d1b2e23f85088d4b09d4184919c8d43023c06e80ca8b73005c0e344ff8cee112225fc51d0a2d0f461be8405079d0dc625f858a86470bcc197420b80ae0732104c6a10e6d081e31681cc839f073c7d883f71f51073e1f083eb1f59054e0c180fb02b104ee071812d809e4102056c62920c200c42a681ce814f05d415b812c80f3034c020809a80e7056486b81010a21003e00780a700e63d6c7638f9706e233441b2807903de3e7c8f082ed1c72194c0a18f9c80f30dc46688dcd027e1a9471c4073814e01e40398079001e02b403c800f064633941028fdd01a635aa056cca502762ada03cc0791cce01e41048207014e02b40074133831204da074c5530ded02b612f81a300c602b407480b302da0634137808b0d963b748da83590e2903a605680e902661aec57c826f04be068c031808b0d963b748da835915f504ce07491ef015a097c0d18af90266068c12f808b00c646d487f820b05de09bc76e8359068904ce22a8af904de384c0788edd06b20d1429982ef07a102b60748af50266054c0c580ad1dd5054e57a8eeb0346097c179820b0dda448c27f8e1282671aec09940ad8346018c36580ac82672bd412f81a300c6022c77582f3015a1b6c2dc80f1056e054c0998f008db7068c7758af500c602b40d1825f05e6115470980f102a613f429943d189fa054a074c0630346097c36d8edd01d21d140748af51dd602b41e8818b0d973bfc22d8f0087a31154074806907a2058c77f8d5f08ba023c06f8f0504e2032a1e8c45501d201a46f983d108ba37dc8f28271004a2ce436546db9dba0d641a58af51dd60bcc10586ed22460caa1e8c6db1be503a6709813f1b3901e6103800f00f22b3c1e180e5018a05fc0be81811d0a38247498b0104be068c031808b02ea2b7a03cc00f014e081c104807901ca2b3407480e504be068c031808b078603140b6817d03021bac7f883d11fe51c5687f8ad88dd7097c0d1806305e602b410586ed224616e427fc2b7065d03a612f81a306ca03a47de407981ca2b341918abb06463ef40728079238e13fa1e1c0e5031d01e60d1825f05e6082c376912302e20d2c19483c300f11b6e22d8df489ff068c0318171015a13fc0c7817d030216e6725845b1c9d13fe09f81e71b6108261048ca5001e2dac73382050d91082600780e5040e097c0d1806309fe475464a8d0f0412063c1ae8cf101d30bcc36d80e889ff003c1918ce5001e0c8c73f800f0646081455d43d188b62b7a104c16d02fe060467882091a210c8e1b28192840f081c75d422187120e1c31442078e92330c5658f6b1f0a1d24661800f014e39cc02f82071b860d9407283d106ca03947bb82210e2a3c62110c171033e02b422d818f03023e22104c45b0159081e072813f1ed62c4c71640ad8116098417985b8814f0c8c05380ad19a2035c7cd40ad814e3b1c05383230442359c0698f9a814f0c8c05680d71d1e0c8c056800f014e035c3a18efe814f0c8c05680d71dfe0c8c05680d7014e03341048207001d0a0e1b18678840f068c7f882f304161bac88f82831c962c4c7ee40ad8646003c0568c950276353c0698e8e815b0c8c066800f015a081c5b58aec840f081c3ca84ff0e863b7255bcd5f01a63bfa3a1c17f06ba03340c744ffa2de1b22103c0cd040a2bb2056c00f015a081c5b58ca4840f02b400782090646081c8ea8ce4840f029c0668b6b16261d0a056c2090646029c066800f015a1b2409d8ca4815b2b4427f82071ad602b467242078346081c3a144ff83462c4c3a182211ade13fc6a24743834633c464084ff85e60a0c8dd820a840f35ac89e8225040e1bac7de8ae31c810c8e007832309fe1d0c7cb4a7184de03941ae82928e870d6476386e781ca0f4227fc3231f2e0c8c10484ff001e079c79187430dce3b1c1b282ed14e20b8c31f82de8e873c8c8e38d671cee058c6e646e79d8e1a960728b128d33103403e44ff8646003c66883719cee2dac6e6813b02c6359a191c209001e068c12f84ff064609bc1b8869903ce07bc7378e951cfe0d647338d4f006a039414982250e86081c91580768d330dc413781e71cde39fc1ac91cc86e30dc40b686991dba03941ae81948d330dc40b6826f06b21a6457c82c5068d1a661ac837102de079c352816d04de0394149822522ca068c12f82070dd61a6458e46a58dce0d6413791cd1c462b0c754437184be068c031837103de1a947ef8ab701ca3b7255bc26f01162adc8da90ff040e0894149835d1db92ade2f48fdd08ba3f82352c6a501662adc1ac826f011646d457dd0ff04160bbc1a24ab781ca3c0c77f845d0bd23c12352c35904de022c1498225040e450c87f8b0d0d4a17846b985e91ae211746ba478f81be443a1b8c26f03ce0dc41ac86e7a38e3cd21b8c0df04be068c045806303de47341498f4d044a17a41038f4b15f63d3a191c4ff0412097c0d1800f0f1e3a1458f83711cce2adc34a86e704160c8c73f8365121d2ade6a7803503ce01dc73781ef0e863a521b8c4ff0f1e003c1048b1f06e2399a3a1ce8f07b20ff41f383f31d22) (ReplayFast.packedGroup 6 0x44c48f482d82261f9a3b1c76302cd206633483170cf12056025807e902713bc384480b87261fd62a085608bf317e42fd8bea8f4705fc5bd43af887211421cfc39f075e00c22b4cf591ed616ec7ba4327806a03b2007c839001d0be6273874485eb15c4226400f801e217a0e5c09501260bd2042c10d0999003e042800f10320c9c5ef80bb0172025404780150126009c048844f0a3a22cc0a782f9119e1cd445e81cb0692078c0de8be10fe9112e1178d64813306f42b4400f801e02643d1844b104a202a225c00f01321e8c225880b817a02e4048889d0a5620c2225c7a30895003e04a80910a42003c28e8514801f02643d1880b113a20b404a80910126003c28080b9015e0244409480b913a205404980910402053c73a40998f4602f405c8091101614ac41980991d0520ce29188ba9063053c741482d817620a601381e290171e8c412844b8e5a195c32c851d012a023c40584110895202e04a808f005200542d283b908a11f5e2d586568e5b02f405c8095012218642988518864f198c4058833064e20c441288290f4a1d6c416811316b514e65c1853688c316ac2794327829e202c4198663105a40d4283432583820ab217cc29b0ba60be215fc72d0eb61252042c2bf0cc61f5c042883310521eec41290991062053c283882c810b1f5c15f86630f462f7c04285d50ef21eac192902909a22212192c8250132209445d8bdf0f460afc3eb8663010a17543dd90990a0e22b217ac6170b9d02660a788ba810b18dc3318095011e0214049809117fe1e943bc87770f5640e432484d10132228c39a889e81330a6c10082f51cea38dc6b28f97064e0c9404c8bbb08ae118429c4bff812a023c04985d311861cd4449851f076211423ebc2bf0f4613743eb875b0922198c0478025002a044c08f84970bf2192469782350f55205e1d490848faf198c3d987a5205220ca15fcbdf10160afc40587a317be209440b80910fae053c703812b1029204e0c88e62857f1f5c14d8025002a024c0488813023a043c15586fb0e0e0afc40a4bf985561c143da864897ef023c00a8093004e2fd60e6825097e7023c049824e97e31dfc3804839863620e25f7c29702160aaa5f6c29705552f865f6822b17c239b25f6cd431a8e0adc6a44b25964a19b25f2d06323412f6e31686788f471e8c17442f984020be2422c5410ac5207e0498bdb103e058c6c8481f811e024c6ab47f59e42387415b8f108fb711fc24b47a38176009c0f18bdf108a207c3d1810b0fb51e8e4128015015e412c05c810b0fbe1fd40a78bed17ca1e8c0c88ab297db024470281d70ff91e8e15b81e70f452f960488c8d056e32441ad8c8a857f0a6c15f4825812a024428d8be4903f207c0128015022e02ec01381e3015e412c5ef80b903222fb240fc845004a005408b881f0fb60a6415587030d8a1b5c5f781650296053c03a8831104a13bc5a34bef898a2d1c0b2814f106121164238845103e1f6c414829905561c0c3ad84cd1059211e08581130fd521164238025002a045c5ef809301221fac422829b05561bec3838885057f18f40958bf3057d2fb66c78c5b1af20adc0f58d9706b2364a423cbed052e0aac381875b16b6211a5f6c025002a045c05d802703c62f7c5f68bef0536024c04882ab0df62fc45f9812b056e22740a78d8897e735f41798d7697e30a6c383915905ee053c44e863d21492fbe14d80910fea0aac0a786fb1aee36248ac82b705ed2fb604a80910a3a145c23d829b05561c0c3ad8b5b092e137c3f844cd88fa133424b4beb892e2fa61558be78e0a1d725f2c4850a2d2f8e00a8027038d2f8673482b71c052f7e05c802502792ace0488e5e85f3198c55982f897bb1e7c3bf856097b7024c0488e6097b3005401381cc9073023c049918085eb198c17a46918d221ed2419c0950126174c2ea883310712b9601a807715ca1782419c73510652be657c879297ab19dc1b74bd384e606b434d42358dfa1de411a82ae85eb174c10087bb22b20bd25e8ca1f09a22f3e2918bc78e1a2f0e3b985369783022c12b91b4977f069434d43cb8b0e0f2a5ddc0f116ed2ede0fb8f7281ab035406b8f2c976b3bc429a8ef2976306141848158975b05fc0654ba781ca2e8e0c080ca973f3f2c1f98fe2973711cc1ea4b9784d6172410e4b938a82159a5c7cd3b028634825c5c3fd07e639225c4c05702392e1e13782928b6f16dc23c4b838eee1e925bdc09304ea032a5bcc0eb01e2348a5bbc06124752dce2b881cc96df067c11591c885170a2c18d8b6d813e093a5b5c4670afa0f225b4c18301f604f25b1d0930e452d86198829d06192d7e29f856296b711f42638496824303d40ac411b8242005c08d4b558da21dca5a9c3a709612d463119084969f09d41a34b4d890a12a23a4c08701161d225a5c6550c2e15d25a4c5a5159d2d1e28d848509552d1624284ae9687199433c4b418b4e421259ec485076212ba59dc4d10a6d2ce63cf878d0b7d1bc638f86f0966f0ec42bc4b338c0e0aaa597c21506252cb626590c0964b1b640b44b1f8a96172258ec51d08721442589c3ad21092c062a7803095f7022404686cb08fe1d9c57cc759092d2bd62a7854d00611cfe143873e95db0c6433c4ae3a38a0d3a37ac11302d108e637a823895bf022404582990e2a0be456cd1590d9d2b4610a85ca959f))) (q (q (ReplayFast.packedGroup 6 0x7541e28ce283ab0f64033802300260f9c1ed81d487970494671412780e216ac3f18c0f00e219343298005017e02c40358069003e004c0cb8c51020a049c16a82db023a0c7c14e84ef107e218437f91ac824f01c42d580bf000a02c40cb8c0f00e2194c1ad806d00d601a4033805d0f9a208c76d8eb71942383c22c82b701ae049c0958ed7142a3b9c1338689079501c605f8005016201c40cb8c0f00d61f4c3ec87e7027e1fdc27788611852129c43a82af0dfa1c841a9827f03ee2d823fbc7e700e21f6409f80bf000a02c40cb801f0026047461447e78fb202fc00280b1032e01ac0348e1903de38323ecc7d3017e00140588071032e303c0338cad00da328c0358c9d0b02007c009887709de223408e810f18511f4e002807106b602fc058819700ea1f2e0368067195a0f9465144618782342a038c35b00e232446174071981e131403680670fc613bc20e87ed0fce0e4423e84950eae2f0a002cc0f098a01b4033807108c2194c17087d9052e00143f184ef083a1fb43f3839108fa12543ae870507521fdc0df82a8800b118403882e1181e194c1ad862b00ce007c0098c2f0be617ac1af8c23051a00143e986790376147c08e882d18ba0ffc6dc446180e2303c03680130042118427787e3186a169461087f7039a06fc799446180e2118464887fb187e01ac4508f708133175404c44c386360a341b7446198ae01c41ad85ab00da008c00987e3078b0f9c1f985a507723f120eacd4519c1074e03681d307ce0fcc6f441d380da019c63483db18cd01c60e98c0f00e2194c1ad80c3017e13bc298887f187e019c1f38cea83a701c42308c0e824b0f9c1f98fc480e3303c1ad806d00d601a4033801f0026307441584ef083a0e44261811d024a074c0ea81f700e238d20eac06b00d2075471483651c190756035813f18520d946dd41d380d6019c00f8013023a042c62f4125983a303c41584ef00da019c1ad841d0722130c09281d303da007c009811d00da019c0ea810b18c231a41ac858118ca0adc41a41d5803e004c08e806900ce042c62c41d380d2019c0388c88824b01a40f781eb00e238fc1b28e1880e3007c009811d00da019c09280711be204fc685412580d6019c6e5813f199501c622c801f00260474033805d192a04ac09481250f96209c41a810f03aa074c1e28c7301ae01c487b44c3981e131432b8631192230fc62184c3114316047f644c3906a2234450847d0256130a60ec63f05c2195a415c35b183a30d40338c3707ca01ac1f38ccb188e075c1e0882a988f01a40338c8900d6332c41a82b70be60d6467a4c3780da01ac03380751982342c0f481ed1962308c66b4c2f80da019c617901507fe342261ac35b00ce324461f8c2f87ce0f9468f4c1d904601a40338c3700d630747158e3518f207dc0fa8e291846386a607c06d00d2019c6178d57181e42c461a841f0fc6208c64888710256396261acd57186a1f8c2d28c6a986b303c8588c2f0b5231ac61a8c4698d7303c6af8c2f00d6004c0108c87039a31ac6558ca51e3531ae0f381eb1d5a0d947974c0f981e30bc1718c6a981f357c617863f0caa02fc05881970026008465581e7181e3ab26afcc2f00ce324468d4d57985e0d6c6a7cc911a9301b40338d1b07ce40426a3c06d07ce3be21a6c297069935162d283b89a8712dc70d4c2f80da019c61785ab083d3446036806b00ce3304679cf1703e23d7a66cc1e503ce3372668cbf1055133260f581451b5532ce63d814118c132ae0358ebe86b732441ad4ca586ca07c47b14c4780d6004c01081cd0fee06fc78d4c2f985e134c2748870985f1f8c26787ec86b730bc80c806906b6395261acc350fb10d6e036835b096e40321adcc2f194a32cc664835b017e02c4033819719550d6e03382e11056311c1ad8caa999330bc6528cb319920b8464a4cc9999202fc0588069032e385a664cc2f017e02c40cb87ed02863c2a659c06900d6019c7c88cc91c66050c3f64ca580ce32446758c2f192201a4036806b1fd23f5c7228f7107d612dc43890970c7e325645081d71055324606180bf0a61321e06180bf00d2315c63581430a623912635c0c3017e14c47f44c57818602fc033853119d530be06180bf0a6230ba628c069189e019c6504c4f9b2a04fc7074c4d803e004c08e4c498cce429a617cc490ca631146174c49988a3b8a623c06900ce321c15b8cf2988b02fc0588190988701ac0348067003e004c6648e33027e04746e44c3f80da3f5a61ec63f0cad30ee37e82aa9873160462f4c37825621c261ac1d70ff530c6036806b07da07bc7bf4c2f80d6019c616cec1195607bc7874c2b862e0daa416c10b105930a60358067184f36946c781ef18b530966eb8c6103de36ea3afcbe72359130e261875f0929308e0098021234e0b8a610c7fb0fc60f043f64c1f83d6079c7924c1d83ae21da43ac1b7037e15ec43a4c1b80da019c67181e71e6530660098c1380420732607c5a50399302e20b80809813412c00c81e2980f088c10e829d18030c641874bff830604da5f5c37307ba0f1a451c0491145104e027841297c3115c21383950e661d1a5ddc473079d2d8676a81eb1d85233e06380b7032d22f60bc8269065d22ce06e80a2915b006408b48a381b601f244fcae30c9522763cf878d0b79221609b82de90670c5c5b048318216) (ReplayFast.packedGroup 6 0x63a310c0e31815074e040807f016e006c1e7412789ba134444140a7988a01a40338127014e31d4034806b07ce0fb40e98e571c5e22840f38e2483a701a444c83e107ce391a093c7c9014e074c093813f07b21882201c51f095d074e20187c90fce029c36e806703a5188661084f883a7194c0e944038f921f9c3e58653024e1884622888d0b1e0e442628b7308061d043d887fa96e7029c6228b72892b11fc24a488d80ce04fc65347cb8c421f243f380a7024e1f2c1ec8c43027e22342518c310cf2019c63f8ca69863019c632843e911b01ac0338c31111a1604662488d821e2232618c0671a31308661a80048f97029c1ec8c208c43029c1f383d90f921f9c62286210f95303e346864a97072e0c29d4bc18a1e056a5ccc1c70af12e168e490ff17812dce1f083e707da01b40358c371d7a3c2445081e71d551f260538b7307ce0fac1f08fff00d63e3c62a8127020a0f6406180bf170a12f480c852b168e1f240f38f50970b049c5b9813f0fd92dce0938b73014e05046074b7380ce311465447e78fce042c0934875988a31423f3c06710ea01a463e80a7186a21d403380a70fce339a43ac0a707da0f9c036806b17323db47f381e711423cda1e2c177097a04ba053c06d078a029c43a81251fa521d61e2806d014e21d47ec83ff1fa52c4640c815890eb01b405383c500d63da4009802103ce2dcc7994739a38a192a053c3c5014e1ce443a8b111142311a588c73900da01ac5888f8303d63eca588c3ff186121d61e2806d158a0f141ec806d0c4221d2562cac507e60fe48074ac59fea0ffc7fc487590ea0ff41fb8ff490eb3fdc1f9900a8e730d940cc40a7878a049c0368edb19563b34053806d170a019c4ca8ac5088e3bb41f98ef6814f01b46ae80691c2203ac0358eb9020a21d406080bf0162007c43b815905de2c44774817504ca0adc05386bd03ce0cb4753832906960a4c112823d0e723b12588c01f017e056417780c1016201b41ac8bb11d8a2c4439cc06b00da3ae40d1825f019e1ce48e44cab878a01b403581eb1d71329628e844e988f311c0368d111907079c7944c7f86c20662636d0851897188c25743c580ce01b46228ca283a720d468083db1a31049e09383c50fc6074a44cc06900ce31fc1ed8c82906b0f9441a41d380ce074c636479d8a42030c05f806900ce008c00f8667109248c486684bd0f3a2262093cc4b07e6049c03687e31bd9321e117809a9897049c1e2806d0fc637a25e1c7b10c95049e03a8127078a0f845e18c35897a1fb25e1c0690fc636021e2cbc3003e004c62583c500ce20840938c3508ca321c1ec8c43178601ac0348ca507da37ec6c38dc502ee32ac69c8447158a07ac6e94ac5818202c45908ac5052532ae033882107b2310c01a80cf1956374c6658b2100d6371406080b100ba0a4c2f482251bfa099c0764ccb89464162655c06b03d63712652c06718d90f1661a8c8717860f6403383e707ca31cc1e283b120b10f165e1802300260f641dc84a3190e30d403383e7104202fc0588c5b078a065a61ac06d186a31146cd4c35986a2f0a645c705055d321e5e18c87186a377a643cc8700ce2f0c1f38c3518c5321e5e1806d186a376a635cc6b19c60fdc7e24c6b87d60f746704c698c6a1922633d0bb0c8d319606180c1004648c4868800697871f8c0368bc318ca37bc1fe8dec98cb0fac1f38df8978701b40338bc318d131661f38fe298af0ff47e94c5580da019c62687b718aa0f8c68c4c4d87d6313262ac06d00ce1edc68e4c4d87ce0fb480d4c4784fe07ac6884c438046004c317862d0771002e0058998987f3b7c1f38eda986f3bb41f38eee986b129c6264c2f8bf60aaa60ccc1907fa0ffc8094c19a01610048074c0f896e1fb25e1cc6f07c631b2093c067024e00145e187e30dba31ba41ac3df19f520ae2a085d10ac51fee40190bf0ff5082e33c835f05d9049e093883507d60f8460c8c0f105601ac0108fff185e15c41054c2f9ea2079c7c74835800a20d44158c2e98470f848014c19981e0f640368c19184610041fc8c35188a3be261ac00500da484c6228eec985f01b48054c2387b2001441a806d000a13e48094c1987b200141f083ed07d6306427c900498330fac00283d9181e484c1f6882b2035303e4158c0f18320fb46fd4c1b8dfa0aba60ccc0f00da01ac6e081ef1be1303e4158c0f00da37b2607c82b07c237ac60783b1183630646d94c1b80d6079c6e24c0f87b20f846f5806b1b8a1f240f38db29787001441a4b999fa62d861f08fc88f93008c00987c8914315c460c48779cca058c6ae482b817e02c40c8882a8983181c2fd84c0905720ac1fe83d9000a13e46a3487580da01a4708813f1b3521862238ac4907f10e42e4482b800a20ac41ac4e7099e2292415c06d0fce019c0938d06904f2e64213482386ee109a3f3c3d9000a1f9c27883e31a9d1fde345864a8fcf0f8c06180bf024e35242958b470fc7007c00981168fb31eac3e9c6fd05511f360df91a08d1341ec32543c58c5e19e405f80b100ce007c009881906c20c6c051815906b7316c0eacc5502c6322a093c3d9000a13e2038c0bf0162065c6284005817e02c4033835b181e00140388653024e0f640ea8197078a0f9c1ed8ce1094e314461043c58ca601b40358f690b4a306460d41d587b201b403380230026)) (q (ReplayFast.packedGroup 6 0x108c0ca89b9064e2f6c416479b8f6e1e6a416cbe1105a295250dca1b14b90c9e0ca824108a619a418c8bdb047a19a418c8aa3064e1e8c5914327854a005c120866906322a8c112813b14d619e45e98c01163646a419349b98482114c6ab821103fe0254211803102b60ed402c866906322a8c33c861318020c7c4dc8be110622c0a44fc89f151a2a645298aa114fd2c3e5108a231456285c550c3c10a464042535c31f13731e8c375482d950629e423f8b2c8f472a2c23f8d10808f054c6ab81ff012a108c9178023005a006c1c6837f023e20b45da8241051e08f439f857914d619cc4dc8047067a1e8c1728aa117c22dd4532404782da48bc016801b023e0dfc108820d20ee07fc2118225180e078c587819317c2011c5324b0f842208346038aa1990e29b24dcd22f06fe0e3411e85790046025439f828f048209fc016801b023e0e2c33481ff08462c3c182833d0f4618a425c85eb0b5619345198aef17c230dc4dc8831154128ce8d48d6714652c3e917802d0036047c1bf8211041a41dc0ff84231802301c14a8b0f1ad2084410681e302da08940c9804695432fb45b18352808f044c6cb8d8d1b3234946d18d9f1b36363c02380d308b601945504b9397c228a2587ca2d14da0d4c3919093161d29ae917837f0482114a530c0d90cf920b60a9922f005a0dfc1c6838b1aae19a483b8423044a0534185830902b605b40bd8bb5048208f42bc8d6b01db15e40ff84530ce618a441680ed17c2295652e8a6314372f4452a40ed8c6200b400d811f01da357a416c63104fe00b400d811f105a29ac50d8a610b3a2d561a991c50c8d20b607684b90bd503b62f4811317262d544168d251b36368c6d38d971b1a034c023806508ca09a40764d5f9726044c41681651b1a36942ae8d5e9ad748bc016801b023e0dfc1c6838b03fe108c3158629097217ac2d5864d15de28cc6b4cbe114c928ce8d48a331b4130de50d8be114312bbe5c98b30923b2bbc61b892512362f4448e4b9f973e33a26b3cb931b41242627c87a7186e2cc44844d659ac648ba3b8d0990ee1358e00d81cc9abf1b4c36787ad21321b2c5408b930c91357630586789aaf0a346a7828d1769353e23785ee9a9317bc11f86789a8f16942ba4b2d965a2a5a569c5ab0be5054e0a9851d15a6144a688c1131a212b4e308851d0cce2b4a060c0c100612cb60898b2c9a8b147428986110cce2bb2688ca7d15362cb631a8b2c9477136c2638a3a94af0eac22946eb943629ac52b834f0c6a1344375872299eb1d743828bec990f2a6c4ed84dd052e044c85d902898cb2b8c8144c0b876a2f060e285789763169c1d4841c972b424c1554b8d82f6032a59cc1b7055d2c3e08982aa95c306fc58a4ad38cf208fc570432795a62c3c03183269657197c59c4b2394c229ac0df859d1d6128d65f382ae905b044c0b290a10935054e4168b231656054a519ca350cbe2f0452a84cf146528d651a84cf14ad2d560898b54970309dc2f64b558a762d540b24b7782262c0a139c1ad04e6088a5bac1131b292cc60898da09657006400b8223018a0562591c0b50166088c0158158963703d408f4af789b613742638a3c95e7136c263891282a710c4605851d105a199c0a9823f17692bbe61a892515d7134448d4ae188622ed256dc17b0329054e04a8679044a054c56bc26b1769054e5d881530446008401581ad0196047c0b6817b16062b6c01e8b8d172a2e045988b7501a6116c0308aa184ca03b2416cc0b0a3a10c421a8667012a089418c81570612084433c882d181200c454ec45300b60a3c129482d8026047c036806b00d2019c02e8a9d105a0c9e5958b2316362c3c550845b01a605e41328326953b2bac54e8ad315de2bcc57b8ad715c205e409f80d708ca03ac25e826516ed302e2188bfe981308340aa80ca97ff09045da4bb184ea2ec40c2801f01952f8632f8bc18ba22f02599cb33092d2c963d686d2960b044c5828b249783150459c4b2582262c92349c6930c952ed625c85ee972713145c98535176a124c6d14b939dde124c6cf479d8f3a19e23dfc6630f7d2dc6070808086470dd45f0426184c20c8a3dec45d0f792a163128a8496cf00fc6434b6584da302241ac3ed1069202e2e8880a875f14741d747b980ca1ee25acc45718151fee0c387fa96af061c5e04b158ba22e4a50ac0fb17fd1e660c68a148bc3033c2f0400380061e6238bc0890cca199c0468b6720ee2d940458b590e2e2d5c58a8c6516e133ce333866902be00b433290d7018e48bc0c280068f3b02fc033806d132a199c061879d0a66270a504c2731411332e1bf84ae9957144c313906e990702240458aba98ff11d413b80ca98cb161c4654c558cda1b640b3423984721e42627c593037a17545af4c4d84da07820fdc593037a17540fd8b5f0ef61b8a623c02b002e0732542c30f062a0c64542447783c209ec23b4c45834a077a621c62705b530de6278ce8986b313c6504c1987ce2b123dbcc190f6d1e6e60c8d190f36347260ccc4d183130c624285128243061c0904c2181a611740764c0b86ea109a5b9c349068e0c5c8374a73835a29ca450ccf303d6320a44cc0e11815223602383f10aba0e5a3fdc46d0a1e14ba3f3c551086e17223e5c21504991f2602a80a28e830fbc020845906e6134c5f587370e62137c1ca46dda0da) (q (ReplayFast.packedGroup 6 0x353a1a8c38d06fe2e621a6c4dd064f044c185c5f91605066636c872906320c4c186814d063e059c1a8809704fe093a0c1c38d0aa9047e08985f91af903b624681570a2502ae0df8a3a8153025c12940218e061c143ad866d0bfe1262004c419009e107a000c3190002008418586eb03321114220824f04a209fc0db81c501560c7c00480c70f221f0c0c4922f005a0e3408f90850b1e16942d382e513ea2424054834d030626fa004c0010632008418586eb03321104222824f04a2071405581c3050e0a3c31680230cd2025421183270012065421785eb006216942d3856d054a27d41898a01163603ec3148347058e03b20c1c9b1181d02ae211830d0622189414e82a51ae22c6c842815b0b4a169c0c182e509e227d4055419983321baa004c09508de09f400446eb8002008418583190dd611141278251050e311c3e787d1018e061491790811ac51f460ad8ac68f9f0c3418882a31ad207323e1c17b02fe0c423d1ca23143e28823c8c29d067a0c32375c6eb063200043c881850f451e4618c879106191bae18c80010dd61e8e83787918c262bb2375c66906322a8c00080210616108c0a68d6902b635c458d82a5061a0c7c3c886eb0cbe287453787c30ba2286a3c8c00100561e8c3e887cf04fe073412880970f211f460e68251012e28a42e88b048f23059c3c883508f9f311c126430b863219a4146824d049e353c2228ac1245e184c0168313061a06140ad40218a3a00840ccc62d15d9011e39f830b03860932010c00106321474655815502ae05342188435008e066418c8a6d0cbe1f3c0108887012e174462a47cf8632025439f80090616093412781a9036e025c186831f04fa17c42c7876514320d3c3cec1670f231b4439041998002147418c8cab008e1e440098b1b03310086009802117e906660cc8b770f391e4604a80010862147418c8cab02aa055c21a873f061609340d4832706191d9632f87398a82174483285628b830a5c3ec43278e7e1d94004430b8e7e00c4050824e808f147421883190cd20254836828d05161844309824d049e144c18680a102aa0ccc60980ca807b197c2a085d11139002639f8b6d01950006004800100790026004851d0cce011c00084230c5a0c2c044808703fe352446585d90a8a17043c886d90e26320c37a884286170224043889110a61bd4052cad919050026023842303fe23545f088c0800300043e78d6916361f44184830b0012108c6ab8d71064e110405280c708de056c2f785eb01f608f42d285a70af201f45e9861705be0b94076c4f101572474054c4f115dd029619384410f9e0024917838d0af208f45da4009815200063e79077008e0c9c0528009000202ac0448087088a11046a68d511a960f6c23c874f0e660e5408d81131a4502a63e78d691636355c6b8830b008e07fc21183270ce61104054802d020248bc23785ef0bd609fc2c787390cd2108c2d590910c5219345778a3317c22222054c327088a355c3e78d711ad20c241858023042219a402380a901120254112815b0062031c54e823d1ad60e341c58441088a41dc21180ec953b031c10883191aca094a193c7cf064e48bc1bf8bff08a51f460598d6e8f9f0c64334851d17b635140ab851d086210d41088319008e07fc04a84230f9e00c460480a115391f3e3e78be10fa135f64dc86489aef147c3178aed8cd22bb2665c0950062045c665491589ce13ac48a4d75818e0d1a6b9c24308a535c60bd81951adf056c05b802d245d2f4653c8bd1150535a600b801b02b6031c9174d6780360dfc6884d5f86362a8a688c4af190f03d408b4c658a3e0e9c5c980f5095d30de1908c64985f199c603c51f0c5e2bb243dc0a710f521e605388789727147c1d38117095d2e060ab82110a3e3024018809f0766114a5bac14f15752cce0c28344965b041415546df852e0ab2011c0230dbd2c8e13f83528d6b1ad432446db8ba21b6a56bc2ed17512976016801b02391b7e061922e82a70e34917404782a6011c01e442d8cbe151431987a114b900f60ff8423007a1b7c5f08a65007a1b7c21181ff17c22a0c21181ff17c210b450346df94da2a2c0ff8423141a10b60a786cb213a2aea11fc46f04ee2c8a01ec03d01922b5a01ecb2d0b4e18b41399077044a088c00c802b005e06cc0d3811f245e15e405b80c708de1104221807d0bde08fc1468679068a20844cd89d322721b7c09c86e9085a00f46104b2d965a088c064922f071a0dfc8424b3184d62e02596c1b3034e15d2591c223005e48ba587c18301f6056a581c64915e71eac37e875716652a86303849694d7287c84d8b5a94bb1eac3234a558ef21e4c3d59093185e191a523c653194128ee84982ae913f1bec15447b78256427a3d3c4df15e5011e0a9907703fe108c6ab8047016e031c2378327088217bc2f5819504fe08f42c787b70e7215e42d3862509e21e9c44f8a6f14be2f4452d489f95ee227c18f8c0102b603d459847a78f4e2c3a39cca3b17262f845328be1152e137439c835294771bb453649b998361eaa416c72906a51bb654d8a8b09ba192c23f86ec8f6f08f406380b7032a41dc21185ab0b4a20b40ff8be114962a0c53c8a910a461eda416ca6d09e628ec778882d07262a52416ca47037e3ab23dbc3c11df50c9e237842f018e02dc06185ef0cd20c645518d5703fe) (ReplayFast.packedGroup 6 0x19e418082fd15da108c314853d030606c42de80190bb234441c887bb0bde163c13f87f5110a2a444c489d5037607e23ddc7cf0bd50d0e28d848501372b9c68840478a3612142d283b10af60d0c688403d8002011c04d8d770f4a108c01e85d90f76121c91780c9016e0a4c2f747bb884600f42ec85d10cbe1e4c3be87bb07222b823ddc51f095e114c3c785ee813700046bb80010f4a026c023865f08462b1c54089870ba61eec84c8a1f14ed21ee03a814a8137000404d87a58c5e147c40c47a38c6a29d23b4c6330c6a29ea04dc09b008e197c2e887a50ed2108c3d18423007a17642e8865f0cda1ca4519409b808e0004317851f15da026a2cac6250619026e2118ac717a1011e000862f0a36206400084850a36144c57c8431086a165404d80ed012a257c43d804692bf146c1d88485095e0414289814d0cbe059436c866d0ba626422cac09b0002165432f87a50dae0ec4242851b095e0414289814d12bd011e0aa83191702011a3a2c7450f2617ec5ca495f82d2025c22945958002121428d851315f2026c1d884af020a12a4262814d0b2a174c4b6898b02ca2c9485f409b8002257c211851b090a144c0a682ef0ba2197c3c987a5007a2f843be86d704c6059c0b28105022212ac25784c507222e0c58a80d303822dbc8e7809a92bf2a5c2ca8001090a146c2898af91606257c509896315de166c50b4a138cbe284c3c987ad09ce42fc512495f8ba2257a581c4850a36144c0a6865f08462c043c987a521261eb436b8b03160a13145a3810502c92c16812864b0382166c4b64b03890a146c289814d160a041425584c516052c1632f87a50dae0592581c65f0ef21c843d286d70e8a26242fb8167165608a41a94b018ba2174c4c44af9874e3194573c4af00a2114a50dc29d06760c322cacc2f00010d0e28d8485015b016c02b84ae80030d0c53680ad0b2a00045738a1a94d718ac334829d0c7e18a2513c5d30ef11bb62e886ec8d1b1a3432345958686286c537865f068602b483b800112ea174c3bc87ab14d218cc51386470752165451c4a1b868602b45358a1a953b0a7418a4a6b94be108c2e8865f0f4a1da450f8a5a944f1e4c3d687450c8e1314273858f083228e250dc34314c924762ea87789017043c24b47658e0a408a376c54114351b7e02d83b8868702b41a180010dbe0d44917846f110e17ac2c786ec8dbf0d0c056800102261b7a38fc91d144d1b7e5458a95131e19840e085d5111111fe2d5865a8687044c056800110160d341a18351245e11bc2f588870b4e197c546899114a611fc2e984db15f10d0e089865f08460d0c2e987bb0e3e1b7c2ec803d0b7a151454846df8cbe174c3c990930bd6163c3b28a97153a06ec36f89d48687108c1a18988901700040568ac7069a000408980ad14d6108c1a1c03d0bb20d0c3b2c65f0ba21e4c3be8765101607044b690ad13212bbe0e0876494d7108c5418a6b14f1257e2e9895e95cf0d442d28ad9a45e11bc2f547d182b61f42563c351071a48ba3e8c7d106212b062c78b5e9543038c5b24a9d853a20cc198863f05c229cc16b487783762242408c8771b3508ee157822b8e061d6c5ad4227852e18ec34240ad8456147411d862d1032025400080ed015a089c50e881114da197c54e4811812a10d42d288110b7e06dc2f9827f06a61c8437e889112c2253a54ec5d30b4a2a72113c51d047618b440c822b143a147411d822b012a000407680ad0846089a54ec5f304fe20b433645bf8af615d41da8b0085f30c7c85b422794da25d45378a390cbe174c273866d0f3e1e4c17c87290e0a1e343d685f706a616fc11390249477163c2f94a33964617ba50dc1bf0ac508ee115851d0002108c11d46db8db60d4a50ccbf1055d08ee536897514ca197c2e881c10f3e1dfc11d498595ce17ca3e7d1eb0be502b628e8669015908ae000851d045618b440c81130f9e26124d8ccf516b5261651689630cbe174c3d2875b12f72d6c51047cf8cd2000428e834d012a03b411580ad130a1e9c08987cf15361694089897b14f91f3e32f85d30cda1e9436c875b02ca1f3c24b4985932225fc2d2811312f72d6c3ae85f30e522c8a4b0c5a50c7e1f662798654815b0ea42d38453210a44f43128bb100da18b41d485a708a642142bd86230c2e014c05646f181ca411c14945c18b8240a211dc5410ba22c542b183910b1e114c2f585f3012e176413f85bd0de208ea115c00104560d34089851d12f626c44c28669131a1f644b049b18cd22a4c3ec8a2692f7044c48e897b130b07042ea81c9055e1c14336811b161525ee08981bf055e1c0c3ad8b5b12f524764c281bb23822d8c157484395420ab23e1cbe9010908ae32f800102260d3411588430ba21e4c84987c302262fb44aa48438456197c08989890ba61e4c8498bed13a908ae115865f0ba21e4c84981130deb06fc157422b8cbe044c28e822b1086174c3c9909303760aba115c29d0846262432f85d30cda1b643c9909302260abc1558605165607fc11582270dea40ec0a6831f06292426315881891830a242f7489d8bb217ba448c29705512226645866c910f16942f548438cd2257c4c387d9862e2a8a3e7c47b029a144a3e1c1c1055d0d46017801b06a10e3606480b707191bae30886788db709fc2f945ff862e0a74198830e847308e436d438d8526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x374614c82f69b9b13ac5d34dc389a231a43d986c50f561d5c04288950a36051c08283a7095d049e2628709024d370614d82bc992323640028b1199222c42628c19118a12c4645b860b0c3214745884db9814e21fa588cb110a2536ce036806b097a12d446481d71f0136c61d68b40962302fc00f8b109b4b198c14c86849b4732f42c38ce29b3f0a6c19082bc9b3b0a342f94acb86322b2a625cc4b0af12d9e56882150b2909860b88260961b147c586423f8b8a08fa3e5c3190f9503460688b66969b146c5a646f980c21be2664c1e71991366e1f9803b00ed0b3e02690ae846b0b3c119c66b046608d41a142cf8ef21e4c3909093059e0d4a518c085053228c26ccc1132359365e85e909523592b8e571864697f30a645d3c10b17f109c61388ba6850b3784674813f1c85088e1298251050a088a228c08f012a11426c8c091012a145a6c4c9fd0891361e1638628936b186430d8102874b15341d29084818302ec06044db936a136a6c2c69b05a936062a781c30ae935f605a9046985f05ec8644a2f985e28ba6b8cf6503ce337a6b7c25104a60a1c111495f82fe257a0e8c90103a21ba26b5c3c114fd35a61d884529acf198c32f8a0c9acb19843318a029aaf0e9424384ae9aa30244049906e88973e4c2258f1e9a9b3e647d182291ad9334604a8cd09a9706341874d4985da3faa6a2c5310a2928960648a2484d709ac13885ca8feb00ac3fa4d11809e01fa5e1c54b0aea2f0c67ac05b2109335606290f4944b02dc14941d183a2446c11488fa835318940d48a248b7300ac2dc4cd186fe00c2573cae71b41332e2ef87970e3932ae075812e99170a341294c65827e32a213ac27504453156918800682670b6c09982d6936b139c4da46ff8dfe0aa261fc2790d3530be507832113b9304e06f8be8978f152c58f85cf034e2f1a607c4350891302661f8ca0936b26bc26e89b496db165c5274b0183762c02591cb6d16452ffe0dd91a081fb0b6c07e862897eb02d4059834497d3259c2f74bd187ca0ffc6714bc78b9e179410d4bc38a96173c8638574972b0a7c5e14967816a460a264c967099125fe4c0852312fd2db65ca8b6c97870a840184b9989ba13ac4884b9583e2079465e48b7916e148c4544b85912a131c4544b8399da3e940f58f72970346844f944db89b626fa4dcc321120d1e9e3d389b896ef24e45b7c52312612db67ae8c1f19a92d9602c811c81ef03dc07c862896c70a8416b4b4f82fe0d12592cb251eba07bc66a4b2d8c8218a2595c3c11fad1fd617687f48ed31da43234b2583da07dc65e433586660cd2264cb2509be1322276c4e109da246a4b3cb2b09c2132c4b34b2b92de13544b24b2594b2249426b8a368993245c264892e8013107c004904a964732bc78a81eb1e4909be137834696370b8c32b4b1589a213ac494403d807a158a586c3a708912c161d084ae960717545814af795ee158a581c1c10f26159e3be9093055e0aa408286050ace12ba580c075195d1bde26886f6931b17542e8898c95f3036423c4af78efe2f0a577c25717092b9e654813f1c292b862778654958f134c5e38a1e952b04fc71e45678722159a422c1bf11222fc442241fb83ae07ea540c6fd0d8129de0eb858a946717cc159841c9463043c5f44a2d80a20472512d08500b6071a4dcc9b91462134c48846f78c6a1bda509c0fd23cd26e626784e91235263e279865a93170e7c842496385860c323e9c7d30a2d257e8378b4f061d1f0e08787c2928f02dc298493d8cbe2a6a397c1a70dc519ee33d872f072d0dee32f837a922718dc31989ba91ab13ac49344db89b626d2468c2970c6e0af245fc71f0619221657b8745124a134c52c48798c6e18cc4eb47f5826e0b523e9c46d0a611f3e187831101261c7a3c6c09101260c423a2c4eb09a2139c489471f85460a9401846e384d60872357c061224d16f626284b0877f11ec30383be8a87186424e865489070cc414e8884877f2cb4257438da0c2071a1bdc66115150d0e3908352820f041c0b54301a27a107217ec10b055d0b3e11782ae836b18dc4ed41118e8a17d43008bf881570b3c18a409ba05e1eac30287d2807b17ec66840239372192a000c001007a008a023c10b1af900f604d80010a361214289803d008e1e9428d84850a2618bc576814d022206d42ea80ab0216239a055c16501561b4a0dac71f021624f2088c98f152a07040da811102c906d6085894682231b4c36c90930cda180415641078da61b64849866d0c020aaa076c5ad0be5026e01e80010f4a121428d851315f221e421a80ed012a06d404d83b30062066c1c8851b090a144c0a68423145a2a6c54a88d511a229442cd84e70c961eac3d887b30f6a1b443bb872902ca059c29b853b069e0d4c083811101a605e422d825b161a19fc53e854309060efc1bd41f9837e22420dac4850a360ec425786af08a500f6000803d0045060e24085048047008c317851f030648bc017802d00360e2c665418390322bb41c6403d8002146c01e84850a2618bc57680471602060a0d8c1931df5026e00084850a36026c2894183800200f428d865f0f3e1e343c9877d0ef21b8c2428513008e10c40aa80ed0306185c31f81b10a820d0c1c885610b1e1eea0d8c62f0cd219e4181830115da359c04a88bf01360ecc01881c908ee06d20c1c62f0cd2) (ReplayFast.packedGroup 6 0x1faa299c10b1b190d660fa81f7017202bc012801506aa209c3ef8117031e042c6c982451b190d5605d80270d3604ba0e5c0bd01722094295401d803a003c171412f817602bc00a802705260d5200ec01d017202f405780bb025e025401280910b1e195c0e5872d027a14cc2f381ef1ee238ac7b58e711ed23dd42be87b8801f163c60e800f003a02e405e80af0176163c60e812f002a024c01380911a1a2dcc30d865706b223141aac1c703de07dc0fa8f1283ab075451d42bd853a35420eac2bd0172009400a858f06aa307446183c3022e07543fe810b18b5075600a8025022e009c05d869b03a920de428859917622102413c09301220a74189435590be02ec463859910fa009c34d835517610756047809103aa30e44084355815e023c00a8091209a1ae440885811566363c16ec1631aa90af651d885f0b1e0af405d80af002a024c0138091052637b4007835520de071c3128574857b28ec46180930122163c15e800f1bd60c4c1ac88370c36195c46342bd90be230c6d980bd01760af416e88270bce20dc66742dd8b1e2c6a15ec08f012620ec46382e50c76075c42c82971bd60c6418f8251057a06dc16e4859817602e419f802703c620ec4368859118e0c8443f48c5811e024c46248378176217c6d980bd0bce009c0f18d030b0220da462c319049d1576693855d1a65230e05780152095217e4668593118520de05d802703c602f405c8093012232ec64688370bce216c3128b73197e0c54179885e906f02ec01381e3012a330c0498837199a15f42e688c4904f185c30d80bb0172024c0488b73104e235c42dc0950126173a413cbdf0176009c0f180bd012616bc2f38827106e16044664837997616ec66648278176009c0f1809519e23204661885b056e20da3dcc37708be140441387b89bdb003c686c093012234326f5c09301220c641884d0d862e0c42681cd0d0afe3302667cdb30126333c04a8d031a1a16ec4624b5389de2d4a6f4d1c70be5379e4fe844e854f00bc01682a69ba713e45a64c4b8a3e0ec462548458ba221123f1c4bf0fc61442588c59d1621370e262886f074e1d126e0c3190f9e084445f47cf8062055c3e74db38126025439a4bc1876e2f026cfc54f03862cda6cdc62f1b07044c4774c3387ce30ca6adc50f20a104c607581309a97116423c4a63837e298a65ac63721722242302c605055100f62ea803c995708544194c29821630a264ac1751955324606b8d9a95c718dc5714c51838224fa618c2710bd530a63178b858226246a142c51f050929de31d8a768a1b05ec215438b87161434917418985ae0b6c0c480fd026d048625f81210a2100f60e0803c96af32d41f58f44962306fc01e4afd894613ca4a8c0e10321236628f83b1095109c623a82709193061c6a548b783ae3702454c62f0cce146c33c48a58cee093a44acc5506fe001a07fc21506220c3431280ff16ae173a41ec83d1ab5220e07a80f90a2521fe7dd85811ec921d631d81d71b3d21be28f84b090b7216c7be857d1f19216e2c0857f201120f60b18e62905306fc0dd8950871b01341c6412f9052032a078c0f1025d03de07b8116900f13f40ad480386aa19e2292ccf30a491fb601a807685ef0a6c17b47e3830e05623aac18b22c51a3e025811c870b005c03e435788d60e141eb401185820d5c03080108d1710e425f409b84f6078201ec09b0bee00f204dc09b0c8d18c629185368b071a3c634448388ae11e216ec2dd11210d5e15e82c102ea04ba142c665154508ae28f8452843f0c6c900421b80b63342034c0690f9e03ec01841b38b0e15fc7ec4179835e077a093c45f06ee0f1a061c21f043606cc2e440bf86ae19e2058c54b0b95029e648872080e3146c618406d8dfa2fba035c22b23590176290853680271a2c634400580ba001400988a900da18d432180bf00d6007c17682e90906201c42d82991b9901b60538643018602fc298806900da21fc27a88070256391445b84851b8501b631a806b00d220f416d82951b9a201a009c00500da22940388db9003e004c277811c80e301b43f6806d114a0014038810f024e220a038c06d114a00140358071016232546de40b180da00144528653017e02c40c88c2880e302fc05888750ca60b840cb8c2880db1f8c403800500da01ac03480710c7a0a5c09580a711b221fc277889508fa043c0428afd1b0635ec3aa86850b062322038c7e3100e001446c80bf016220f40bc819700e2194c053887f185213bc087889482f302fc05882e118a1049e2778db8800b017403480670fc600140938179100e134c14241798cb22292093c06900ce049c3f684eb0509049e034806709a20a1440340058fc622a405f80b100d2019c40384d315ce065c00288d918d21eac3d987570eee021444a8b47116e14da002c8a9000a0b84318883c80bb049c00288b700ba13143f18b471709049e02e812700ba2294269880280bb22a40bc805d11b105e658881788c63232403580691b66430a0bcc63f107a02fc0588069032e201c0958e0f0ca2385202ecb1110de374c31886490f6a1ca41a987b30eee14ec06c805d069e096c0bc845b0f561b4438a80a70cf9377606c83529ba30e9c27c4c918e1e3742588cc91024e2c446e94dd7829e141a6e9c6310d161922093c4d1024d21c60898bec824f029c4388619024d)) (q (ReplayFast.packedGroup 6 0x35c69c426182fe34c413481811a7a11a40bd8d23011205b40628425224607845e982b104c234aa165c1e30056479a0f9c0e50d5107a622b8375085106760f48d35033a34fc0a88d270aba34e20f4c1d9033a34fc0708d2f02a20204693840d03e634b455083650596425c17641d99a52067469f83c70fbe34b20cec40f1a6a0764694819d03d23502207c40f16e107a63c581e503d21b863708d2c8f170544693473d8fd634a2373c45708b234dc1ab8d348dc317a469f457d83ce34bc1648d2888cf17a46a043c782a2079469341d9833a350413d869b003241320cec5d9078e34840ce878b1a59067609d8d3308ce15f444c8d3b17d61cf437080e10566412c693801915aa34a41338587033a076469782b706ca1b9c698478b81c204b4699857d08ce22640408d3b07b22fac3f28d38878f34e40be83c71a5a0f0c2d1c3651a5d0f1e6a084670afa03840968d3306e61fec3f283c68afb15f48278d208afb038425e852d1a7901ee00b807a8abb07d40f98c531a5a34bc3fe8d3b13ce34cc1598d270aba019c00782711a7a0dcc3fd845906ca0f0c0be8d21097a0f1c39b8731111915763fe8d3b13ce34cc1b987fb1a821fc42be8b6b1a5a1cf4159878b0aba168c3218b071a5d1ff62c780e1077613143fe841901011ff6027904c8ff70f9c1f183db18a634ec4f38d32871711b41c544098812020a3f5c1e51a4e07ac3f58c528ff3117469c47f183ee07cc6298d270fd7054469247e5a2761d3c57c47df83d20acc693474d8e9a33f41f38ffe8e9b0f6c1f08d148d93139c5cc46a7907a3652347ca2b14160c844eb45bb91f226e4487459b9dc232840a18e0e8ab7050c0a28d7888f30c642ad44558226249a01cc10b0226238200fc01f00720a3423c859a803f007c14684550c5e1a3c2dd465788e6077401783d68b7718ac17682b30d92304432b8ba888f319cc102841308a5115601c828d0b350dfe1338c20807318ac14682ed0071040e6198c408073040c01c801f0c5e0a3451686c90cae3044315862f09e9040e315862f051e0a34176810302361b22081cae902c62df456d8b5c807316ec081837f0b760a343a687df0b76040c3168bd90072007c339828f050e0a34112845301ae18ac3178ae50bc21a9c1768b650d921d4c09f8479167e115435447df851a18ac1768c0c8e9b18ac1768ae88e5b11e43a68af108510dfe1ec867306fe114a01cc62b051a00e2081c28d020516ee1468247020718ac56b403985da2df200fc01f004b18bc08d401f803e0094015860b0c2618ac308828f050e0a3417686c90fbe1f940818b3f0072032c0c282d91806078c6cd82b7179100e63ef85bb051a18ac176862d188e2ea460680d700721cb40fa8c168fcb18ac14682ed16fa05f4146828f031d1f7e2dd828d0c560bb4364828f027e2cfc82a8b7c8e5b18b431585ac807316ec01c845507b216de2db80768d9318ac1768b168caf195c61445bb802e0a3c14685ba8caf18b4315862f098e134453145d788e60f5a2ddd04b0b3516d68eb84788b3718ac1768ab886ff19cc316862f00b6113c1bf83b8801b00341e345918b223cf47b981e719d916462c881ef03d232ba2c8cf1503ea32f22adc313030a0c32299cb25170514be0d481c889cb139474d81ef193513960fa81e9193904be612812f18e607ac6e5412f825e07b462f435593f627241908a20845b09ac2f285ec802b17ac2f180150caa18642948531030e1a2a014c66313d5005600a90890a5100562f585e3130a17cc6dc8015045a061c06580df0ff600a2116c52915fa08b20c6c18d0a61072e1f383db1a0100a6652852e802b00540148db303960ee2188c2930be50c2e07180828527038c040422d8872145c2a184f28223006401783b8817b11f42658496815f0254049809106220c5433b86270a2d003e0078095017a02bc15e8b0d0ff2166c3f240af8216003c05e8015004a045c149830b103e02bc04783550222349411684e50bae1a9c2f0904b18b5139600a80270aae156c0e68d8c86ab042c2da800e8617370c00740bd817a003c18583550b221ff4272888e86170a4c00a8025023a211c6d0800f0c8613d205ec30b001e0a4c00a8025023a36cc42380bd1126139440040bd8a66207c6d980bd017616ec2f38da68617003c14988471b66195c18588928caf0054012811d108e16d6299881f0b6a0442299c095011e02443648d8a86b3042c08843558ff2139444542bd8a3e0ec42284293817202bc0c8400f801e02f401483d6848b025404783a90899075605e80b9012a02446a2412f83de07dc6dd406f862e354200ec58f07da2b12007c1d50172009400a88dd001e07bc097824517e60f0c08b8293003a211c6c7401d83de007431f858f001e04bc1228bf301720f0c00a8025022e19540138093011e09440e6829315660af40378837012220942778811029e0fb443942938176009c34d4245801e0d52097c1f503ee007431f800f017602bc00a8093004e02442c7865706b2091414981c7025e39ac78e82c305e63c9a122c63f017202bc0c78533048a07d40fb91a10e061d6c00a8025022e163c32a808f012220441f6872d0216364a299c0b9015e063c29947b99aa639740b18d8c8a6707d48d087030eb6005401281170b1e1954047809110220fb4299872d8fca13bc3f8884716b6) (ReplayFast.packedGroup 6 0x42242be83b504320bfc5ec45a3800a1a2c0ab85a2947b146c59e40e9800a03a248bc9171479308628e8439163a1454246815898330a442f74c178cc240da516c005011e28b4018902718230e844364c0f8612435a104c4bd041130361b98394823b124408e46f98c6e1be2601cf551a36079c7c84bf38216319a5f5cdbb18c2079c6d542bf88fa0afa5a2c51b16892a5654a8dd497cf31e40f28c76964b079c71447c3852e1f0a547c2971649160e2658583151d2f7e2538b648b0f3ccc2c38f3e951f132c8414a4d83e2331a524ca49151e167c5264a498b32164c52441cb83963464611900e839730640e58d0a96270ec428f8c6c95c316a457045778b52195430b8576916f185c5894691864222dc3488b04971b02445c641a5834a20f224dc49b02262b72357c0890d5d1fee18c830c8fe3409c25746b38ff61fc20d2c6b3034a2b52359c5a70d652f663338629176f1234245803095ab2b540ee85f08d670134359448f8942123a568c69908de2b425d6c05303992e9e26c86889747198c50742138aa6084c2e54b998632085412742098572082403c4b8f812631fa2b2c53f037e15925c1c523147d2df63178ab096f30c5c186498b972a361a1cdc39b1571245e3a284d3122d0e7e2d3898b1b020e7a5b9c215016128f63a2892f09d228f2549c44f0f9211224c6c98d130e174c5494b6b8912045a2b2c5930ac92d7e46c8623166d2d760858d9696a72f9c3ed4b3f830e435a43dc4e910f52c9631b8c668d6b0d4c35a87210bf630ea583c0e10d052c1631985970c8d2bf679c8fa303ca3dba053c0a7069d2be61768ee09317262c842445582161152575c8fd055d262e57a81c50af51d366c0898a84f31fac13c874c8ebf1d7c3ed49258216044c49242f786420bda491c625118d247e48f85d112452ba64518d1108a5269e19389a691fb044c08588fc8abf157c0114ae585da231a56ecbe705592b6e1a68a6483970f940e540ff863203fa56bc45d15f12b1e0f58bb69047117c411485f8c1e217a562c6651abd0ae622c82b88fdb147c58241d1a2060742167c51f16a5033e06787ec85430a34377406780ce0b3a07ec2a101f9088e18d8222957b05046324ab98a3a303a559c31b1915295e04e8a56914b07240e681a711492a8602b90ae81e305bc0784a818a1e416a3efc2770b8a1e523a6c61918850f763ef874d07d60f8c1ee8cfa8fbf1f7c54083f707de3412540cff507fa33da3efc7df1fed0f2e1e58fd290bf185c312861d10bd29de13c81e08fef13ac3fb4a63a2ea094a530c8130c322ada52ec5a5183928ee34d8add0a9e15d250cc40b1775272614691751915107e2108abd083d16ce0c085b2937314fc53b498580aa22ca3efc7df20151f9618d87e4899b1d5c266449b8226126a00ac0150f7524860898a1c89db0ea45a044d589aa13b2487cc310be521b628f84a880b3129c02c4221854e0882095c12b10d9237650c8b5e91af117453048cd894e046a252c4a50235231e16c82db04f21572462c1931869230e0a782f68f3f18dc469429b8cc60a6c3d045638f3e19b43bf87050ac522be2ea81c10ef61bf42b1c6050ac522b62be86230d1522662688c68912703a42e7488f8c4a0a8414f898a8aab20442aa90911159182629f86390c1104862428439024212ba1dcc3a90af5016602c8a5d0771223611083ce9117044c08589208bfb0c8450b45618f2617f42b0487d897248dc1864873863622a2436c10b028e2a045f6485f84420f4a42cc1931dc11dc629b87710a0921462e7844304a120960df8825055d211e2a9857c908321044238c9f03ce3ad2423c1f103ca3272420ce9f193607ac74d483d809a01fa41dc2150632094241bc51f15451ab62d28b4900b62bfa272c4e51d6232b40f38ec28bcb1794356482597e2159240fc07519d92046016801b022d1fee27587fa900302542368ba28ffb148c56347fb89a6137c52c47f982f625423f8c7f1124a131c49747f189ba2baa3f5c6190c4e0b623f2c28d06cd1f7e3a683f31a0d1e2e18b81588e7b18fc50a82d88df30a5c5d346e782261d7c24d46e1874e21ba34cc2150b9d168e0188553043215f621c85ce878f189430b82d6856f09f45d64265823630d2131c04b0d31067622690770a3a114a0b6c2651a5205b405a819d18a60adc1318d2c856f0adc0b6426582da06746298d2501ca09920b6c16d0e7a05b41e3827b22fd0f1e0b6819d18a6098e5df81f11a4d05b669683c702da098a2aec1af0d35119e027904a881f152c2bc43c78b463492165c46d1ab50ade0728d2484cb07ac6964263832e3492130c1730a0222ba0edc02b0d3507666008a73062906760ce8d2482db34e40b6845b1a7a0604692416d9a4a34e413181db1a5205b40ec817d02f605fc6298d211a462de4698808904ca0adc37c81eb03de098469684671a7d098e06b826285730f6c55f42639a4a067462941db818a076c629826304c235045df82b883b702cc06281db0d35098e0b680c518a62efc5e981e11a4e0ae469582b10afa350404582631a4234e469286e701ae05ec5bc86f88573349c0fa81f10dc109861308b8f02fa3492130cd250ff20b2c69f817d02f606040bf8d211a4634f469882611a520f1c06382b9097a1aac69a42cb9a5e03140f78d2904c2348416482ca84c334940308261078f))) (q (q (ReplayFast.packedGroup 6 0x4600881b9058223dc26c89c4858306e4160801109a224b20dcc1b905d6004426888f085d713ac00842e7906a191a0dcc2c10c860b9c31b801116da064c32387ab0dfa06e436488710cbe2db4772879f0b4e247a0dcc51f03710b0631b8b6d052e2fca0dcc6370c8e1eac37e865f098a2fb408284b10e8a18d41d68b1480db070c2bc401196da004403688f7097626a2036c01116da18dc32287ab0dfa01b40dc887711cd06e6008806d121a2db431b86450f521c1c3d586fd0582240c19081b885830c645b686370c8a1eac37e864305d60044036890d112206dc3da872903263232036cb6d0c6e191403687aa844f0e8c55c401196da197c00882c1044e237c216c5d30d25089e5b680110582192c3d586fd044e23cc316832711de147c1d883bf11ea10b414c8aed11d90b065b684bb05810de60858379055d0b06160801116da252c08581bb00450b065b682c10977192c3da87290f661b141a9810b00460de60f8814a858300445b689a70216190c17581930d122dfc6038992844f15042e881bf15ed06e631b88910d1a079446840118dda2db400840efa0b60002008c6370c8a1ea438387b10f121eac37e865f052e22445f6804303723274445854503ae089c160858d01de0de425d8bef0021327e0ef801900fd327637e889114922fb2008c7ef002132361a9827f03ca09344f08eb6981f13e45af490b8b4e0ee2376c64305d62db437686370c8a1eac37e88910f6a1ca432181931dca3b841a984f9082e07c465046ed96da18dc32287ab0dfa1bb45f7890a8ddb2db431b86450f561dec3764a49836e0414625438787a60e1c254418b867a062a3b1c76314911a4631986909763169c646488f8942223a51dc185181d0c9618c8324916f16a445b448f8702123a46bc54d17611fb624387ec8e7b0b8439e47cf84ba235a3c6c26d1475048628e8120815f02bc3e740698f1a01a25f2c66317c92c766f58b1c917f1e3445f46358ba218d233dc13f1cb518d634988d30c6a18dc27588f08a93458c3e3817d06d1151e2a485470cf502f608980bc991b0eb42bd439d822e00c41ce800493a318dc31989d091ab137446a4c8b82aa322c28a86271191322e0aa851699031cfc11e847898ff000428a42dd9b1e0b7472f43018a3e0e9c586845306ae0c024ddc4dd13752db65b6858f0be61eec2f5855508de0ee41d491c7089931ce26e89c0972b0c5c5ca48358f561bf443b4247848e17c200ec01d106a33dc1f88d0497a32f4467383ed1fa531b62e089c090b30bb442c4c61876215ea2b7c62d0ade31825d8c3a321092cc604f844e95cb0ec4842488f81f22d92210c0c50f29106627a841e876f152c276438d966208720cecc690011003e5b685550c8613b430b861d0c46163c1d48aff001e223c316838d15ca0edc27a8421083208140ce43b78b1e0edc589438d89da185c30e862307522bfc1dc862d1b3a17ac3dd838d08e62ec2634c5d70bd531965d8805306ae1132630c49d0c510ede079811700ae003c2c7857b0aea0edc57a41a98c4a06a2629c83d1a2215ea5a8c3b116a223622dfc57b074616fa0d4c1a90ae9310e2c78d9c96db16845b64c41928e2a4a61dcbd3177e09322aac59d0aa924ee2cb893a98731fac2ae45558b2e2a4207bc55501ed1d8e2ce85a10ec5030e06185cc928f02cc4a349c986362722619c64309f1074600581d09863012c2574c2986760cf40654c258a62061c28b4bad849a2eb41274c23803e33525f8c4d109d624c25ecc42316192ede50a82de86730ce40654add88fa044c56e849696cf0c645b34b95866a22fa4bcc17f12f206424efc51f06362d0a4d2c61f16f917f60ff82a083b307644d281d90bfa277a0ecc9eb064226da0c5c29d0316061c0ec82de971f2c3c16f4b8d86362df2009c4d10025291618e86788ec7165c52245098ec61422095c4d3025516f61c881050b79223664d8ead0286382a153c2a711191fc65f88564800b00143f84b7b800a2e3a59ec00517192a860028aa0873f00141cf498b800a262a3a6c0050e99243e002890e91270014449488f800a223a400c0051001179600285e48437001410d42b7800a0ada58ec0051b811f3e00287ce95eb001457a48bf800a22fa460c005118109c60028270961700146684335800a0cd251ac00517291c7e002871e8b7f00142df4687800a1a1a44fc00516f51cfe002873e8d43001435047c5800a1f12144c0050511032e00280ca806300140184881800a409a32eca350109004e29180128b470d344f2457d837e14fc14b8227113d0e86382860885ff17545884029a00e3ff42808e8a8043198432e865f005222045218a51004203fe31680ff0c320bfa07fc0050872152c2e782190d1616548448303076a0e8c3e740218cbe29443308a43110200a4010848521120e841d985a280430014525865f14a219845218881005228e421c80ff0c22188c31385cf107e1a6410c896d176e00840aa857d0bc900863308a430cbe294428e8029163a00841c883af02260704028805316152c7617d8b4281ff197c5288661148628e4525888100522c7434581570b2a03fc84481c916ca06fc0898b0a8b2b00143458157163a10e418488930b9a1f142bec09d1949008601486010cd630040104325842a165434c4021822625b4010832485ff00146d9854b214e) (ReplayFast.packedGroup 6 0x123c20d45e78b8a179a3f5c07d025a30c23f3c4ef21610c365e98c3f0619153e6c08031038a16fa111c019038a0ed4050840f044501b62a7806c8fc7188c5e0888084f3199c28e8d5e83ab09e40ea47cb8236115470040678b4e18b41d4890b09da235c2dc86230c3a185c57a806718c91efe28e84390fc5198e492811b0cc515be51a856e8f43217c86a90848f3f42540b5473d8266206c5df82d9018a04da387c63f0c5630e416a46f783d636a2331c8951bfd17f614e83310e7a17fa2dec8110fd91676331865f12050626311862703110d1e28d83468ac3147c2244559963e179410b8a3d0b910d5652c8a98868f12143e942f79146114a14dcc47171107561a287ea82cf1c245b586e082bb18546ae40a78fce172c10c8030807b00bc6b140138b3a00f40ea801302ba0044317851f06322d0a009c15d02ce07540088d650ac20bdc0098637196a0a5c57186470ab20c843d587a114061c3c240829a8027273c4d18013029e0d5405342f7944626b44f1814f0dee0d543df41d582ba00f4008855703aa0c6410a8bf70aa221e432387b50e52272c5478cb5124206dc41d82f901421c7a0eac15d10f2191c3d5875711aa272c1a385f9186e27ca0b3c15d0022147421c88790c8e1eac36881d5090a1a2c0a6844f012e059a0eac15d002221e432387ab0eae1c3c01e81d500220d1c4e58a8f05ee23f21a3ca1d124225ea14dc355118627ea0dac215068d05762ce815d0ba22c420aec03d02ba16f43d289db036a28346b38647196a1eac3cf8559053629f44398481151516f60ae862f13be00f22b0c51f0b7a15845b08d6482bb17f40ae87aa8bfb192c4dd864682bb00f42fe86fd03f205720eac51d03aa0c922fec839051a1f2c18d8839133e272c31b85fc939731cc2fc89c08bfb191c3d586fd0bfa17e44388c728bfb1c3c37e8b8116ea06dc2fe499f8a3a10e462486110c1e144425f883f030e2cc42f247cb842a2e642a8828b01422e542f185ee807b32fc01e895482bb0c6c1a689bd0f4a21cc5be899f02ba272a2cac2e90fc90c9621c8699064a188c2ca4335842a2b2c568828b066916f634985610b7a295217ccacb05f21f2a2fbc10b174d0c7e18f8b668ac315842fb85f517b9136626c86f894ab29542fa860118cd1976087865c81ff36cc07f49b98b2626e24a5c3b1129526a63178ab88aa315444d44487890e304245bc8b715c128b60288a2c81ff199407f46af82de1aba65fc1bf196932ee4648530887710ec0004cb7862e0a2419a83668a2b024404a8514976f0a745db830e96ab0a045aa4c9d88fa36925bac9f316ea297a385c0c90e1532364508bf31961248e311861d12452d8e41985ff17a62c3c16a4af396c6479416a45f9822617e4579864498d73ce467481f11f45214618c821510a1317e1aa81d907821a3a4a6c87112992e3e20884f092c72e3c600457397a6258a041c13b17d2020a135c26b0ae531762c78acf16d931666b88f3098af0814159824e97e7228466081e519ad28f621980ca83ff07fc21187348c0728f43014a678b1e2bfc5b648ff8cc2198c47f4a599ad6294a054c27f015128de52c8a67078228da5e8c4fb110a2b9a0a9c45300a2028c22480b702a52c7e2f285ca90b72c7c42d4b8b806210f44494b7f882a12a22c5c53f0b152c7e3118d9085830b0422442f785ee2c7c81049bb8c6618dc4dd4b618722048258fc1ff029a22b2115c3a704550d1e1868347061a06148374aad93fa2ab42e44af78192078a55cc51f16852a565cd85ea949b135c7ea4a279942289c76c4a47819235d21c7c627071d289e1f08eda81870f3c5dd89fd0192030a4e2c523150526a621b85ce8fa71f4c289491f9512148c53d4895951a148c53f467b8cde2254229435b9c0219ec68e42dd85ba0d6a477c5011a25100648f88ef08020fd41fd8cfa934f27f45dd8b1e932731740f28c5e923f23bc48f83f707de346248fcd0107fa400a48bce5317163212477c8ef122e0fc41f98d1c922f34541fc901a8f73153c2bc42dd8f72079c16e47a98f52247a058c9e1013602c2486c90d19791d163a28916929721b415e88808f631bb41b647458e8a1ec247bc52911ed24b67b781431c551b2663586c8923f3f5462c8ce8921b3da41f38f6c91ef05b47f448f58b96173404a80e891df40147ff83ff19f923b64768cd9196e07ac79748ed9ec6293478d48e7996e3d441f38f4691a323440f58a9491a3371c09f8e3084cf3ccc1f38f3684bf097c1338cd2906b20d466283e3198120d61f583fd1efd1cbe6638f8107ce3e3a0e7c1cf03d63dec1f08f808ddb02d40628190841335347218fe91ada3f547f182091f95072e11e872e82db2e0c5214035806e00d40b6401d803a072a346c68d0dda0ffc1f88ce08ddb33b41f98fce87972f443764125879604945b08ce68f6313a4267892e8f531ea467383e319c51ea61f58c568ddb33b47f383e71fb10e3e312838e8d931b247e54125824a0f6c67045819fb63dd42c08fee8d9333a41f08fd48d8b30fc16d415d829e0572346cfe719ce0fe47e44635995a291c654460398960af41d8851f1aae114c02980051b3e028c05b922f211516365a38dd11689158632387ab0f5a1dec2b044998c0612622a0cc4b0762367c0e28004897721dc4ba42eb914604ec12942c186ae106a0dcc65f144d)) (q (ReplayFast.packedGroup 6 0x8941148f151eea3d640d387df04ee08747b585af03d101067ae8cbd0082021c75b913b158e07dc59181451b7a015c0b0811d1ed2478402f8e2b125a102c09487cf17363dd2094c129147d04766de811d181905866de805f005a03cc07a8e2b125a39c40b787cf1eea28647b4837308b20f2460682b9072e18e42c584cd0f0d051675b8145027e3dbc71581611ed2102c8f1802d07a505861b983970aae311c8f1404b9ac205840258dbd1d6e058c3fc8e7082971b040a5417188ba116c7ba82711ee1058601f904a827308146b0411982c639c206cc3571ed500fe01f8eb7016e1832031c4831ed500fe7b680b71ee214d475b8f6f01c2039465e8f5d007e3da43558ac6807f3dc40318f6b016602d405b8f6d1d6e1a846b080e1197a03947ae845b007e089411782291e2a3d643ef87951eea16bc12e87bd0ede1d4201fc0b3016a02dc7b68eb70d4235840708cbd08b600fc06685b50bc1018e7b68eb701ca3d7405980b5016e1a846b080e1197a116c01f837700c61784351869f22761cac0938523084d018e7b6803f019a02d4112822f04523c547ac87950b5e1cb201fcf6d016e0f6401f8f6f07de0f8c7b38aa91ed100fe03180b7007e0f447b3403f9eda0fcc01f8cbc80c7243401fc0e11d6d002e0db8c5c800f044c085891080071874605800311ae15d484283a91bd219c4003807d061602d42c4824e800f199c3328ad9000e07445fe8032800719bc08c80030ae235ca001c6690cca04641398cf30e2e19c4333861d044a15e41d483a305d61494426885500c6036412986e9001600fc11f80031336274c0b9837e81b319a4332827310aa018c0498443013e090400389991336240422b80d904b222744e98bbb0f8a265413089c282331874338813904a215e412684430276046209cc66f0ae2114c21f809f238e19bc2b884510c3a0894224850b02c213ec333866520ee44e4211852511f624044cd89ff222a21544e98459034611bc15b813905e605c4577416182c206944e9450ba38e227221fc61d087e13ee27688a283ff366437d909922b21b2c0ff8aba81531ca436c8353015205aa24cc2ed031111a624287be8877055c5c544338cce14745ed4419863626a2208c10b0f3e2fba1dec75b09310da64188013124909ee13d8bbe86532e6c1ee4289914223b2134c3d903a643541e9802d23ce245a10bc0190779071e41a872e830f13f4294406f8bfe20cc10b829d19560cc418b85fd0cca0d2c08f81870b8a0da419485ef05222cf4037800f16fa2a7c08d81c91d66071c22a8dae80df0da441985ff062e0cc40c385c50bde0a74037828902aa0ca4655811f039217f41a588d304d2071c44a8f5684d33cc41b28ea2838f0bbc2d782b104d2071a194c06f062e2324460426984d211a466588bc838f09a417786650b5e0ac45de86790a162c3c713817506521c743cb81c708ba3d4a1b4c433030d071e13485de830f0c5c4198219053a0c3419881870c2e15cc1e341878b920c5c4198219053a0c34655811f042e0cc42fe8187038e0814825804f0899071e19883170bc620cc10b85ff167a0dac2f483170bc6047c2fe866516fa1acc27a84190ec61f2a0c3c5e30cca02cc148836b0d4203842f9844d0b5a072420888ed16fa1aca08fc833042e086414e8cab0bfe0cc418b85fd0a96047c2e48bc3061a178c2f4836b02f62cf435080e1030e1d144c388ec830f071c02d844c823f20cc2e285ff18320a74037843b030e199418b8bdb19560d4441985c506d208644ef84410102103c4d385ef036e0c5c3328b7d023611042ff850b161e17f41b2888509f62f441ee8663023e244221dc54b0ab10da6332831717b6152c419821704320a740378cab0bfe0cc41018369052205ec2f28cb7172e200421d8b6291a706fc4694a9f837e1acc2fc8a64930f13e46d884f491a706ec4c346b1994a1ac2428ca9f21e2078a3b2c66d0eca234a405c54b10a2103a155c6fd0eae0aaa2b9c3170ae50596085816485570aac303880a8ae70a742b98bb68547169418c8d8105450cd62d285f28547169431f8ad5176d06ae18b8215051a0a845d681ab05460cd2473c8e716ae0ff41f18cb0951f03840964a87a34227aa3a2c7451b621aca52cc1c5038600c252ac2e30c7e0bb201ac03500ed0c5638f83148a5f0c74297831483db295452c8d0b03da330252cc1f703d63e0a52acfb319ae07bc7af40158b4a005251ec6530be5283620a8d1080ab016c02a8d6e93c733946758501191d277e27685a70a960e324e6ca8703ae27324e2c9c514f1272e634841c93772eec2f54699965e189434c47f18fe21f324d6c9fd21aa11222a8c3190a962dcc10a8c0b0aa222fc38f827d03690a9e15383ce933f23a4100890488cb0f6c6a5400da21a43ec25e8465001a0f12461d1e722c6005c059904a9143230c450899f03ca2fcc25b8c78933f32c425b8c76914322840f881eb1a85050e0a28cc9028635ea2adcae70ab6267c55e8c74933f156c62d48c3918612dc70f8b2518f51d067688d591d961d04766497b8cd20d0400384230272317c4ff435b825e0d6c4bd8141028a31ec0f68c7892f7234466381ed19b90d6e1ad8141028a32224afc95f180124861f18cda91872fcc794488187a63f52055c29d142a02aa42fc41716fd206e62888e8831318640c4448f893e) (q (ReplayFast.packedGroup 6 0x2a0430b818b182630a40658a8505762a7206ec09d0cce007c06e801f0a3a04e206ecbd30c5a0d440008a8107162a7419d8128815f06fc0dd8988813b1474057809d02c210d40008a8107161f4c28e80af013a058400084351502037440c8431003e031466a9202808b06fc02241618a3a007c057809d027105560f281f1155d05160f58b9c813b147421c885b115a211c2e785cd0876055431185e50a2202743584139889e304c54940dd8cea184c83740af81ba0c5c0578439003e10c409c8cd5176904e60578439000210c429840dd8cce147405784390cf200042188613197502be652851d003e2a4c057851d0cce19e418184bf091a007c89e848b0126037c06e809d006206b442040af994a184425f8157003e44f428e862b01262a4c06f80dd013a17cc0578219028a00c2057ca731081007e28e8667063204e40578c8b0cf2007c0b08253049a027c5bd85ee82c302bc28e83190cce19e45ed813902c2090c6524161803e184c18c8bf7049e1fec04f87c50bdd05161cd85ac82530b442ae40af82720c6428e86670a1e10c405786790632184c00f88c9180241bc44f809f025102be09c84350862143c04a83190056005c15280af119241bc44f873f013e094c28e866717b6311a09cc51d0a2a0c94000851d0cce0c64375851082631acc6f041298632093c12984530422086a093c317218904666ee853a81e3014464340eb83ae00da06cc5f305662d0451983891395034e6db8dc903ce31c2067ca2519aa1a1a03dcda319dd01e64f08c4d049901de30b8b1a80c70b8431f87d68093101c86a40458376238a01fca99145e00fa020c1b30b0100fe43f8fc0806f010401f8cbd00860f6401d8dbd006e3db406b80770d3a1d4c006806280873db40068f6b00863d9c01f8cbd00820fcc64886950d2e1cac03c8b5917063dc2021d0d5008500fe021816f007e3dbc7b68043001a3dac01d8dbd1ece01141f78493064613f406c403f808600fc06740439d6e010c0be803f0321010e7b48eb7007e38ac02184bd0a5a3dc2021c0d31c5600347b58f690252049c07886b715e2208c27e80431ee214047388eb702f60f6403d815a80873da40068f6b06ee117c7158129079a03c435b8af1085215142d7882309fa1af419680d31d6e00fc0c0804316f63d6409880651eca0124738815b167e005c0168317117d01261a585d91d6e00347b5803b1b7a2f2c2818aa502c618ec15a8d6106e2012462188b280cb11d491b40439ed200347b5837708be38ac09483cd01e21adc57884290a8a208c35e832d024e0f64069803b1b7a03ac032808d007e2f2c7ba85690bba16142d886831e2a010c33f81a10232176c73841319d6e060401f8194823301940068f6b011a00ec6de80eb06ee010c33f819b1d6e060422f8af1085216bc41184fd07b200fc08c8f6502ea06541a5832b05de0e146174119861209d2078c00d1ed63da47158129024e0f641bb845f01a600ec6de80eb00ca0234020803f02620f140788c9505623dc47388f650d063c54021811908521d1c340819f0d4a3d6208cc03f01221f140068118825300ec6de80eb001a3dac1bb845f008200fc39b873b15e2419c2148131078a03c464a82b11ee239c47b280910f8a0466352856881a732f4486803b1b7a00dc0068f6b1ed2117c0208f6d01ae16da03ccaf1030e2d62030cc250a51003675b8f6d001a0d5c7b4403589fa48ba006c041001a3d9c01a8cbd19221a743a980d7001a11947b34035827200ec6de8119028a058471582cb1ee205dc01d8dbd01d60184043800d1ece010401f8f6d01a600d422d8f6908d627f459e83d9081a102c12a910700f100d61ed8459078a12f435f91df157d00360a2803b1b7a01042218d6102523da47b680d302c63adc73889e7197a243401a869502c238ac006817082c303ec8f1414582c205147b8416182c235840b98445007e2f245e68eb703021b720b9c1611ac2110c7b3803f1eda028c01d8dbd1ede124c02283ef008201240298cbd1e2a324434b8731037e0e620b0c1611d6d05c61658f7082df00fc20441619ede00ec6de8f6d02c639c416585351ee105167b785351ed904a620289fc822f17cc4fa8574819f10340404079997a010406780791ac100ee08d81171ed205141be8f6d00763dbc094853508c63dc20a2cf6d00763dbc08b8f69169a036208bc03b1ede3db41f18129022e28fa094c03b074e2d347b78f6d025203647b44129874e00ec7b78f6d0776106c29a8eb71ee206044a8411d86ae2c3208bc4b3096e3dc48f78e2a81b314d475b907f1ee100ee7b68491007e129c7b3803b0d7232f201dc117008200ec64886970e6230341ca8f6906ea036208bc03f07b60fcc7b48263197903e644a8013138901060208f6c81a3046c08b80f90951010602082051d6e00fc0c8817d1c5605fc0c98041197a04fc6de87e5232501e629991c70b21010606880791c5601047b38cbd125a04fc4668dbc81a301047b3803f08cd01e675b91e11b7a358450a8118809703cc5ef4041807e01041ec83f3010232f2020cd610722012c02080d11d6e05c4069811d044a16d403c411d9d6e1bc41b18bc9197a2f34215850d02fa39c449681631b7a129433c40d1812a1132020c04b197a35847ae80d10e66012c65e8f5d1ac20104068c6a30e8e1d3c2f080d115ae) (ReplayFast.packedGroup 6 0x31c05183d718aa0c6c05d88610835099e13989e10499074e14681c881c324c40858a3f00ea00ec85880e103a6085c0ef84e910f632a436083650dfa2ce447641d380ea13a463740e1947e0a4c68888a30102205441e81d3016a03840f0826704e207942748db484e337146e383ef1b7d08266888815096105060a088ec828706fc0a142038f3643542004201840a2a9c12941aba096006c0ce419184a60134452413b841203aa093ca7703c231343d8403b824e196430c865b216216ac2d2813b0f4e12b42548b4d05721ebc40886770a520f4c104803b0f5205b209dc13b0cb616942d58127040206fc0c888f71bc23ce45a6829a8323378440a8b9e8277196c2d290b113aa196c2d58127056a196430c90b103ae080c01b87a7041219dc25441278cb6169409d85ab149643548588127056a09c418d87e509862fdc0bf8979032206ac4b38ac284e307241388929160225da138c1c9078229340228f3282770ad429f83910402196c2c78824824f04ec5478271025a049c1b642b985260ae215dc3d307aa00bc57b42b9895a12a48a68bd4856b196c2d28a91037e0ad415bca7b09a6250a15acf39188e08048e98de0807700ec13acf3b03ce33aa100c2750402222a13ac659020a09d2138c13b151e0dba100c659020a186438d811304e2196430d90b103ae00dc04d89e114ee31140ef8c4d04122de400c802b06da0c6c47e88b311ea25d4225820114d9082653b8c4d06cd080e32c86150cb642c40eb803713c229dc62281e103be313405a80c501920064015802f06da080c635812d0a620f5c09e8d5f11660822138c1050cb2186438d827084eb186438d4271a16209160858d82839f31141e9828d039e321468d84bd1a0d050e0dd897681b3169c06c4067848a019a0a0c273028609c40a08be684e72fac4c981f10ded09c60a18cb284cf1d0476942658cda2844382860484c7235c01e42618caa295432d425f801e191a005c63721261eb4448800b0c8d09762de83b101de1582068c0d1096109660df82af104a0ef438142558636000c5be42518c2e205a120c5a50473152c572423196420f2a117c5a518c22c4c6ce82298b72474a113cb5317d9086e30b821a82c716a40b14173857a05ca10ec41505d5086e3078922842308bc118810681530c6405441ffa05a28fa0f4ca5303a30d3451c41b58c8616b46ce41b3988e056a0d2c7fb034708f42f940918682291c18c887d1aa202420d0cdb30aa1067e2b884471565066e2d38d9c83170a34569416382c60ee20c0c319036905f61338cae82f7235c2a741778c7e2ada0b9c51f0a8105c60df8c1a82df042c60d41638b4a0ea406c416185da1b120a7c299134104e62778139125e053c0b0816f02c624dc291848117b2305a0b1c62f02c505be2778139036e2ec40df893e82c7146c5768be5120905860a784ef027224bc0b0893f1036058c4a283a7161a03742118937143e1d9c3be8a9915820c020b1c5af09de04e40b0881b127e23a40a7822b161a16f404b842301de267c11c41618b4e0c020a7c13909de05840a7893e82c313bc09c892f098a17444a283a7161a037421189370902148c3b841398272003c07f8013127504e60a781391281053e2d38bb1075a036209cc4ef098a192c3d586fd0272147c1d38b0d0b7a03bc2ce83bf029e1634082868912061744349414f88462ddc32587ab0e1a1a4c28285d1126903be00680ee8273131432587b30eee1314586843916ee14da094c54b1b6103fe1d68a6681bb0ebc2428b4501e21a2a065c06f002502ee36687c706d5027630c862709121cf204ac00711160f045c24091990217b2041ccf50ae901962b8838f14b1010e14e89628083003418e401f8a9a15e200ac14f03fd003600f851d002a072407f800d000204e2006c51d0cce005400f81c917b6003427f85710e9617ca006c51d0cce005400f81c917b618b440c80ff21a602542188a810082169400689470a621084021400d802231141728a9900ca075c006404180820634297404398522a72020c1a70719005604e80ff0a3a02743168819003e00540208157002202442df85a515320b94485806503ae11dc0214065802226ac4ec8953050206e41a140418a3a02743168819002a0044485866718fe01941728a990082020c31186170a9a032c0bc8463019a00da041c51d0c5a20640088c7f00ca2a64172890b0aea15e41d183b508c6020c066804313c2078453b80bb062903360f385868107026c2f48c1f006d010604e80150a3a18b440c801118fe019454c82e51216007c02090fd044e243c2318477010615e41da8a8f130a01ec3cc8315194a10c425c40838c5a2064065856b05ee01ea032c51d0c5a20646a380cb110d010628e8c7f013a18b440c801505ca0194650809d0a3a18b440c801505ca242c0208575010615e2020c90b0a3a379c316881900222a6433386230c2e032c0bc8037008215ac22940cb8f322a12032c01f227a328200ac51d003e04e404e80cb076a0ec4113851d21fa037414e82b10cce2f6c31688191216007c218800113fa2a041c587bb002a15ac041862902520bec03282c705a630a42f78037019a29c4132816103ce3a820b0cce318fa323c673825f08b21aba094c315097217bc3718cd50fe9032e04e82270a3a43f43338bdb09fe15e422984310002))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0dd89808047008c00780471486004c5418a6701fe0e4452f858314e9008e0118a5f0bf2132c53a40a9855e1e8c85c402381522a0c0238a4314ea22ec44c87ab0da20eb403687e309a21e8c384813917f213640b280231406273c0a685ff144502a60df80cb0152288a065c01301961eac3d1864681971dec37e882b23422a2c0378a028153011c521812f196a297c4e78a750f46097c3d584d11836008c070404782a202a454685a10c961eac3da877b0dfa1ca40238a8302ce273c0df91a1115e20ac501898115160a740658215165e288c23c81b305f1059e0548a8d0b42054432587ab0dfa2fbc49c404781522a342d0815107b2011c2fc8c0f14bd011e0548a8d02a206dc49c8a890c66011a054c0a900ea24e2054c0a9150606fc49c8167130202a45418a890b320f6417e87010efe159441583931516297c332851f1abe29d44d68ae90782064c651416781522a0c5448599037a313c3c186e50e0a07ec4e781fd0502288c2fe8bff140502a649c807507b216946298a890b320f6453a87a108c1008e08586f90d6a273c007864b0d12008c3da8a03036e0844054898082bb043c15541519272135c53a41318b8a1132097c1bf14ea197449c412389ea04c2086c0eb138d038608280a481b31c1437a407b85da046c0c9807a819b242c1d480d8814b04e437040878e861eac043408d901606dc157810502e5021e0438b051195022e41981cb019a1e52044c11f06620a7418b828d043e41ac43e85ee810f029404587e10216022c052810d10ca1f84046880d01c2022404381690da61b5436186f302461d2443488b710f6218a091c08b014a0434432808d101a03842e985d510d60904434410d814a022c3f08089010e04340b486d30eb20214433408b8116023407080870e2a1b4c36b90930d861c9c3ea810b08220d4c404863f06f221ec2629097101d022e0dd8281010e022c11b86f30e4a4702046c1230112023404388b90a121204455412395be217418c871511521b4c44b875902262d6c45540e181121c54367909901c2048c45840e181c21c52091c507114d029609180a5100a048c05288b1011a1ff445340a58112029409781510fd21fbc283876b0e26320c3d287dc82a302340a88a1f11550546044876b0db20592097c007098a044c57d40a591361fcc044812f014a212a097c7f30bfa04ac417412391b6048c28e89088247048c13c851d08722a4c0598c411841048e04680870116048c4298be1109e297440e84110fb9048e566808904f2320c38886d702ca1f542e987fe81c31b3c8ac8c83001a215a052c0a502c9033619986ed185502ee19b8338815b46b4483409991ce071c0f281e711da24846464095815a0732049ca4112322d744f4407b924a365203cc0cd00f5015e34d8bbf0f7100ee43783a71a21002658b8b190cf1001e003803b0b5642b41488009033a11cc00d904b083d00ee569800780f2026402b80e121621e9c049803b012a36d4122888b000e0f040eb8f4705763c6a04ac1bb007237540f881e518de327c6e3403b813201e402b87a7012642c401d8c4d052626741af8aa30a3a14a40914093807642c40e485b9107a479c04983650ab624642d282028127434c0e483d32162311441e85b923ce169404a40798132015c858831b02ba01e4049818b02a2098c1e98c45051a02ec04ac1ed025e0d6c04a41518b4a01e40ae80570316026404980e12162311c8f3803d0dbe1e9c13c81d3188a14a40e780d39232001c4688c6e81270c6c858820502a220f415981910b52024c32a407980f20814559407984f2026402b8529063642c40698b4b0b521e9c03c812381c200ec85888ed06ca300c5bb891f02da156c1e08075024609a468340d382ce42c422a81ab037e2714069809b0426077a0b3d0b103c220c40b385931115078618d90b10356099c0df8c4d138a034a0d5c0e11b6e36d42698b7682cf20c412288452351057613c831b0132015c07090b11abe057429480030caa059c0d58821109a06fc41841ab840a08742294167988e479c0b38205141a114a0b3c9c3133a12d442440998236015e04c821702ce252c02b8b5e82cf026410b80e12162421c28f8a610412121c3d781e102ce470c6af888d037620a43db896c82cf02643d78a6101c224640d580450636133c0b341e181c200ec85883650dda41ac0f183cf051106ae48c82170a3e08240d58489111e28b447389fd089906ae01d851f0412213407090b1210e18ac43690d51642077c14440998f4a147c25884ab0a86163c30f8d5f07620e4407090b10076284c23d8b4714c208240d583610ab6241c47f804523421c0437d877f2132078404c8dd7126502662be809911c90786479809911bd06ae28f89a50955059e5be861f133a204c40a41418b262372049c31b0c2e230c62b82b301260dac3a686a513690386070825101c205040c581c8828303840a085ab15a6038c0d54141a16200ec070816703c209c41b2829b14c2050214dcb69210e0b720f0c09b2159059e07090b104a2059c4f081df188a07846268019016a1bbc05142518b52094432a416782ce471c138cad301c1059e10280e104e20504370805102cd050601d90b102360504478892b1252246c0eb81bf022636a20a0c55b06ca0502138c03b040a42c4315916723ce458c00b802d0166) (ReplayFast.packedGroup 6 0x195400181a9066a33541e18083056616e4869813705be2e1c2f5896715fe1ab40218b6508aa309a041c3350006289404140778b4a024403b9084812316941d483b10315020e2d28b490f75000e001808300da185c0b187d88107058c036805704c22b9427940698c723272021c6651b6615ba001c06d000620dc1d8857b0a3e024a01fc06d1b02214402b801d05ca0044036862d068228bc602803f0c82088401b8a99068228bc01f8fc10bae15fc7e1401d803a0034294401d803a01b42ba804304c60c6403680830aea068c45f404380ae010c036801d010615d4523923704c601a413785f080d302e438f80908087010c036801d210a19a402b862d053a01a406883a507020e0c53582cd058e13c40b780ba81a30cf414e882700da020c2ba83190cd2015c3168a5901a20c4c08080fb01ea29ac4c580d302a22db45f889871fd5034e1478967048e093a068c06d034615d205dc193025d01a614e806d003a06942ba404389da00760368625003a1fec0d1890b0c4a00743fd820d0a9a185c311866900da015c316855d008601a41518b1a8087015c008800d008501a602b83191aa201b46c080bb15320f4c18c8069163a0b7c44a82e5022a2cac52940bb802e05ea00ec00100ae02ec52380d1016e18b457680c90c2e189431183190cd201b46c0855d003a0bb40b08133161e005c837904b0346164200ec61700da19540b18961094615ec0e280b72096185c03686550c5a188c064855d018e015c0cb854d12c226ec251801d02da30b2068c3190c4a354430b862300da360402b88a90a32055c50a839f12c2058205dc7bb00db034403680bb0ae2034c11e824301c304c42f740d380da000c05d856d0c5a172c39a85e90cf2111412740d1817615c433b80938496114a03dc45505da046c091406d8126169405d81b700f603442d3806d03860af4044c7e30111034603d80930006169c2d2805706320a740ca8bf101a62be408484f0812701ec00180bb0ae2070c2d385a500ae024c18c800d053a0424186815b110a13c40ca8529112a1a0c68d8f9103d63edc14391cd0899024e2d28a0f0b4a02ec0db91a10e061ddc14c8571038607142d380d11ba6024c07040d18126225429b4093898a252c442407b8b4a015c05d81b7188a0b9401b807b0126004454c81d71356268414c8a2f0dfd024e03d809300ae064405d409380ae169c05d81c5038601ec04985a5036e163c31986470f5603fc2b88cb5029e147c27c80d0829f1bf48d085f9132d03fe26284dd09ce252c50e89af0d222792049c0bb0ae2422402b807b188a16941728037036e169c54c89cd012603fc14b814e8127015c2d280bb05ca15c4844807b0ada169c28f819302de024c6c48a2680f7015c0d0807b052a003418c80bb188a169402b82e5006e000c0db85a700222a644e6810901ff03ac26d80ff137d01ee18c85a500ae000c3168d510aa2004403d4195851e2fa20a8c683032a05420adc00d01de000421788c90a5501ee558807a81a70c646be88cf167a06544af833d061d02ee2d385a50176221427c805710b102ee2d385a5181d022627c88d880db05a43d586fd00cb46845754057851a17bc0328d9d0112067402b828b013e08fc17a8ab280af18b418d80030cf2019441c8d9d0b4e0224111825500ae0a342f78a5d017601f40cf87e5043e01b437686a920b20774442832901a5015e14685ef00ca36742d3808914ba0c6c31680c9016e11cc0018255044619e403e819f00ae056c83584f9110a087c1ee82c501a5056e09281e880cb367456185a505d206ac146806502b609dc0cd819d063618b43f284c3147605fc1a48819060a1a6443e8473033e049458388a3156506ae0328bd3033626dc0d5803703ae293a0d5c5a505d1056e13b8d4f0bcd01960cd828d0bde2e6c0ce828d0c5a367418d824f000617bc33c84450e6a0bc40d5815b0542169441c859500ca09f4189834883570a343168d9d0636093c00185ef033a19e4222873505e20a842b685a50b2a09f41a482a506262804596419d863610ca069c11b01a506464eb8a2b036e224437e872114160c841a74167801e059a0c5c2e3131d05de0e080ca822b0b9408a41738bf225ca0b7c83d1a2215e2054c1690f561de433080a882d3003c3b441678eca17d43009150810f021c33e4151986a25220a3c1bf02de1eac0ff40c181821a6a097c59b1292003c5f88fea823302dc3c2867a822b043454c41098c5a2ac207fc11316a60ab2070ca7f15ba29ba065c5d50ac500ee40a803a808f16f4917402380462a340238a4314c2297c05489cf14ea131c4d88109022a032c043847d0152273c31e8023151a011c521812f150616a414b88b50df61c0c3ad908307222bfc1bd8a8b0a8e1a12065c0a9139e18f40118a8d008e290c065812f150616a414b8891036e15dc567857507220dec29e82be819702a44e78023151a011c52184ef14ea24e43e18a5e8153008c5468047148602a451185fd0fce280c52f8a75146224e2054c023151a011c52180cb01522a0a065c08700462a341588047148622d445b893914be043c26f815d0d821c843b9814706a60d3c08c853b0a6e05d412d845b236a1094196876d065e28c429340a9825e05dc52f40238046260405482ff150502a6054810b127102a606580a9008e290c1d48a668197)) (q (ReplayFast.packedGroup 6 0xe9c048809914c2011c25786190c3e025c05285ef1006082c16c40a585da0752023c0a501462c342f48d4f008d029605282050455029605183a7083a41dc58640a3874e147c1158449040a028c1ab841c8147002428f83a7019e12c420580a3095e188c2e584890456081405580a500de199401183d9025217a45a181c902be14a406a801903ba06241b080ca81ab072410288b30195033e11580f1040a0e9c28f844900a20d5c24785292326028c01183d90f1e2e4c2dc8129019702bc06540ab874e147c2248437059e035c40940a58012028c1d3851f0456081433280cf01aa12bc05282ed031202ac46240d581460e9c28f8449086e08ac10280d501af188c24785d70b950356004822b232601441d3851f08a2112421b8099040a199406b85c304d618a406a8a55014d035e47a85cb01e60bb410d40d580ce0722067c51f0cca02c2065ce9d1d4e3aac7578c9b1d4a397474f825706e6035c3e040b180122912053cea1194207c476440a38146029c004851f074e12bc16784490b8a19940378a090312082c2f740a78a3e0e9c25782cf0892171422880a7000a295c06785ee814f002433281ad0931028e00483a70a3e11242e385c508a208ac21b80990cca029c314878f00a2028c5e982052222306452a8b22814f08ac1d3851f040a127c16040998c4e28d402884028113121485a808900e2220c0ac409781de2c32048c6bb026e122425740418d1a002a01fc51d004500f60538643007a00fc065800b09aa2db443c8645064e1eac02089bd0372253a020c7ab0dfa12ea01ec0a70c86152c01e805700da03d484282e50682025c5568fc118be3f6201ec0a7007a010420780cb036e002c26a858f012219143d586fd069a0262020c00b0196135401e858f012219143d587570dfa0e440208023092a25d40dd809991222702020c0a7007a152c55685710162190c065800b087220fc6528b8f0bd2228c04c403d8012029c57f854b0cca032c00584d5155a01042f98117007a08c2020c879159e06dc57f83910082192401187ab0eae125463640cb814e039406a80cb0a962cdc86989a70ae2190c28f82f700160ba427c86c881cb029c06580e50a3e180c8878d6881cb00444b38c1881ab002405383a5019631845f185b904720354311861d0c2e2a8430140d595ca029a065c0a70c8600fc03682388127024c01140bb80122062053c013122a004c4ea86f91281025e00585990016168454c4089831a06142894087824a002a026c393001500f657f8441178500962a9802b0032084c053831c80430ac400980250f561bf401040258c6e1554323402197de2502004c03d0c5a19d4004804d0392081c0d38c5680130024012862b0c5e2492004c62f0236002433a808704a60094316862b004100963178455004a00f43398ae8804b02240128b270c5e2352044c03d082e025a043c2050079017e1f7800a807b002401e862b0c5e1acc27a8ac917ae07ac5fd403d807a02241ec80090cea17bc13d847717a6093405d8aab17722e945d980d517422ea402f845904ae0b241618b35175e05d404340bb8c5a02ba04bc0090be500f600485ef0c5a175c32b803d012d022605d80090bde18ac3178b9b0112002c315862f09ee040a05dc62b0c5e1aca04bc09702aa0514555409780122ad45d281e71789022627b8ac88013002433990fc8013182c3098097017602241b2835d00120b5c16c826d03b604da05dc0e51846063a04bc62f0c5613d43598b908113031c062860b0c260d941ae81f305b20026339862d0cea18ac317811b001100864698b0880130da4004400b949e002c044809714a2008405d4097819603fc50b810102120a74597814d01f620ec17c80970f3903ee08480cb0632040410a8791143603fc07d8c47001a1f42084c9eb053203ec525853f00421fc43e683910df61c1451f80690c1228e42408121004504064db863b01fe285c07d8a4b019607e438086fb0f121c1c4dc88752146176418f89ea81ff032c0058007098a0c6c13c8285004628e4089875f044e27ac2fe89b68197008407d8a4b037e164c065896c81f7000c00540898006292a03bc2bd1b3e0222005ca53001603ec03b8021020205a43d580ff0ef10406529800b14962db44db86370c8e1eac37e8877129a22445f68a4912c903fe52885d312d903ee03b8a4b00da07a4046c4f916a101de0058a530042004c0b487ad0f261744528400b94a6002c52581471231002e0058077044a294c0b487ab0dfa2ffc04685b901f6003423485a281f7294c0b487b30eee28fc0b68b3a811b152c59b81e880ef25b4529800b02d21eac37e854b00da15d40db8a870016294c0b487ab0dfa02340e8400b8a96294c4db80fb03d22cdc0db807706960a5c00588910e461bec382896d0e0e1ed407a81d9237901de529854b03d22cdc0db80fb136e32d403b8057142d03ee07d8a53136e18dc2c782e681f7294c07d89b70a9615d40db88850b8103ee4db854b166e06dc572858f196903d602b81a1007d034e335816681a313dc6a440bb837e164c39c40b9966e147c62583b102a5024e3308778812318dc31989131366020e27085f880732db401c842d23510106333862d008101de2cb85a112d1010602090a68007058c03b822f000501de001804389e6001a001c3350b4a1e342d280770c7e) (ReplayFast.packedGroup 6 0x19a000c0fd0001002e1ed800a829f0f94005414d87c6002a0a3c3e1001505161f3800a82730fac005413187e6002a097c3ff001504a61f6800a824b0fdc005412387f6002a090c3e9001501d603a800a823f1664005411d8b3e002a08cc3f10015045e1ef800a822b0fe4005410d89c6002a084c3f50015041e1fe800a820b0f040054103899e002a011c5130045040628b802281ff146401140fd8872008a07dc43d004503e6245802281ef123401140f58a36008a077c6670045015600c805481b7036c08c40ed90be1faa070c0830532221424d40d58016064c6888c08813f3b6c3298ef8812b080c005408f8392002c02c8a0d186a01140be405b83921392028c0510129015e6bb807b00a7014c146805701d9014e02d80d5003a027c029820f06360a3461d8201000a046c054827280b70a3406a801d00a6090c047805b01c1023e029824300ae2722029c0d5003a0c6c0478839051a015c127824d00a611146238892813f0a342f780d5003a015c145809f02620eac4e4400d801a2a5a06ac00d01a90376006894881a7003454c40d1801a234a061c00d06a902f60068a36817300344c640ab801a2e8a054c00d1249029e006893c811b00344e34083801a27e203bc00d132101c60068a0e80cf003453f4065801a277201ec00d14dd00e6006895a804300344f8401f801a25f200ec00d1535004e1d1801e801f1214011400d801a003c2a584ed001e0074036800f003a015c00585a1001a003c11c84d50c860342007c0f9007a003c009800d08320072009c00f001a05a43d587570dfa01bc009802113da20c48d64021802602f46cc89f6801f008400780390026281c53c85f7128100e601081690f6a004c006801d042a0a740cc8a288043004c01089d4803b00740e4803900ca06ec0098643023620c41578dad0e0a0ba43da816880cb00e400e8013130625c42cb85f9099625da01cc01d0026001405587ab0dfa00e40328959235a4684085804480cb001432185ad0ec6002c28f80130f4a2ba4176881f11c500e600e81c9000a02ac3d586fd0c8616b43b18013001a06ec5ff8f3d055e00e43d282ec807304143f680050016030c5028f49078227da00ec01d037603d40b487ab0dfa00e48d08067001601943d9877701f627ec06e80228073003400e81bb01ea05a43d586fd055e041401c854b0c8601c41d8898710dd01c60dd81690f561bf415485fb055e003c0898b55143900e6006811f01e9007607b800d0a9613b400587690f661ddc00e83b1211203ba00ec64309920c9c4ba400d803a03f4006807100ae00e40b487ab0dfa007403886030172041459c401d803a00e6006807100ae03d200ec00d00e205a43d586fd003a06ec06982af00ae019c00584d500710076038800d00ae05a43d586fd16da190c033800b099205cc32f8077014e007203bc071001a015c0b487ab0da217fc0a6834d02ca238200ec0830ef100460028076801b01c4054800d0c860074036808d001a00441a689f2802301c4054800d003a01b400881690f6a1ca43d586fd1b321b6c50e401d802205a43d586fd00ce002c00e808317fe1eac37e80a79b3225d2041cb6d0106255c2e989ee803b00440b487ab0dfa180c08282af036e029a006c07101fe007400881690f561d5c033800d0016008c27081130fb503fe038801d002205a43da872904ba28748e08974815300440b487ab01521de40068d66811b0014046403d800a00f207ec07101f700142428c3311b101c65b680f9002625043fb84eb0a42192c3d586d102ca053403889c481f3004c56d40f7801e03d6033803c81272d140114013812603d4321809305da004c28f85bd15d20f4c00584f90f51024e00980930aae06d2009c005002605a43d5845502e103d622a811b0c860bb409140a58c3e0292079c511004503c603880228127004c0b487ab0dfa1f3417f895d0126004c47581690f56042c0b84093801a004c0b487ab0baa024a077c97f09ce14da06bc0d7046a041a072cbcf1bad0376267863081af08cc0b586d30dae424c39382af04220d4a06ac057152e174432f9065037e16bc54d8c431055033e7e68fc70a0239ea066c0030391032e649850119f102fe1ee841b001502ae0b4803c814f190c607400980120a9a052c0090311028e004855c81430024463409d801202fa04cc00902f1025e00480fc812300240d7408980120a0a028c00920c1011e0048678800b298406680050112004c4e88047162a008c1d3851f01f2192402887aa81132524002804700462c342118a9905d211dc3fe810c80a31c3422484230a0a060c3038dcd1251011e02383a701b9011e1158047000a0e9c5a285a700a20024333864101ed011e24283a7168a147c1158205083a0d5c0788516800b0e9c28f804708a208ac10282c1023a10742c7813909de1314050844900da0244002839d039a041407880f3012e0bb40c98ed9013210c40068347011203146c240998a523b8c44a89c50abe0d6204bc00910e62b0c40c823f05410246023822b040a0e9c28f82c1027213bc05084490056085c5c98b450c3e2e3410b802b0b7a081428f82ed0326027461a8137018e48bc0478249014d023e0048b42808f0e9c0238b45045603c486f8346808f028c2de822b161a48bc05b910f0012147c051822b161a16f491780c7011e))) (q (q (ReplayFast.packedGroup 6 0x1160068029051a000c0224055801a002402082e1124e27040958a5a800f001c014800d00820b84626404580121154057823a800f003402080070ca600a41b28003051a016a014c00d005201060068009000e13cc03180090082222c122812701d50106006800902360174022804100c60152020c009023601846ed8041097a015c6f14055801a001c004811b00ba049c01b8055008211f426284970eba1b1c6bf81490a92479c0f3831b0b7236b2030c00d000e002408d805d008a10342058c63183a37940fb81ef1b9e313401b405d801a010402a847d000e131424b875d0e0a02b42fe887111f101560048927001a01040048055183a04ac4e040578b66365202ac00d0012046c02e4041801a002408d804100aa246c02b8d9d00bb16ac0224057801a01040048055023625bc0dd80cd1b59015602080090216246a020c113001a0104004811b000616ac6ce81c9028636b2022c05500890106020800c80ab3444040807f1bb2377c05b801b00160f3c6ed404d809a0962022c07518c5010e0c38b6f04e90106004804280432b4c0064009801a001c277800921aa0084688865300ba01041af8836808300340108029947a001a010c00d000e002425184ef21aa008445180290f92110c0598909128e01cc0a9803080530034003800909460c6c0208aa2804300a40104041801a002400384ef1a2200ca014c00d000e00242518ac50636000c1468a6301760152010c029001a002400384ef1a224354010800d0012001c2778d1121aa000c0e480330946129c24e864d02ae02640448b228053003400384ef0012344460e80490052000c0e4804502bd00a60068c1d00120124003863f09de344401984a3094e127400181570dda028c014809d078d00a600681c90c7e00cc04b91e300510026006800709de00240b6800d0082024c00480070ca613bc0c3808713fa0f541e980c7005a201c0674041801a001c277800910220f4c32980868013003400384ef0622003400384ef001219440204029815e04fa004c00d000e13bc0308677183a0c5c0048057018e27f4238803100e600a2030c00d000e13bc0308b7c80130184004805780ae0194033900280cb019408a81171a09015e02b812f0232053c67b405780ae34040058d0a80cf403c0a38d1880cb33ec0f781f503ee3de47a191db1f55018609a896b0232266a02ec155026900a6014805d00c2019408a8161192d01967fd85011d11018609781190195017602e812f023233fa02ecd17022a4002014c15b005204c40b14057826205147fc40218252338c09480211fb1014e087815d029500f666f8fbf027204947dd90d51f7100e603a8ce2804304bc7e9401f8b560032009d00d203204e468b40118006003600f800d0022004a00fc01f001a004c1d8816501ea03bc010825d0161007e00980050a3e00840c38151135a030c0d8401d93fa00c2006c039002600740a88661000a003400f8077002600740a88661000a014c00685d50f26424c48e8761038205dc13282a90212130200fc01f0baa05dc29c8123215500e603380570026007400280710206039200ec03d002600746bb851f017203f46208038807b004c00e8d77001e001428f800d00ce01dc06881031606159c053877500ba00e200ec071001a00f400e85d1037e2f9201ec0210026001428f8053007a1d8c4d688cf0b5a3bf2029c013000a030a01ec51f001e03f4030803981fa00c2010c053004208a401c40218042004c5d88c0e8073004c0108c4b0026008401c85710b4e13e4437403980422c4c0094031801e03ca010c0530392034406e8031003600842d6876300fe01d465c403180a6072406880210b5a1d8c1e980c31e9100860028012802b03148594013823602a403d801309ea1acc00a8b2906c216cc0238dff02a200fa00ac4f50d663682009c021036e004c00a807b00a6008418b8039011600c201cc07b062e01bc018c0650276034a010c07b00a600840dd807680432eac00980a911110056055866d0e0a0082009c013001a175403b801500ae01c200ac013001a19ac0698067007a0a6423e83a11b31004e0098067007a044c03580708027004c00e85d300ae01da009c3b709e22214036801500260f4c0188039110a034c05e810501ae044c0378227011900c62a580fd0b9e086401f8db30cca011c1818165076a00c201cc151030e404200ac03d00da0edc442854b0072020c00a86e701fa0e445e38578807302a411d806b037600e206bc66b003e288408980d680db152c03683b7210a015c3d08575110a13c40698391036e047c80980bd020a0382010d1a100420aba018c0f9020203dc018413f995e388409f8dac82af023c50a86a6819f055c067813113c505b60038653040a2dc440a80810c4201fc059836f002e1e2c353416b82723bda0b4c635194e0534651415382ae278c0a28fd71cfa14047e8412982a604a40a78ce682a7054c676416782ce33840a28fc482cf002c0988ce282cb00fc07e844882c73a6480e8501202d058668785011a2d03ee0838ce28043044c0104013a1a6004a07cc0f901f604020abc1571fb9057e7998caf028a3cda0adcd1f11de32620acc1591dee3c240948ca682b305640a2814f19590566651812f1df9055e7f285011d0105564ca814f133503ce07a80f282a705147f341518a46) (ReplayFast.packedGroup 5 0x282004c00109e62a440138a79020a148c018800913fa00e2013cee3003a305402a807519d500760008029003a1b34843806f004d00a600e8029003a0004461804116d21d54509816700961b3402384430d4d008e01f8022808f054c07f402987a60f5401680c702790096042865d00a61d740f8882c803b0004014806f008a00744518815010201fc00480b3002e201c353401d800200a4037801d1022129c1e98086803b0044014800100de02b40228c35003a0724603809100d63b5a00ec0010052012401b8045186a004403780ad1646164402185e9012603d400e8047011e0c6403580248093011461a8011188a250401ec1bf1d4100a6022811b004f11546ca400180520002012c03718b201e404b4001804a000403b8041029a009c0968049128e14d47eb4027829a017c7e2802707a9009601e807680030044014807700c601c402e85ef1736026c0208fd5004a002c7e5812d009e00040e68afc80bb01dc0148041004a038c185807d1f96006c0058880807b00940204035853a01b2012c035004a012407d8fd4806b00d402f810719c100d67e5813119d1009e0a68fc508e214d47e64025829a0514674401385b60b5414e80988003006403f8013004a086400c8027005603a400080b7005e0f3c02285cf017e110c073402597d2000605b802f079e02fc05c80b7005e037c04a80130cd202cc013851f0bd214c4023844f004a00d40004013816e00bc1e780130022044405f4013803200bc013803d146a01c405b83cf008a02cc015808d0a6202fc62a8013026e0b7c02e800f0942156c5b7403d808a02cc05a8067005604f402d803d0b360242006c58f0162041c0a2800c817300440884013802602e4684814d1a3502e608381452021027e653816b1e0d003604f800c8007000c06a40b182d20032012c003004902be001870a815b000c4bd40ab987a0032054c70f0019029e3eb800c813b000c0c0409980062d3a04bc0030d1d024600185ba811b000c5fa408b80062cca044cab70019020e00190b480f7425c00640778cb60032039c64f001901c631f800c80df13bc006406d80060d12035c0030681019e001833e80cb194c00640638cb20032030c0031451017604880c080b7000c171405780460404236818c8083000c0204055800600346be916d20ae05fc38740458006064a020c1931dbd007638c801c805311fc00640218a3e43541c340099a22205404940078006296c00381030236064c27984551b41001e003827f0041001e0018a1d06a61c8437e801114ca06fc157810b124d000e02a800d00520a340018041000e0acc1b280090236011408981431b19)) (q (ReplayFast.packedGroup 4 0x268c116809c801f00340058593037e003c2b2882b07220abc381875b010a1f6c0b28a7c801f1e043c1875b0e0a210a005c4c500f60432004c001000d001608e804c8003001400783d500120114000800b1dee048408b8f0708263bba005c0450232053c6888eec800301140008f091dfa05340058f0d08263bd2007c005001202dc0404009800a00240008a94801301140ac8001800202240228009001e0082004c013001e0022009c00f0075000e1588002800301cc000400f80ca0002006c07100050026006809e8007016c000c01d00e2029c00e8015000213cc038800f0012000c015802f053e0f4c0998087093a028a004c00109e6003c00e80150012155c03880c90dda0f54043849d0946014401e4003800213cc0078041003a0054004855700e21a6c00b81cd00060b6c054829d015e004c1ea81668007005c00084f3002a006401683d30006021a00cca15026e479406380f107aa021c5858152802f0004279801500360f4c1d9808680270004004855700b200740528037002a01c40098c350152010c041808b0045005600e8071010201fc05a80b30032005c34d8137026600d416a400f803a187c337803301b603b405540098022007403880a712820004279801d00e200240c3801501de003c07a80a315e6020c02b8307142a) (q (ReplayFast.packedGroup 2 0xadc0038005000229ec23e849701b21d72003c01115210006000888a800b00045344003800a000c0088060800b00040088007000600344a0800b004a29e2001c0090226000c00781bf028206fc33585d50ba2001415786fb0e061c143ad8931003e14fc23e80690c12125c14a84c500f601c430b89db12aa) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31250 : (runProg 6 (evenMask 217) (s31250,get4 s31250 0) p31250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h63 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4036 u76 76),(R Z7809 u104 104),(R u1 Z4 1)⟩,⟨Z1032,Z5564,Z1032,Z1032⟩,⟨Z1838,Z6532,Z1838,Z1838⟩,⟨(R u57 Z2944 57),Z7168,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4512 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1193 20),Z5826,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R (R Z7357 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4820 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z6108,Z1479,Z1479⟩,⟨Z2310,Z6861,Z2310,Z2310⟩,⟨Z3568,(R Z7476 u16 16),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5291 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z6314 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7045,Z2623,Z2623⟩,⟨Z3782,Z7614,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1074,Z1074⟩,⟨(R Z1870 u104 104),(R Z6584 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7205 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4602 u107 107) u115 115),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1277 121),Z5958,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R (R Z6783 u16 16) u28 28),Z2171,Z2171⟩,⟨Z3373,(R (R Z7401 u16 16) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4863 u76 76) u115 115),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1554,Z6148,Z1554,Z1554⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨Z3615,Z7503,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z819 1),Z5429,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1743 102),Z6354,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u20 Z2686 20),(R Z7078 u16 16),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3835,(R Z7691 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4376,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5685,Z1105,Z1105⟩,⟨(R u102 Z1955 102),(R Z6674 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),(R Z7251 u28 28),(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4691 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),Z6004,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,⟨Z3433,(R Z7420 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z550,(R (R (R Z4893 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R Z1601 u127 127),(R Z6196 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7533,Z3656,Z3656⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5472 u63 63) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1773,Z6400,Z1773,Z1773⟩,⟨Z2745,Z7100,Z2745,Z2745⟩,⟨Z3876,(R Z7739 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5775,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7295 u16 16),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4774 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1427,Z6050,Z1427,Z1427⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,⟨Z3505,(R (R Z7449 u16 16) u28 28),Z3505,Z3505⟩⟩,⟨⟨Z651,Z5243,Z651,Z651⟩,⟨Z1644,Z6260,Z1644,Z1644⟩,⟨(R Z2581 u58 58),(R Z6961 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3718,Z7582,Z3718,Z3718⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5517,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7133 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R Z3999 u76 76),(R Z7758 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4195,Z7822,(R u1 Z14 1)⟩,⟨Z1047,(R Z5577 u115 115),Z1047,Z1047⟩,⟨Z1848,(R Z6544 u28 28),Z1848,Z1848⟩,⟨(R (R u57 Z2948 57) u58 58),Z7182,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4567,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5831 u63 63) u115 115) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2119 121),Z6762,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,(R Z7372 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z450 26),(R Z4828 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1487,Z6114,Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6866,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3574,(R (R Z7481 u16 16) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5302 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z6326 u16 16),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7055,Z2634,Z2634⟩,⟨Z3789,Z7620,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5642 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z1894 u38 38),Z6604,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2964 121),Z7216,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5972 u16 16),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,(R Z6789 u16 16),Z2183,Z2183⟩,⟨Z3382,(R Z7405 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z500,(R (R Z4870 u76 76) u107 107),Z500,Z500⟩,⟨Z1574,Z6156,Z1574,Z1574⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6888,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3619,Z7515,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),Z5439,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R Z6362 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2706,Z7082,Z2706,Z2706⟩,⟨Z3858,Z7705,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4390,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5696,Z1116,Z1116⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6692,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7268,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4706 u63 63) u115 115) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨Z2244,Z6815,Z2244,Z2244⟩,⟨Z3443,(R (R Z7434 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1605 u127 127),Z6212,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2525 57),Z6923,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3668,Z7550,Z3668,Z3668⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,(R Z6410 u28 28),Z1788,Z1788⟩,⟨(R Z2766 u118 118),Z7104,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3881,(R (R Z7743 u28 28) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7307,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,(R Z4782 u76 76),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6062 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2260 48),(R Z6844 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3519,(R Z7454 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5253 u115 115),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1655 u128 128),(R Z6276 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2586 u58 58),Z6986,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3739,(R Z7590 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z974 20),Z5530,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1826,Z6484,Z1826,Z1826⟩,⟨(R u120 Z2911 120),Z7145,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4011 u76 76),(R Z7763 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4214,Z7827,(R u1 Z18 1)⟩,⟨Z1054,(R Z5589 u107 107),Z1054,Z1054⟩,⟨Z1858,(R Z6554 u28 28),Z1858,Z1858⟩,⟨(R u121 Z2952 121),(R Z7195 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4575,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5856 u63 63) u115 115) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨Z3339,Z7384,Z3339,Z3339⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4839 u76 76),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1497,Z6120,Z1497,Z1497⟩,⟨Z2342,Z6871,Z2342,Z2342⟩,⟨Z3595,Z7489,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5312 u63 63) u127 127),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1712,(R Z6334 u16 16),Z1712,Z1712⟩,⟨Z2668,(R Z7070 u16 16),Z2668,Z2668⟩,⟨Z3809,Z7627,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4340,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,(R Z5663 u107 107),Z1089,Z1089⟩,⟨(R u102 Z1899 102),(R Z6636 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3018,Z7223,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4643,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨Z2188,Z6799,Z2188,Z2188⟩,⟨Z3388,(R Z7409 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z517,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z517,Z517⟩,⟨Z1580,(R Z6174 u16 16),Z1580,Z1580⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6892,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3633,(R Z7522 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R Z5445 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1755 102),Z6368,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2722,Z7089,Z2722,Z2722⟩,⟨Z3862,Z7714,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4404 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5704 u63 63) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6712,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3107,Z7281,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4717 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,Z6028,Z1385,Z1385⟩,⟨(R u48 Z2248 48),Z6823,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3452,(R (R Z7439 u16 16) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z615,Z5216,Z615,Z615⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6232,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6927 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3694,(R Z7557 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5494 u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1814 u115 115),Z6424,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u62 Z2777 62),Z7122,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3959,(R Z7748 u28 28),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4478 u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1165 71),(R (R Z5791 u107 107) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z7322 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4804 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z6076,Z1459,Z1459⟩,⟨(R (R Z2289 u107 107) u112 112),Z6850,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3527,(R Z7464 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),Z5271,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6292,Z1659,Z1659⟩,⟨Z2602,(R Z7022 u104 104),Z2602,Z2602⟩,⟨Z3758,(R Z7594 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z982 20),Z5549,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1830,Z6500,Z1830,Z1830⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7156,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7782 u104 104),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R Z7843 u104 104),(R u65 Z22 65)⟩,⟨Z1067,Z5611,Z1067,Z1067⟩,⟨(R Z1865 u104 104),(R Z6564 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7200 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4590 u107 107),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5868 u63 63) u115 115) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7390 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u126 Z1535 126),(R Z6132 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2347,(R Z6876 u104 104),Z2347,Z2347⟩,⟨Z3610,Z7495,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5422 u107 107),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R Z1738 u38 38),(R Z6344 u16 16),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u20 Z2676 20),(R Z7074 u16 16),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3824,(R Z7648 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4356,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R Z5671 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1905 102),(R Z6656 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3032 57),Z7232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4647 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z5990 u28 28),Z1359,Z1359⟩,⟨Z2202,Z6804,Z2202,Z2202⟩,⟨Z3425,(R Z7416 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1585,Z6184,Z1585,Z1585⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6896 u104 104),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3645,(R Z7527 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5467,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1762,(R Z6382 u104 104),Z1762,Z1762⟩,⟨Z2732,Z7093,Z2732,Z2732⟩,⟨Z3868,(R Z7733 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4416,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5759 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6731,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u128 128),Z7287,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4730 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z6040,Z1390,Z1390⟩,⟨Z2252,Z6833,Z2252,Z2252⟩,⟨Z3458,(R (R Z7445 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z646 u78 78),Z5229,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1637,Z6248,Z1637,Z1637⟩,⟨Z2567,(R Z6935 u16 16),Z2567,Z2567⟩,⟨Z3710,(R Z7568 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z943,Z5504,Z943,Z943⟩,⟨Z1818,Z6440,Z1818,Z1818⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩,⟨(R Z3990 u76 76),(R Z7752 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4498,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6751,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7347,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6092,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6857,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3550,(R Z7470 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5280 u107 107) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z6304 u16 16),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u118 118),(R Z7038 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3763,(R Z7607 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5557 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1834,(R Z6516 u104 104),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R Z7163 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4028 u76 76),Z7801,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u76 76),(R Z7810 u104 104),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z5565 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1844,(R Z6534 u28 28),Z1844,Z1844⟩,⟨(R u57 Z2945 57),Z7174,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4554 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z5827 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2097 57),(R Z6759 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,(R Z7359 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z436,(R Z4822 u76 76),Z436,Z436⟩,⟨Z1481,(R Z6110 u16 16),Z1481,Z1481⟩,⟨Z2313,Z6863,Z2313,Z2313⟩,⟨Z3569,(R Z7477 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z5298 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z6316 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7046,Z2629,Z2629⟩,⟨Z3783,Z7616,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R (R Z5631 u63 63) u127 127),Z1075,Z1075⟩,⟨Z1871,Z6592,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7209,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4608 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1279 121),Z5960,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,(R Z6786 u16 16),Z2173,Z2173⟩,⟨Z3375,(R Z7402 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4864 u76 76),Z493,Z493⟩,⟨Z1556,(R Z6150 u104 104),Z1556,Z1556⟩,⟨(R u48 Z2402 48),Z6885,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,Z7506,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5430 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1744 102),Z6356,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2687 u56 56),(R Z7079 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3840,(R Z7693 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4383,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5686 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u102 Z1957 102),(R Z6680 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3071,(R Z7253 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4692 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z6006,Z1372,Z1372⟩,⟨Z2212,Z6812,Z2212,Z2212⟩,⟨Z3434,(R Z7421 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z555,(R (R (R (R Z4897 u63 63) u76 76) u115 115) u127 127),Z555,Z555⟩,⟨(R Z1602 u127 127),Z6200,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2515 57),Z6901,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,(R Z7541 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z897,(R Z5473 u107 107),Z897,Z897⟩,⟨Z1777,Z6404,Z1777,Z1777⟩,⟨Z2757,Z7101,Z2757,Z2757⟩,⟨Z3877,(R Z7740 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4423,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5777,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z6738 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7297 u16 16) u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4778 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6052,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2257,(R Z6841 u28 28),Z2257,Z2257⟩,⟨Z3509,(R (R Z7450 u16 16) u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5246 u63 63) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1646,Z6264,Z1646,Z1646⟩,⟨(R Z2582 u58 58),Z6965,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3733,Z7584,Z3733,Z3733⟩⟩,⟨⟨(R Z969 u115 115),(R (R Z5520 u63 63) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1823,Z6468,Z1823,Z1823⟩,⟨(R u120 Z2854 120),(R Z7134 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z4002 u76 76),(R (R Z7759 u28 28) u104 104),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R Z7823 u104 104),(R u1 Z15 1)⟩,⟨Z1049,(R (R (R Z5580 u63 63) u115 115) u127 127),Z1049,Z1049⟩,⟨Z1852,(R Z6548 u28 28),Z1852,Z1852⟩,⟨(R u121 Z2949 121),(R Z7188 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4568,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5834 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z6764 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4832 u76 76),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1490,Z6115,Z1490,Z1490⟩,⟨Z2330,Z6867,Z2330,Z2330⟩,⟨Z3579,(R Z7483 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z6328 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7062,Z2635,Z2635⟩,⟨Z3799,Z7621,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4334 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R (R Z5646 u63 63) u115 115) u127 127),Z1082,Z1082⟩,⟨(R Z1895 u38 38),Z6620,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5974,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2185,(R Z6790 u16 16),Z2185,Z2185⟩,⟨Z3384,(R (R Z7406 u16 16) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z503,(R (R (R Z4871 u76 76) u107 107) u115 115),Z503,Z503⟩,⟨(R Z1577 u63 63),Z6158,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6889,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),Z5441,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R Z6363 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2709 120),Z7084,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3859,(R Z7707 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4391,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R (R Z5697 u63 63) u127 127),Z1119,Z1119⟩,⟨(R (R u102 Z1972 102) u104 104),Z6700,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7278 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4707 u63 63) u115 115) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z6016,Z1376,Z1376⟩,⟨Z2245,Z6816,Z2245,Z2245⟩,⟨Z3445,(R Z7436 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5209,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1606,(R Z6216 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6924,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,(R Z7552 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z913 u84 84),Z5484,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,(R Z6411 u28 28),Z1790,Z1790⟩,⟨(R Z2767 u118 118),Z7105,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3915,(R Z7744 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4455,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5784,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6742,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),Z7309,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6066,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2261 48),(R Z6845 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3521,(R Z7455 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z5256,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1656 u128 128),Z6280,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2589,(R Z6995 u28 28),Z2589,Z2589⟩,⟨Z3741,(R Z7591 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5531 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1827,Z6488,Z1827,Z1827⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7147 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4012 u76 76),(R Z7764 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,Z7828,(R u65 Z19 65)⟩,⟨Z1056,Z5592,Z1056,Z1056⟩,⟨Z1859,(R Z6556 u28 28),Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R Z7196 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4576,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),Z5858,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z6771,Z2151,Z2151⟩,⟨Z3341,Z7385,Z3341,Z3341⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4840 u76 76) u107 107),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1498,Z6124,Z1498,Z1498⟩,⟨Z2344,Z6872,Z2344,Z2344⟩,⟨Z3596,Z7490,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5418,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1726,(R Z6336 u16 16),Z1726,Z1726⟩,⟨(R u20 Z2670 20),(R Z7071 u16 16),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3817,(R Z7633 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨Z1092,Z5666,Z1092,Z1092⟩,⟨(R u102 Z1900 102),Z6638,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3020 57),Z7224,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,Z5984,Z1352,Z1352⟩,⟨Z2194,Z6800,Z2194,Z2194⟩,⟨Z3390,(R Z7410 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z4877 u76 76),Z519,Z519⟩,⟨Z1581,(R Z6176 u16 16),Z1581,Z1581⟩,⟨(R (R Z2453 u107 107) u127 127),Z6893,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3635,(R Z7524 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R Z5449 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1756 102),Z6374,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2723,(R Z7090 u104 104),Z2723,Z2723⟩,⟨Z3863,Z7716,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4407,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),(R (R Z5707 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6713,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3117,(R Z7283 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4718 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,Z6030,Z1386,Z1386⟩,⟨(R u48 Z2249 48),Z6828,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3454,(R Z7440 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z625,Z5220,Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6236 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6932 u16 16),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,(R Z7558 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z921 20),Z5495,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6428,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u62 Z2781 62),(R Z7123 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3982 u76 76),(R (R Z7749 u28 28) u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4484,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1167 71),(R Z5792 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6746,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z7326,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4807 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z6082 u104 104),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6853,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3531,(R Z7465 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z5273,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z6296 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),Z7025,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3759,(R Z7595 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z5550 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1831,Z6508,Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7158 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4019 u76 76),Z7784,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4250 u63 63) u127 127),(R Z7844 u104 104),(R u65 Z23 65)⟩,⟨Z1070,Z5613,Z1070,Z1070⟩,⟨(R Z1866 u104 104),(R Z6568 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2957 121),Z7202,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4591 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),(R (R Z5871 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6779 u16 16),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,(R Z7398 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4859 u76 76) u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z6134,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6878,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z7497,Z3611,Z3611⟩⟩,⟨⟨Z811,Z5423,Z811,Z811⟩,⟨(R u102 Z1739 102),(R Z6348 u16 16),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2680,(R Z7075 u16 16),Z2680,Z2680⟩,⟨Z3825,(R Z7673 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R Z5676 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1911,Z6664,Z1911,Z1911⟩,⟨(R u57 Z3033 57),Z7242,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4648 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1360,(R Z5992 u28 28),Z1360,Z1360⟩,⟨Z2204,Z6806,Z2204,Z2204⟩,⟨Z3427,(R Z7417 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4889 u76 76) u115 115),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1590,Z6188,Z1590,Z1590⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z6897,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3647,(R Z7528 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5468 u115 115),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1765,(R Z6384 u104 104),Z1765,Z1765⟩,⟨Z2735,Z7096,Z2735,Z2735⟩,⟨Z3873,(R Z7734 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4418 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z6733 u16 16),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u128 128),Z7288,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4731 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z6042 u16 16),Z1391,Z1391⟩,⟨(R u48 Z2253 48),(R Z6834 u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3500,(R (R Z7446 u16 16) u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z647 u78 78),Z5233,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1638,Z6252,Z1638,Z1638⟩,⟨Z2573,(R (R Z6936 u16 16) u28 28),Z2573,Z2573⟩,⟨Z3713,Z7572,Z3713,Z3713⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5505 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,Z6448,Z1819,Z1819⟩,⟨Z2837,(R Z7130 u28 28),Z2837,Z2837⟩,⟨(R Z3992 u76 76),(R Z7753 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4506,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨Z3317,(R Z7354 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4814 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z6100,Z1475,Z1475⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6858 u104 104),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3563,(R Z7471 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z733 71),(R Z5281 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1680,(R Z6308 u16 16),Z1680,Z1680⟩,⟨(R Z2612 u118 118),Z7040,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3776,Z7608,Z3776,Z3776⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1835,Z6518,Z1835,Z1835⟩,⟨(R u57 Z2941 57),(R Z7165 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4030 u76 76) u115 115),(R Z7803 u104 104),(R (R Z4030 u76 76) u115 115),(R (R Z4030 u76 76) u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4043 u76 76),Z7813,(R u1 Z6 1)⟩,⟨Z1044,(R Z5572 u115 115),Z1044,Z1044⟩,⟨Z1846,(R Z6536 u28 28),Z1846,Z1846⟩,⟨(R u57 Z2946 57),Z7175,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z194,(R Z4556 u107 107),Z194,Z194⟩,⟨Z1210,(R Z5828 u115 115),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z4824 u76 76),Z440,Z440⟩,⟨Z1484,(R Z6111 u16 16),Z1484,Z1484⟩,⟨(R Z2316 u46 46),(R Z6864 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3570,(R Z7478 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z5299,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z6322 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z7047,Z2630,Z2630⟩,⟨Z3784,(R Z7618 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5638 u115 115),Z1076,Z1076⟩,⟨Z1888,Z6596,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z7210 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4614 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1280 121),Z5964,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,(R Z6787 u16 16),Z2175,Z2175⟩,⟨Z3378,(R Z7403 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z497,(R Z4866 u76 76),Z497,Z497⟩,⟨Z1564,(R Z6152 u104 104),Z1564,Z1564⟩,⟨Z2412,(R Z6886 u16 16),Z2412,Z2412⟩,⟨Z3617,(R Z7512 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),Z5431,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6358,Z1746,Z1746⟩,⟨(R u120 Z2703 120),(R Z7080 u16 16),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3841,(R Z7695 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,(R Z5693 u115 115),Z1113,Z1113⟩,⟨(R u102 Z1959 102),(R Z6684 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7254 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4696 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6008,Z1373,Z1373⟩,⟨Z2242,(R Z6813 u104 104),Z2242,Z2242⟩,⟨Z3437,(R Z7427 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z4899 u76 76),Z561,Z561⟩,⟨(R Z1603 u127 127),Z6204,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z7547 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z909,(R Z5477 u107 107),Z909,Z909⟩,⟨Z1779,Z6406,Z1779,Z1779⟩,⟨Z2761,(R Z7102 u104 104),Z2761,Z2761⟩,⟨Z3878,(R Z7741 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4431,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6739,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7300 u16 16),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4779 u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6056,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2258,(R Z6842 u28 28),Z2258,Z2258⟩,⟨Z3515,(R (R Z7451 u16 16) u28 28),Z3515,Z3515⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z5248,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1649,Z6268,Z1649,Z1649⟩,⟨(R Z2584 u58 58),(R Z6972 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z971 20),Z5522,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1824,Z6472,Z1824,Z1824⟩,⟨(R u120 Z2855 120),(R Z7135 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4004 u76 76),(R (R Z7760 u28 28) u104 104),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,(R Z7824 u104 104),(R u1 Z16 1)⟩,⟨Z1051,(R (R Z5583 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1853,(R (R Z6550 u28 28) u104 104),Z1853,Z1853⟩,⟨(R u121 Z2950 121),(R Z7189 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4570 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5837 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),Z6766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z453 14),(R Z4834 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1495,Z6116,Z1495,Z1495⟩,⟨Z2332,Z6868,Z2332,Z2332⟩,⟨Z3589,(R Z7484 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),Z5308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z6330 u16 16) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z7068 u16 16),Z2637,Z2637⟩,⟨Z3801,Z7622,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4336 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,(R (R Z5649 u63 63) u127 127),Z1086,Z1086⟩,⟨Z1897,Z6628,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7221,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5976,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2186,(R Z6791 u16 16),Z2186,Z2186⟩,⟨Z3385,(R Z7407 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4872 u76 76) u107 107),Z514,Z514⟩,⟨(R Z1578 u63 63),Z6168,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6890,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3627,(R Z7517 u104 104),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5442 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z6364 u28 28),Z1752,Z1752⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z7085 u28 28),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3860,Z7708,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R Z5700 u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6704,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3105,Z7279,Z3105,Z3105⟩⟩,⟨⟨Z334,(R (R (R Z4708 u63 63) u115 115) u127 127),Z334,Z334⟩,⟨Z1379,Z6020,Z1379,Z1379⟩,⟨Z2246,Z6817,Z2246,Z2246⟩,⟨Z3446,(R Z7437 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7555,Z3690,Z3690⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5486,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1791,(R Z6412 u28 28),Z1791,Z1791⟩,⟨(R Z2769 u118 118),Z7112,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3927,(R Z7745 u28 28),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4464,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5785 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z6743 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7311,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4799 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6068,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z6846 u28 28),Z2262,Z2262⟩,⟨Z3522,(R Z7461 u16 16),Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R Z5257 u63 63) u127 127),Z705,Z705⟩,⟨(R Z1657 u128 128),Z6284,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2590,(R Z6997 u28 28),Z2590,Z2590⟩,⟨Z3754,(R (R Z7592 u28 28) u104 104),Z3754,Z3754⟩⟩,⟨⟨(R u20 Z977 20),Z5545,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1828,Z6492,Z1828,Z1828⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7153 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7766 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4220 u107 107),Z7830,(R u65 Z20 65)⟩,⟨Z1058,Z5596,Z1058,Z1058⟩,⟨Z1860,(R Z6560 u28 28),Z1860,Z1860⟩,⟨(R u121 Z2954 121),(R Z7198 u16 16),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4586 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z5859 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6773,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,Z7386,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z460 26),(R Z4843 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1499,Z6128,Z1499,Z1499⟩,⟨Z2345,(R Z6874 u104 104),Z2345,Z2345⟩,⟨Z3608,(R Z7491 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5419,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1734 u38 38),(R Z6338 u16 16),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2674,(R (R Z7072 u16 16) u28 28),Z2674,Z2674⟩,⟨Z3818,Z7637,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4350 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5668,Z1095,Z1095⟩,⟨(R u102 Z1902 102),Z6644,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3021 57),Z7225,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4645 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1353,Z5986,Z1353,Z1353⟩,⟨Z2196,(R Z6801 u104 104),Z2196,Z2196⟩,⟨Z3422,(R Z7412 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R Z540 u76 76),(R Z4879 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1582,Z6178,Z1582,Z1582⟩,⟨(R u48 Z2459 48),Z6894,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3642,(R Z7525 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z859,Z5452,Z859,Z859⟩,⟨(R u102 Z1757 102),Z6376,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2729,Z7091,Z2729,Z2729⟩,⟨Z3864,Z7721,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5755 u107 107),Z1129,Z1129⟩,⟨Z1977,(R Z6716 u16 16),Z1977,Z1977⟩,⟨(R Z3118 u128 128),(R Z7284 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4719 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,⟨Z2250,(R Z6829 u28 28),Z2250,Z2250⟩,⟨Z3455,(R Z7442 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z641,(R (R Z5221 u63 63) u127 127),Z641,Z641⟩,⟨Z1634,Z6240,Z1634,Z1634⟩,⟨(R Z2556 u115 115),(R Z6933 u16 16),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3707,Z7561,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5498 u63 63) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z6432 u104 104),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u62 Z2790 62),Z7124,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3983 u76 76),(R Z7750 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4490,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1169 71),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z6749 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z7333 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4808 u76 76) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z6084 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6854,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3534,(R Z7466 u16 16),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5276 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6298 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),Z7026,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u20 Z986 20),(R Z5551 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1832,Z6510,Z1832,Z1832⟩,⟨(R u57 Z2938 57),Z7160,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4020 u76 76),(R Z7798 u104 104),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4315,(R Z7846 u104 104),(R u65 Z24 65)⟩,⟨Z1072,(R (R Z5616 u63 63) u127 127),Z1072,Z1072⟩,⟨(R Z1867 u104 104),Z6576,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2958 121),Z7203,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4592 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1274 121),Z5954,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z6780 u16 16),Z2164,Z2164⟩,⟨Z3359,(R Z7399 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4860 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6136,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6879,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3612,Z7501,Z3612,Z3612⟩⟩,⟨⟨(R u1 Z814 1),(R Z5426 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z6350,Z1740,Z1740⟩,⟨(R u20 Z2681 20),(R Z7076 u16 16),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3830,Z7674,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4366 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5678 u107 107),Z1103,Z1103⟩,⟨Z1914,Z6668,Z1914,Z1914⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5996,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z6808 u28 28),Z2207,Z2207⟩,⟨Z3428,(R (R Z7418 u16 16) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z545 u107 107),(R Z4890 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1591,Z6192,Z1591,Z1591⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,⟨Z3649,(R Z7529 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z877 20),Z5469,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1766,Z6390,Z1766,Z1766⟩,⟨Z2740,(R Z7097 u28 28),Z2740,Z2740⟩,⟨Z3874,(R Z7735 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4419 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1139 7),Z5762,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6734,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3124,(R Z7293 u16 16),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4732 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z6044 u16 16),Z1392,Z1392⟩,⟨(R u48 Z2254 48),Z6835,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3501,(R (R Z7447 u16 16) u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5234 u63 63) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1640,(R Z6254 u28 28),Z1640,Z1640⟩,⟨Z2576,(R Z6939 u16 16),Z2576,Z2576⟩,⟨Z3715,(R Z7578 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R Z5508 u63 63) u127 127),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1820,Z6452,Z1820,Z1820⟩,⟨Z2838,(R Z7131 u28 28),Z2838,Z2838⟩,⟨(R Z3995 u76 76),(R (R Z7754 u28 28) u104 104),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4508,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z6754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7355 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R Z4816 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z6103,Z1476,Z1476⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,⟨Z3564,(R Z7472 u16 16),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z736 71),(R Z5283 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R (R Z6310 u16 16) u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7041,Z2619,Z2619⟩,⟨Z3778,Z7612,Z3778,Z3778⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5560,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1836,Z6520,Z1836,Z1836⟩,⟨(R u57 Z2942 57),(R Z7166 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4032 u76 76) u115 115),Z7806,(R (R Z4032 u76 76) u115 115),(R (R Z4032 u76 76) u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4046 u63 63) u76 76) u127 127),Z7815,(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5576 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1847,(R Z6540 u28 28),Z1847,Z1847⟩,⟨(R u57 Z2947 57),(R Z7178 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4566,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5830 u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7371,Z3326,Z3326⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1485,(R Z6112 u16 16),Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z6865,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3572,(R (R Z7479 u16 16) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z6324 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7048 u104 104),Z2632,Z2632⟩,⟨Z3786,Z7619,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4330,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z5639,Z1077,Z1077⟩,⟨(R Z1893 u38 38),Z6600,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),Z7212,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4615 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1282 u90 90),Z5968,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,(R (R Z6788 u16 16) u104 104),Z2177,Z2177⟩,⟨Z3380,(R Z7404 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z499,(R (R (R Z4867 u63 63) u76 76) u127 127),Z499,Z499⟩,⟨Z1565,Z6154,Z1565,Z1565⟩,⟨(R Z2427 u63 63),Z6887,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3618,Z7513,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z843 65),Z5433,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),Z6360,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2704 120),(R Z7081 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3854,Z7699,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4388 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5694,Z1114,Z1114⟩,⟨(R u102 Z1968 102),(R Z6688 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7267 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4704 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z6012 u104 104),Z1374,Z1374⟩,⟨(R u48 Z2243 48),Z6814,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3439,(R Z7428 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4900 u63 63) u76 76) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1604 u127 127),Z6208,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2524 57),Z6919,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,Z7548,Z3665,Z3665⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5479 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,Z6408,Z1787,Z1787⟩,⟨Z2764,Z7103,Z2764,Z2764⟩,⟨Z3879,(R Z7742 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5781 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6740,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7301 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4780 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6060,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2259 48),(R (R Z6843 u28 28) u104 104),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3517,(R (R Z7452 u16 16) u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5249 u107 107),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1654 u128 128),Z6272,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2585 u58 58),Z6976,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3737,(R Z7589 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z973 20),Z5524,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1825,(R Z6476 u104 104),Z1825,Z1825⟩,⟨(R (R Z2877 u115 115) u127 127),Z7139,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4010 u76 76),(R (R Z7761 u28 28) u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R Z7825 u104 104),(R u1 Z17 1)⟩,⟨Z1053,(R (R Z5586 u63 63) u127 127),Z1053,Z1053⟩,⟨Z1854,(R (R Z6552 u28 28) u104 104),Z1854,Z1854⟩,⟨(R u121 Z2951 121),(R (R Z7192 u16 16) u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4572 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5855 u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2131 u107 107),(R Z6769 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3337,(R Z7383 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1496,Z6118,Z1496,Z1496⟩,⟨Z2336,(R Z6869 u104 104),Z2336,Z2336⟩,⟨Z3591,(R Z7486 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5309 u63 63) u127 127),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1706,(R (R Z6332 u16 16) u104 104),Z1706,Z1706⟩,⟨Z2666,(R Z7069 u16 16),Z2666,Z2666⟩,⟨Z3806,(R Z7623 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5652 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u102 Z1898 102),Z6632,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7222 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4636,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5978,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z6796 u28 28),Z2187,Z2187⟩,⟨Z3386,(R Z7408 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R Z4874 u76 76) u107 107),Z515,Z515⟩,⟨(R Z1579 u63 63),Z6172,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6891 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3632,Z7518,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),Z5444,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z6366,Z1754,Z1754⟩,⟨Z2719,Z7086,Z2719,Z2719⟩,⟨Z3861,Z7712,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5701 u63 63) u115 115) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6708,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3106,Z7280,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),Z4716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z6024,Z1384,Z1384⟩,⟨(R u48 Z2247 48),Z6822,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3451,(R Z7438 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z609 14),Z5212,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6228,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7556,Z3691,Z3691⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5487 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1813 u107 107),Z6416,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u118 118),(R Z7118 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3951,(R Z7746 u28 28),Z3951,Z3951⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4466 u63 63) u127 127),Z141,Z141⟩,⟨(R u71 Z1163 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6744,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z7314,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4803 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨Z2282,(R Z6847 u28 28),Z2282,Z2282⟩,⟨Z3524,(R (R Z7463 u16 16) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5268 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),Z6288,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,Z7003,Z2596,Z2596⟩,⟨Z3756,(R Z7593 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z980 20),Z5547,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1829,(R Z6496 u28 28),Z1829,Z1829⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7154,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7768 u28 28),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R Z7835 u104 104),(R u65 Z21 65)⟩,⟨Z1064,(R (R Z5597 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1864,(R Z6562 u28 28),Z1864,Z1864⟩,⟨(R u121 Z2955 121),(R Z7199 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4587 u63 63) u127 127),Z247,Z247⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5862 u63 63) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6774 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,Z7387,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4847 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1530 126),(R Z6130 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2346,(R Z6875 u104 104),Z2346,Z2346⟩,⟨Z3609,Z7494,Z3609,Z3609⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5421,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1735 u38 38),(R Z6340 u16 16),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2675 20),(R Z7073 u16 16),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3823,(R Z7646 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4352 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1097 u30 30),Z5670,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1903 102),Z6652,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3022 57),(R Z7228 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4646 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨Z2198,Z6802,Z2198,Z2198⟩,⟨Z3424,(R (R Z7413 u16 16) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4881 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1584,Z6180,Z1584,Z1584⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6895,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3644,(R (R Z7526 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z5453 u63 63) u127 127),Z864,Z864⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨Z2731,Z7092,Z2731,Z2731⟩,⟨Z3866,Z7727,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5757 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u128 128),(R Z7285 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4720 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z6034,Z1389,Z1389⟩,⟨Z2251,Z6832,Z2251,Z2251⟩,⟨Z3456,(R (R Z7444 u16 16) u28 28),Z3456,Z3456⟩⟩,⟨⟨Z644,Z5225,Z644,Z644⟩,⟨Z1635,Z6244,Z1635,Z1635⟩,⟨Z2560,(R Z6934 u16 16),Z2560,Z2560⟩,⟨Z3708,Z7565,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5502 u63 63) u115 115) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6434,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7126,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨(R Z3984 u76 76),(R Z7751 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4494 u115 115),Z163,Z163⟩,⟨(R u71 Z1171 71),(R Z5805 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u104 104),Z6750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3209 126),Z7337,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4809 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z6090,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6856,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3546,(R (R Z7469 u16 16) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z5279 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z6300 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z7037,Z2610,Z2610⟩,⟨Z3762,Z7599,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z989 20),(R Z5553 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1833,Z6512,Z1833,Z1833⟩,⟨(R u57 Z2939 57),Z7162,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4026 u76 76),Z7799,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4316,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1073,(R Z5623 u107 107),Z1073,Z1073⟩,⟨(R Z1869 u104 104),Z6580,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2959 121),Z7204,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4600 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1276 121),Z5956,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z6782 u16 16),Z2166,Z2166⟩,⟨Z3372,(R Z7400 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4862 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,Z6144,Z1553,Z1553⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6881,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3613,(R Z7502 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),Z5427,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z6352,Z1741,Z1741⟩,⟨(R u20 Z2682 20),(R (R Z7077 u16 16) u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3833,Z7676,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4374,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1104,Z1104⟩,⟨Z1923,Z6672,Z1923,Z1923⟩,⟨(R u121 Z3048 121),Z7246,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4690 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z6000,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2208,Z6809,Z2208,Z2208⟩,⟨Z3430,(R Z7419 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4892 u76 76),Z548,Z548⟩,⟨Z1600,(R Z6194 u28 28),Z1600,Z1600⟩,⟨(R u57 Z2509 57),Z6899,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7530 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5471,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1767,Z6392,Z1767,Z1767⟩,⟨Z2744,Z7099,Z2744,Z2744⟩,⟨Z3875,(R Z7737 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4420 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7294 u16 16),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4769 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z6048,Z1393,Z1393⟩,⟨(R u48 Z2255 48),(R Z6839 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3503,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u78 78),Z5241,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1643,(R Z6256 u28 28),Z1643,Z1643⟩,⟨Z2579,(R Z6940 u16 16),Z2579,Z2579⟩,⟨Z3716,Z7581,Z3716,Z3716⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5509,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1821,(R Z6456 u28 28),Z1821,Z1821⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z7132 u28 28) u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R Z3996 u76 76),(R Z7757 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4510 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7356 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4818 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,Z6104,Z1478,Z1478⟩,⟨Z2308,Z6860,Z2308,Z2308⟩,⟨Z3566,(R (R Z7474 u16 16) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z6312 u16 16) u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7043 u28 28),Z2620,Z2620⟩,⟨Z3780,(R Z7613 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z1023,Z5562,Z1023,Z1023⟩,⟨Z1837,Z6524,Z1837,Z1837⟩,⟨(R u57 Z2943 57),Z7167,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4035 u76 76),(R Z7808 u104 104),(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31250 ok31250)
