import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128651921014824) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1035922479140782124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 747678904554258440) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 7969741119849947774998) (lf 1007723) (lf 1007723))) (node (node (lf 1155211) (lf 1144030862913814612) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 17046683720) (lf 7449600047) (lf 7449600047)) (node (lf 12765696388745191309338) (lf 12348424200) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3178785) (lf 828755800662294560) (lf 3178785) (lf 3178785))) (node (node (lf 10182728842672787832836) (lf 116554004594712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 139646433148986) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7674539165976971395084) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7674737338654227218470) (lf 3490125) (lf 3490125))) (node (node (lf 121506840682637) (lf 94563771711528) (lf 121506840682637) (lf 121506840682637)) (node (lf 47833655337027) (lf 9371999957110039068772) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203773485231) (lf 6272631656766815633428) (lf 140203773485231) (lf 140203773485231)) (lf 3359103))) (node (node (node (lf 1204359) (lf 475147) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 1035922479141011500) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14698586323) (lf 101165136265224) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884832141374) (lf 7453367393773962166294) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 385055) (lf 954848888546885656) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (node (lf 761885) (lf 936853181466918920) (lf 761885) (lf 761885)) (node (lf 3457321) (lf 6272640672762163413028) (lf 3457321) (lf 3457321))) (node (node (lf 84023517438318590189256710) (lf 94568469331996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139650863194294) (lf 9150539929242110165056) (lf 139650863194294) (lf 139650863194294)) (node (lf 135805726941383) (lf 7969741114352389636108) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 108863999754288) (lf 3391835) (lf 3391835))) (node (node (lf 35736342732817) (lf 17046683688) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852103) (lf 1103463281961631756) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 7674611227969055965204) (lf 2007267) (lf 2007267)) (lf 1105944))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 119858981978166) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510330671253) (lf 87964151709704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 94562832187416) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712289) (lf 5682263784414951669772) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 972867685371478052) (lf 3359031) (lf 3359031))) (node (node (lf 10330573015638421454868) (lf 8412535038512355262492) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115624272032) (lf 125351037157448) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407411765419) (lf 7305793435686459179020) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 936853188446388286) (lf 3457383) (lf 3457383))) (node (node (lf 6644097059) (lf 128649974579240) (lf 6644097059) (lf 6644097059)) (node (lf 129207314800843) (lf 134702523793446) (lf 129207314800843) (lf 129207314800843)) (node (lf 958549) (lf 7453376399873705295892) (lf 958549) (lf 958549)) (lf 139647305891864))) (node (node (node (lf 1237127) (lf 4832313355) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 12885491776) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 936838887815544840) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 972878684917268506) (lf 3195157) (lf 3195157))) (node (node (lf 5570207763) (lf 17046683672) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 9371981917422762115126) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442819) (lf 6124994649384040972300) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 7969759143044550311974) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1117009263874195540) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291503) (lf 828747003763834900) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375481) (lf 7969876249829001691198) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565667) (lf 105564659515436) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688330010636) (lf 720652908340805640) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16712130791) (lf 7305631311597431685142) (lf 16712130791) (lf 16712130791)) (lf 1116978477548142599)))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 7822284272944942678060) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 855765297221763080) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 891795194289455126) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 128652189450326) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 121510733373595) (lf 114354578391048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293473) (lf 855785095008075808) (lf 3293473) (lf 3293473))) (node (node (lf 117108525670533) (lf 136347495612440) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 1053967664244621370) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400238163494748198) (lf 6272613637970259607564) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375445) (lf 101166478655530) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939732) (lf 1144008871808172072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687883331) (lf 81372115009544) (lf 56630687883331) (lf 56630687883331)) (node (lf 1949904) (lf 7305649324896429572116) (lf 1949904) (lf 1949904)) (lf 3473791))) (node (node (node (lf 1335435) (lf 589835) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 936831191234035720) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443678910) (lf 7969885235038023893014) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1187975) (lf 1035913683047514136) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 128658162139236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810645) (lf 936856480001851400) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 7453232293481722200100) (lf 3244331) (lf 3244331))) (node (node (lf 10134634630) (lf 10469457948) (lf 10134634630) (lf 10134634630)) (node (lf 1581121) (lf 8486484164185122619456) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 7969759128750899150860) (lf 16711999717) (lf 16711999717)) (node (lf 3539291) (lf 891817184522125360) (lf 3539291) (lf 3539291))) (node (node (lf 10625612834976808763408) (lf 1144014369366392872) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535120437257) (lf 1130493676355878932) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 972858889278455828) (lf 2023651) (lf 2023651)) (lf 105562176487448))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 909815090625380360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 828752501724708890) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 1144008871808172056) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 954863182198407222) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564335777) (lf 6272559594774731063308) (lf 14564335777) (lf 14564335777)) (node (lf 3391803) (lf 909828290805055524) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 864776895194464284) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1026940568519524424) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498567338) (lf 8781623033578455236620) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457387) (lf 909834889216999492) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 1144030862041055272) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398212746) (lf 1103500667102363686) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023543) (lf 7969903248337021779988) (lf 2023543) (lf 2023543)) (lf 10469212171))) (node (node (node (lf 40133852209157) (lf 125353654517818) (lf 40133852209157) (lf 40133852209157)) (node (lf 846771849111306380) (lf 125357211287616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972287513) (lf 91262686642184) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 7969903251635556663322) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 105557411708952) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 116553870278714) (lf 16644513974) (lf 16644513974)) (node (lf 13134604257418382426180) (lf 7305586270103599759372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 972868784883105830) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875817996) (lf 1026906483659030556) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6778593349) (lf 9150611997831264501844) (lf 6778593349) (lf 6778593349)) (node (lf 13503584176538181550126) (lf 7674539170375017906196) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473785) (lf 8781623061066245931070) (lf 3473785) (lf 3473785))) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 76969035268104) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 6272631657866327261206) (lf 16577781943) (lf 16577781943)) (lf 94567060045864)))) (node (node (node (node (lf 548883) (lf 94567328825388) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 9150449846254446313516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712335) (lf 936830091722391560) (lf 1712335) (lf 1712335)) (node (lf 1711434936395595868) (lf 882806692101259286) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6346382602072256233604) (lf 1026940568519524363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 14630469718) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410684874907) (lf 107764488110088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7969849211738563002400) (lf 3162407) (lf 3162407))) (node (node (lf 116558232961156) (lf 1144050653250650136) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 1117021358502264890) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577847527) (lf 7305631306099873546252) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 882806693443436586) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 589864) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 134703328296968) (lf 113263053914246) (lf 113263053914246)) (node (lf 974899) (lf 7010510426915794632724) (lf 974899) (lf 974899)) (lf 9328607239))) (node (node (node (lf 1597603) (lf 1106006) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 9150638997438796218412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 747682203089190920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907))) (node (node (lf 1695883) (lf 327704) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 136354877866086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2089179) (lf 936857579513495560) (lf 2089179) (lf 2089179)) (node (lf 3391789) (lf 7305676355290286866468) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346069) (lf 10469687324) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926222913568) (lf 9150639008433912496192) (lf 175926222913568) (lf 175926222913568)) (node (lf 1925227) (lf 972854491231944716) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 972885277557686320) (lf 3391845) (lf 3391845))) (node (node (lf 12953329821) (lf 126450682773544) (lf 12953329821) (lf 12953329821)) (node (lf 12101460469257547055112) (lf 1130491477466808342) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056403) (lf 936849887495585812) (lf 2056403) (lf 2056403)) (lf 9060401176))) (node (node (node (lf 13221666949) (lf 100064886734902) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 14227767354) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426780905495) (lf 747687700647411720) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 828755800259641370) (lf 3293453) (lf 3293453))) (node (node (lf 10805715085) (lf 589848) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 1144014369366540342) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 7969849213937586257956) (lf 3162431) (lf 3162431))) (node (node (lf 120407060603027) (lf 8633941003393546321948) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 1053967664244621384) (lf 13356277955) (lf 13356277955)) (node (lf 893035) (lf 828744804740546580) (lf 893035) (lf 893035)) (node (lf 3309935) (lf 909835988728627270) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 1026940568519524392) (lf 12013887651) (lf 12013887651)) (node (lf 7315480645) (lf 1103490773510832196) (lf 7315480645) (lf 7315480645)) (node (lf 8121147447) (lf 5903651740395191353366) (lf 8121147447) (lf 8121147447)) (lf 85766739034119))) (node (node (node (lf 79791760533807327459983364) (lf 9328836680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 139650862661696) (lf 3288719399) (lf 3288719399)) (node (lf 12691760790363645214744) (lf 909818389160312840) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522841) (lf 7231862355198526914592) (lf 3522841) (lf 3522841))) (node (node (lf 10403111059) (lf 105557948629016) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 136347495497786) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789637) (lf 6051225687487578062860) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 909828290939273254) (lf 3408201) (lf 3408201))) (node (node (lf 103914654638235) (lf 9371981903129110954012) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182341) (lf 1117019159478976598) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943823) (lf 6272613642368306118676) (lf 16040943823) (lf 16040943823)) (node (lf 3219847) (lf 7969930296323065118788) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 909804095508938760) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 7305649325995941199894) (lf 206716307161204) (lf 206716307161204)) (lf 100059182333963)))) (node (node (node (node (lf 1138821) (lf 1144008872681259052) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1144008871808401452) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 720658405899026440) (lf 6107603027) (lf 6107603027)) (node (lf 137455329837244) (lf 972878684648833046) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 774704907278172292) (lf 1117018060974129252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681310224) (lf 16643981398) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 761947) (lf 118759604551688) (lf 761947) (lf 761947)) (node (lf 3309863) (lf 7674737335355692335136) (lf 3309863) (lf 3309863))) (node (node (lf 30238650343447) (lf 85767678656540) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117047) (lf 981890277923422272) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781927) (lf 7969732107153134878732) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 7674737340853250474026) (lf 3490135) (lf 3490135))) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 134704133701640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 765693303735009300) (lf 811059) (lf 811059)) (lf 9060024344))) (node (node (node (lf 1409359877) (lf 14630469643) (lf 1409359877) (lf 1409359877)) (node (lf 129204361715875) (lf 105565330604086) (lf 129204361715875) (lf 129204361715875)) (node (lf 119311307530389) (lf 936833390257324040) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 927837190414745734) (lf 136347495235608) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810641) (lf 972888576092618760) (lf 1810641) (lf 1810641)) (node (lf 3211569) (lf 882795691481890852) (lf 3211569) (lf 3211569))) (node (node (lf 18143619751945) (lf 128653330300956) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171361) (lf 1035944469373550664) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261412394) (lf 936849886958714892) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 972891874627551280) (lf 3539301) (lf 3539301))) (node (node (lf 2617548835) (lf 1144019866924613672) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 1130522264463933472) (lf 6107553867) (lf 6107553867)) (node (lf 1728691) (lf 7305793440084505690132) (lf 1728691) (lf 1728691)) (lf 126452897726488))) (node (node (node (lf 73735) (lf 1026920777309929483) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 15435874362) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 855774093314916360) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 882806692369694746) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 15301640216) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8412697182392592056374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 981870491076804746) (lf 1116978477548503068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624729795) (lf 1144040757645852744) (lf 13624729795) (lf 13624729795)) (node (lf 892973) (lf 6051225691885624573972) (lf 892973) (lf 892973)) (node (lf 3391859) (lf 936859785516154954) (lf 3391859) (lf 3391859))) (node (node (lf 55528357437477) (lf 1117021358502264872) (lf 55528357437477) (lf 55528357437477)) (node (lf 6241787917) (lf 1103500669249847366) (lf 6241787917) (lf 6241787917)) (node (lf 7986798679) (lf 7453178242589612261398) (lf 7986798679) (lf 7986798679)) (lf 85771235803164))) (node (node (node (lf 106507) (lf 139647037456456) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 15301640264) (lf 4228243499) (lf 4228243499)) (node (lf 51133398212635) (lf 93461709930504) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 828753601639006240) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 116553870278680) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1035944469373550650) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7969849215037097885734) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 11543085096) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 8486529214475047567450) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 7305631310497920057364) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 8781623065464292442182) (lf 3441021) (lf 3441021))) (node (node (lf 30239724199971) (lf 94562832302124) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712335) (lf 675621309442588680) (lf 1712335) (lf 1712335)) (node (lf 16712130745) (lf 828753600967917590) (lf 16712130745) (lf 16712130745)) (lf 9060401192))))) (node (node (node (node (node (lf 155653) (lf 128652189450280) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 1053936877918699564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695943) (lf 765693303332175880) (lf 1695943) (lf 1695943)) (node (lf 1007707) (lf 765694403246637078) (lf 1007707) (lf 1007707))) (node (node (lf 1269899) (lf 119856096297046) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 14227783764) (lf 11745452199) (lf 11745452199)) (node (lf 104576584816600607743361050) (lf 107756703318024) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 101165807566880) (lf 3211553) (lf 3211553))) (node (node (lf 83418980732527781374738436) (lf 1117009263874179096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 1026940568519524410) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427854647335) (lf 7969687071156861091852) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 7969885243834116915238) (lf 3178833) (lf 3178833))) (node (node (lf 103914386137229) (lf 1026915279751708712) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 9371999958209550696550) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773452463) (lf 738671705970737172) (lf 140203773452463) (lf 140203773452463)) (lf 3383707))) (node (node (node (lf 1335431) (lf 1138746) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 1116987273641639980) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916739) (lf 882787994900283400) (lf 14295916739) (lf 14295916739)) (node (lf 17114783983) (lf 7674728322658879438870) (lf 17114783983) (lf 17114783983))) (node (node (lf 647199) (lf 85767678558232) (lf 647199) (lf 647199)) (node (lf 100067571941522) (lf 136354072559706) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810651) (lf 972881979022753800) (lf 1810651) (lf 1810651)) (node (lf 3522857) (lf 828753601907441700) (lf 3522857) (lf 3522857))) (node (node (lf 84023517546408279848181766) (lf 774704902646890524) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650863194286) (lf 1116998268757917760) (lf 139650863194286) (lf 139650863194286)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 114361557975088) (lf 3440987) (lf 3440987))) (node (node (lf 87045020344130017658339344) (lf 100059450884136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453641) (lf 1130484879725854732) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 7969759133148945661972) (lf 2007251) (lf 2007251)) (lf 1138712))) (node (node (node (lf 4630618117) (lf 15704580202) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 125356540198966) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002018649834406084) (lf 101165807435784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 94563771711512) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 864791188845625398) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832836817) (lf 5903624713299868942348) (lf 14832836817) (lf 14832836817)) (node (lf 3424567) (lf 855785095276511268) (lf 3424567) (lf 3424567))) (node (node (lf 10330573011789929414664) (lf 85766739279900) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115490054304) (lf 126450683002952) (lf 106115490054304) (lf 106115490054304)) (node (lf 129207851638955) (lf 7674737324360576057356) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 972881985465417790) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 136347495497768) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 101166210834470) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 7674737328758622568468) (lf 2040053) (lf 2040053)) (lf 85770966990876))) (node (node (node (lf 1368199) (lf 9328721978) (lf 1368199) (lf 1368199)) (node (lf 103365704237220) (lf 116561118134336) (lf 103365704237220) (lf 103365704237220)) (node (lf 48934106505241) (lf 972867685371379720) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227925) (lf 7969849208440028119066) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 100059450884120) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 105557948629050) (lf 12886417590) (lf 12886417590)) (node (lf 15772442787) (lf 6272568601973985820684) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 101166210220070) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 8634031075386093895708) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8412697198885266473044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503584176538450182222) (lf 7010456383720266088468) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565637) (lf 11543314476) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285399777292) (lf 738667307118723080) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16712130743) (lf 7674566193072293806102) (lf 16712130743) (lf 16712130743)) (lf 1116978478555529244)))) (node (node (node (node (lf 286731) (lf 94567328596012) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 864785692227010604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465225) (lf 882786895388639240) (lf 5436465225) (lf 5436465225)) (node (lf 2056411) (lf 936831191234248726) (lf 2056411) (lf 2056411))) (node (node (lf 3020136461) (lf 136348502523990) (lf 3020136461) (lf 3020136461)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (node (lf 14698569931) (lf 118753161773064) (lf 14698569931) (lf 14698569931)) (node (lf 3326241) (lf 891813892027105312) (lf 3326241) (lf 3326241))) (node (node (lf 85771907383428) (lf 1144040757645852696) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576148527) (lf 1053968763756265530) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911075) (lf 828750301761896460) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 909820588183650346) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615939724) (lf 12214255656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 134700240912392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007735) (lf 7969732111551181389844) (lf 1007735) (lf 1007735)) (lf 3539327))) (node (node (node (lf 1597579) (lf 1138760) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 9371972904725949218860) (lf 58827831877675) (lf 58827831877675)) (node (lf 981901281160872082) (lf 972859988789870600) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162371) (lf 7674755344256643710998) (lf 3162371) (lf 3162371))) (node (node (lf 1433745) (lf 1053928081825431576) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 972885277557686280) (lf 1810589) (lf 1810589)) (node (lf 3260715) (lf 7969741127546529169444) (lf 3260715) (lf 3260715))) (node (node (lf 12215050374) (lf 105563585773596) (lf 12215050374) (lf 12215050374)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040039) (lf 101164465389580) (lf 2040039) (lf 2040039)) (node (lf 3318163) (lf 972881979022753840) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976674545680) (lf 105557411708968) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 48933166948361) (lf 1103490770289606676) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635)) (lf 9060286488))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 139650191573046) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 936836688792256520) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 7305649328194964455450) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 12214255640) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 981884780365283382) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960776274080) (lf 666609713886167052) (lf 120960776274080) (lf 120960776274080)) (node (lf 3440955) (lf 936849888569327652) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 1053962166686400584) (lf 5033746499) (lf 5033746499)) (node (lf 1126029114627145898) (lf 5682272796012252938260) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3162479) (lf 936856486981271620) (lf 3162479) (lf 3162479))) (node (node (lf 11476983971) (lf 119852807929896) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 134703462531120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523817079) (lf 7969930269934786052116) (lf 8523817079) (lf 8523817079)) (lf 10470121500))) (node (node (node (lf 40133852274697) (lf 126453166161978) (lf 40133852274697) (lf 40133852274697)) (node (lf 103365704188044) (lf 126456722931776) (lf 103365704188044) (lf 103365704188044)) (node (lf 66526426865689) (lf 101166210138120) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 6125057710773940551712) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 116553870163992) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 5771952186) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426148) (lf 7453160222693544607756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743))) (node (node (lf 10478164980977407000588) (lf 1116978477548617756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 9150639019429028773972) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361574202983892762670) (lf 7969687075554907602964) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506553) (lf 7453376426261984362564) (lf 3506553) (lf 3506553))) (node (node (lf 125355399856260) (lf 125355869110316) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 101164465094664) (lf 5436465223) (lf 5436465223)) (node (lf 1144050661371723958) (lf 738672805482364950) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 94567328481320)))) (node (node (node (node (lf 548899) (lf 1026915282369413164) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 954857684640268332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712273) (lf 972858889278226440) (lf 1712273) (lf 1712273)) (node (lf 2056381) (lf 891813891356016662) (lf 2056381) (lf 2056381))) (node (node (lf 702640716170477700) (lf 1053962168901124186) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91880723694654925561987088) (lf 15301640278) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224362949183415074970) (lf 108863999754248) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 7305793446681575456800) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 1144050653250650170) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16040911047) (lf 7674566187574735667212) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 891813892698193962) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 14227767336) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 108859503460360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 7305658332095684329492) (lf 1007715) (lf 1007715)) (lf 9060401163))) (node (node (node (lf 7158066364012550996100) (lf 704523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 9371999926323713490988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 101165404733448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 3892641816) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 139653412798566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2089167) (lf 972886377069330440) (lf 2089167) (lf 2089167)) (node (lf 3457325) (lf 7969759141945038684196) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768329) (lf 119857237147676) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691421881) (lf 116554004594760) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 882806691430170636) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 936857579513495600) (lf 3424613) (lf 3424613))) (node (node (lf 12953329809) (lf 136347495383080) (lf 12953329809) (lf 12953329809)) (node (lf 12101460473106039095304) (lf 1103490770423824406) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056371) (lf 972878684514615316) (lf 2056371) (lf 2056371)) (lf 9328836632))) (node (node (node (lf 13221798021) (lf 954863185889493046) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 704570) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104419557713788998) (lf 765702099425329160) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 101165404913690) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 14227767320) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 1026920777310191670) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7305793448880598712356) (lf 3244351) (lf 3244351))) (node (node (lf 85772310036618) (lf 9371810766343270563868) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624713411) (lf 1117018059967332424) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 7305586274501646270484) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 936857586492899398) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 1117012562409111592) (lf 15235113123) (lf 15235113123)) (node (lf 5033730061) (lf 1103496271069052996) (lf 5033730061) (lf 5033730061)) (node (lf 8523800679) (lf 828747003898052630) (lf 8523800679) (lf 8523800679)) (lf 85771235688476))) (node (node (node (lf 79791760605864921497911300) (lf 119856096297032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 14227767368) (lf 4228259887) (lf 4228259887)) (node (lf 16711885013) (lf 936839987327189000) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 7305649331493499338784) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 105558888153112) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 139646433034298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789605) (lf 6125012663782550487052) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 936849888703545382) (lf 3457353) (lf 3457353))) (node (node (lf 121506840682651) (lf 9150638988642703196188) (lf 121506840682651) (lf 121506840682651)) (node (lf 125358554259650) (lf 1144040757645852758) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943791) (lf 828750302298767380) (lf 16040943791) (lf 16040943791)) (node (lf 3375485) (lf 7969903275824812474438) (lf 3375485) (lf 3375485))) (node (node (lf 56627600613411) (lf 139649520484396) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 936825693675814920) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 7674584207470803320854) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9060171816)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 954857684774584364) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 738672804676943880) (lf 5704933395) (lf 5704933395)) (node (lf 2089087) (lf 7305766419586253045782) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 1144042957541720170) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 17046683734) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 130854232637448) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 7969885240535582031904) (lf 3326247) (lf 3326247))) (node (node (lf 47830836387863) (lf 1035913683047612444) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117039) (lf 1116998268757803072) (lf 140200686117039) (lf 140200686117039)) (node (lf 15503777959) (lf 8781388846397831544844) (lf 15503777959) (lf 15503777959)) (node (lf 3178841) (lf 7969885246033140170794) (lf 3178841) (lf 3178841))) (node (node (lf 1318945) (lf 15435874344) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 134704670638088) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 828755799856988180) (lf 679987) (lf 679987)) (lf 9328459800))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 12214403126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 117112149942421) (lf 972862187813158920) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 139646432772120) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 100060390441014) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810593) (lf 972891874627551240) (lf 1810593) (lf 1810593)) (node (lf 3244337) (lf 891802890870849572) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233365) (lf 136349911810076) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115624304824) (lf 1053958868151468104) (lf 106115624304824) (lf 106115624304824)) (node (lf 109412288167125515646877738) (lf 972878683977744396) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 1071975465952673840) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 116553870278696) (lf 2885984291) (lf 2885984291)) (node (lf 6107521091) (lf 138001058660388) (lf 6107521091) (lf 6107521091)) (node (lf 9224480056518695862450) (lf 7453367392674450538516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 128652189450264))) (node (node (node (lf 188423) (lf 1026920779927552054) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 15704342586) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 882795691481792520) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 15435874328) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9150566945342316298294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 8781316788803793485836) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7969930278730879074340) (lf 3375425) (lf 3375425))) (node (node (lf 119857170497674) (lf 1144000075715379228) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161600707) (lf 1117021358502264904) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 972888582535184458) (lf 3424627) (lf 3424627))) (node (node (lf 10773096719422698307588) (lf 1144050653250650152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315529741) (lf 666609712007053320) (lf 7315529741) (lf 7315529741)) (node (lf 7986798647) (lf 7969687076654419230742) (lf 7986798647) (lf 7986798647)) (lf 981870490002604060))) (node (node (node (lf 221195) (lf 981901276328181844) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 15435874376) (lf 7449468971) (lf 7449468971)) (node (lf 50033349713947) (lf 101166478606344) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7305658338692754096160) (lf 3293467) (lf 3293467))) (node (node (lf 7748434236364146507923) (lf 5771952152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 1117009263874179130) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365639) (lf 7010456379322219577356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342667) (lf 7305793449980110340134) (lf 3342667) (lf 3342667))) (node (node (lf 88521223348365) (lf 864785690750451752) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 8634103167064992415834) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718415) (lf 7674566191972782178324) (lf 17114718415) (lf 17114718415)) (lf 3473789)) (node (node (lf 88858040197222780681601030) (lf 954857684640153644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 693635708220506120) (lf 16040730831) (lf 16040730831)) (node (lf 16711884985) (lf 7231871356900223533078) (lf 16711884985) (lf 16711884985)) (lf 119855827861544))))) (node (node (node (node (node (lf 286725) (lf 136348502523944) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 1116987273641410604) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714439) (lf 81367081844744) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 828755799991205910) (lf 1007675) (lf 1007675))) (node (node (lf 1400971) (lf 126452897726550) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (node (lf 14832853195) (lf 108856349163528) (lf 14832853195) (lf 14832853195)) (node (lf 3244321) (lf 891800691847594016) (lf 3244321) (lf 3244321))) (node (node (lf 10182981046451145187332) (lf 119852807929880) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 69823350956091) (lf 1035947767908483130) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219142) (lf 6051252709085342334988) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 7969930279830390702118) (lf 3244369) (lf 3244369))) (node (node (lf 6936696433977169445004) (lf 1053936877918584872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630151028807) (lf 9372063008604333998182) (lf 56630151028807) (lf 56630151028807)) (node (lf 9372022478413690945710) (lf 828752501322055700) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408255))) (node (node (node (lf 1597575) (lf 12885426187) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1144008871808516140) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 891795194289242120) (lf 14295916691) (lf 14295916691)) (node (lf 17114783935) (lf 7969876227838769135638) (lf 17114783935) (lf 17114783935))) (node (node (lf 81605370723245044590002182) (lf 981870486713761816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 891820483057057800) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 7010510435711887654948) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279781031942) (lf 9371720694350722990108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287656622) (lf 1144019866924793920) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9076870067985174806694) (lf 7305676342096147333132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 118759604551728) (lf 3473755) (lf 3473755))) (node (node (lf 10625473221738958618640) (lf 864791188308672552) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933166964745) (lf 76973666074636) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 101165002260500) (lf 2007219) (lf 2007219)) (lf 100064618266648))) (node (node (node (lf 2483200005) (lf 15704612970) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 882793492458504200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 6272631660065350516762) (lf 3260681) (lf 3260681))) (node (node (lf 2214731785) (lf 1035922479140667416) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 864791189785149494) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832836769) (lf 6051198665889813790732) (lf 14832836769) (lf 14832836769)) (node (lf 3522871) (lf 882806693040783396) (lf 3522871) (lf 3522871))) (node (node (lf 10330573015638421438472) (lf 954848888547131420) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1597507) (lf 128649974693960) (lf 1597507) (lf 1597507)) (node (lf 1126030764498763978) (lf 7969885229540465754124) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391851) (lf 1071961177267748926) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 139646433034280) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 138001058676774) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 7969885233938512265236) (lf 2007269) (lf 2007269)) (lf 85771235426332))) (node (node (node (lf 1630343) (lf 119856096297018) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 12885606464) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426882073) (lf 1071946878649925640) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391))) (node (node (lf 3422740499) (lf 864791188308672536) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261814) (lf 105558888153146) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 675616913140924428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 891803990382477350) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 7231817312605183361044) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424633) (lf 7969885257028256448574) (lf 3424633) (lf 3424633))) (node (node (lf 94569074278532) (lf 116559775957036) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285802430476) (lf 747674506507681800) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975)) (lf 1144000076319801372)))) (node (node (node (node (lf 548875) (lf 94567328710700) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 8486367059599694495788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416017) (lf 891794094777597960) (lf 5436416017) (lf 5436416017)) (node (lf 1007725) (lf 972859988790083606) (lf 1007725) (lf 1007725))) (node (node (lf 80999653353768227677749252) (lf 139647037456470) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (node (lf 14698569883) (lf 130849266073608) (lf 14698569883) (lf 14698569883)) (node (lf 3195173) (lf 936849888300892192) (lf 3195173) (lf 3195173))) (node (node (lf 954848892909928580) (lf 1117021358502264856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 1117019159478976570) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007367) (lf 7010483400919983849484) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 972870983906361386) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 475176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 137998775795720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 747678905225494548) (lf 974947) (lf 974947)) (lf 9059893259))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1071939182068416520) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7969903249436533407766) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 1116978477548142616) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 139653278580836) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 1071964470836232200) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 828755800930730020) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768341) (lf 10469572636) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 8634112159970596012096) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 891789696731316236) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 891820483057057840) (lf 3514795) (lf 3514795))) (node (node (lf 106113677893777) (lf 116553870164008) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852041) (lf 936830094205911060) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603)) (lf 9328721944))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 12885426234) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106488855) (lf 972865486348091400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 5436088337) (lf 475160) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1026920777310076982) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 972878685588357156) (lf 3506491) (lf 3506491))) (node (node (lf 85232590831888008332066826) (lf 864776896133988380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 1117012562409111624) (lf 5570617411) (lf 5570617411)) (node (lf 9224444022773874507946) (lf 5903633724897170210836) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3244399) (lf 972885284000301124) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 136347495612456) (lf 12013854883) (lf 12013854883)) (node (lf 5436432453) (lf 134704670638128) (lf 5436432453) (lf 5436432453)) (node (lf 8121147495) (lf 8781587009179482718228) (lf 8121147495) (lf 8121147495)) (lf 819740903416971292))) (node (node (node (lf 40134926082057) (lf 128652189450298) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 882796790993436680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 738678303040503840) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 136347495383064) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 119852807815226) (lf 16644571321) (lf 16644571321)) (node (lf 13134604253569890156580) (lf 7674521151578461880332) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 1144000075715493916) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778691653) (lf 9371999948313946046548) (lf 6778691653) (lf 6778691653)) (node (lf 16040943847) (lf 6051252713483388846100) (lf 16040943847) (lf 16040943847)) (node (lf 3539321) (lf 7674737355146901635140) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 882782497342062600) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 828752501456273430) (lf 2039929) (lf 2039929)) (lf 327691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922481624170540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 94563771940908) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1071938082556772360) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 909828289865531414) (lf 2007229) (lf 2007229))) (node (node (lf 774698310208405636) (lf 1144034161448697946) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 15435874390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810525) (lf 111063023042568) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 7674728328156437577760) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747780) (lf 85766739132444) (lf 116558702747780) (lf 116558702747780)) (node (lf 96114251522628260181950494) (lf 954868679756546112) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911015) (lf 7969714092754625363980) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 972878685991010346) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 704552) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 134703462531080) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007699) (lf 7674593213570546450452) (lf 1007699) (lf 1007699)) (lf 85770966892568))) (node (node (node (lf 1089541) (lf 1138774) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 9372062976718496792620) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400518164) (lf 855768595756695560) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 4832165912) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 136355146301546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17047437518) (lf 1071965570347876360) (lf 17047437518) (lf 17047437518)) (node (lf 3522861) (lf 101166076002340) (lf 3522861) (lf 3522861))) (node (node (lf 48930482233367) (lf 125354795368476) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691421857) (lf 981901273039798344) (lf 106115691421857) (lf 106115691421857)) (node (lf 109412288176133265261609034) (lf 891813890684928012) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 972886377069330480) (lf 3457381) (lf 3457381))) (node (node (lf 105563922071696) (lf 139646432919592) (lf 105563922071696) (lf 105563922071696)) (node (lf 12101460473106039078920) (lf 1130522263792844822) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795)) (lf 119856096296984))) (node (node (node (lf 882795696851353733) (lf 100064886964278) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11068532859376786292748) (lf 14630469690) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419557713788950) (lf 90163174998024) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211535) (lf 891797393312710682) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 704536) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 1116992771199778870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772459235) (lf 7453151215494289850380) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 7969876235535350530084) (lf 3277119) (lf 3277119))) (node (node (lf 981870491076804746) (lf 85767678918684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 1053968763756265544) (lf 14161584323) (lf 14161584323)) (node (lf 893029) (lf 7674521155976508391444) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 1144034160575987752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6241738765) (lf 1103500669115629636) (lf 6241738765) (lf 6241738765)) (node (lf 8523800663) (lf 7010456384819777716246) (lf 8523800663) (lf 8523800663)) (lf 954848892238331932))) (node (node (node (lf 79791760605869320014209030) (lf 128652189450312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449485359) (lf 704584) (lf 7449485359) (lf 7449485359)) (node (lf 16644776148) (lf 972868784883023880) (lf 16644776148) (lf 16644776148)) (node (lf 3195163) (lf 7969732118148251156512) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 1035933474257109016) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 116554004594746) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369543845) (lf 6272586616372495335436) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 972878685722574886) (lf 3490121) (lf 3490121))) (node (node (lf 86322065875085) (lf 9371999917527620468764) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 1117021358502264918) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718439) (lf 7010483405318030360596) (lf 17114718439) (lf 17114718439)) (node (lf 3391869) (lf 7969930297422576746566) (lf 3391869) (lf 3391869))) (node (node (lf 30239724216359) (lf 8412535047308448284716) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448523) (lf 972854491231649800) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 7969732112650693017622) (lf 206716307144792) (lf 206716307144792)) (lf 9328607272)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 8412670155297269645356) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107619411) (lf 747680004065902600) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141422) (lf 7969849206241004863510) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 647185) (lf 10469212184) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (node (lf 761941) (lf 891817184522125320) (lf 761941) (lf 761941)) (node (lf 3408169) (lf 7969930276531855818784) (lf 3408169) (lf 3408169))) (node (node (lf 47832447000599) (lf 1116978477548240924) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551833775) (lf 1144019866924679232) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526599) (lf 828753600296828940) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277145) (lf 104465953177648) (lf 3277145) (lf 3277145))) (node (node (lf 18144022470681) (lf 15704342568) (lf 18144022470681) (lf 18144022470681)) (node (lf 48933166964805) (lf 138003205521416) (lf 48933166964805) (lf 48933166964805)) (node (lf 111830139851395718072385586) (lf 7305676346494193844244) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94567060045848))) (node (node (node (lf 4630585349) (lf 15301640203) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 116560447045686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237829) (lf 738678302235164680) (lf 121510599237829) (lf 121510599237829)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 11543085080) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 100061329965110) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777873) (lf 1071975465952673800) (lf 1777873) (lf 1777873)) (node (lf 3260721) (lf 909817289648767012) (lf 3260721) (lf 3260721))) (node (node (lf 48929945329673) (lf 139648446742556) (lf 48929945329673) (lf 48929945329673)) (node (lf 869299194305118368) (lf 1117009263874179144) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407411962059) (lf 1071957875780075532) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408231) (lf 882809992917844030) (lf 3408231) (lf 3408231))) (node (node (lf 2886000675) (lf 5771952168) (lf 2886000675) (lf 2886000675)) (node (lf 7181393995) (lf 1103490771363348516) (lf 7181393995) (lf 7181393995)) (node (lf 991349) (lf 7674728321559367811092) (lf 991349) (lf 991349)) (lf 136348502523928))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 16643981370) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 891802890870751240) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 15704342552) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8486529194683838267446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 5682272791614206427148) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8781623046772594769956) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 981901273039814740) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 6272586620770541846548) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506547) (lf 972891881070067792) (lf 3506547) (lf 3506547))) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285802479684) (lf 675616911396012040) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7986667575) (lf 6051252714582900473878) (lf 7986667575) (lf 7986667575)) (lf 1026906486276390940))) (node (node (node (lf 352267) (lf 1026937272601968724) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 15704342600) (lf 4228243495) (lf 4228243495)) (node (lf 12765696388745191374922) (lf 891806189405683720) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3440925) (lf 7674593220167616217120) (lf 3440925) (lf 3440925))) (node (node (lf 1220629) (lf 125351037042712) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 128649974693946) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365607) (lf 7231817308207136849932) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391821) (lf 7674728331454972461094) (lf 3391821) (lf 3391821))) (node (node (lf 103914654638229) (lf 94562832187432) (lf 103914654638229) (lf 103914654638229)) (node (lf 125358554259588) (lf 9150621008329054142554) (lf 125358554259588) (lf 125358554259588)) (node (lf 17114718383) (lf 7969714097152671875092) (lf 17114718383) (lf 17114718383)) (lf 3506557)) (node (node (lf 88859811084653856798556166) (lf 94563771826220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 720657306387382280) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 7305658333195195957270) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125353654517800))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 864785691287486508) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958095) (lf 101165002031112) (lf 1958095) (lf 1958095)) (node (lf 2089211) (lf 7969759134248457289750) (lf 2089211) (lf 2089211))) (node (node (lf 1663115) (lf 126453166162006) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 14832853147) (lf 111055640854536) (lf 14832853147) (lf 14832853147)) (node (lf 3277089) (lf 972865486348222496) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670547) (lf 128649974693912) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 1053962166686400570) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219110) (lf 6125039685380314759180) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 8781623047872106397734) (lf 3342673) (lf 3342673))) (node (node (lf 8117288054694580748428) (lf 1116987273641295912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 81371712356360) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958097) (lf 7231862348601457147924) (lf 1958097) (lf 1958097)) (lf 3441023))) (node (node (node (lf 1204363) (lf 1105992) (lf 1204363) (lf 1204363)) (node (lf 25841543503907) (lf 8634103141776224976940) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698569923) (lf 909809593067159560) (lf 14698569923) (lf 14698569923)) (node (lf 17114718399) (lf 7674737329858134196246) (lf 17114718399) (lf 17114718399))) (node (node (lf 1187979) (lf 1026906483658555416) (lf 1187979) (lf 1187979)) (node (lf 34638307680295) (lf 126459138850916) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853149) (lf 909834881834975240) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 7305658340891777351716) (lf 3195179) (lf 3195179))) (node (node (lf 100065692762246) (lf 100066027552796) (lf 100065692762246) (lf 100065692762246)) (node (lf 139650796011694) (lf 8412697187890150195264) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892581) (lf 7453250294686092181516) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 130854232637488) (lf 3490139) (lf 3490139))) (node (node (lf 10625612834976808796176) (lf 1116992771199516712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 1103490769752735756) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056439) (lf 855765297221992468) (lf 2056439) (lf 2056439)) (lf 9060171800))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 128655075131446) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 891800691847462920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 738675004505620506) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 1116987273641295896) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 8486367065097252634678) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832771233) (lf 6124985642184786214924) (lf 14832771233) (lf 14832771233)) (node (lf 3359035) (lf 891813892295540772) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 1026906483658801180) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 136347495612488) (lf 4765294659) (lf 4765294659)) (node (lf 1126030764498763946) (lf 7969930265536739541004) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3441003) (lf 891820490707484740) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 1026937269984591912) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576127045770) (lf 1103490771497566246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007253) (lf 7674755343157132083220) (lf 2007253) (lf 2007253)) (lf 774704907143184412))) (node (node (node (lf 22541666164741) (lf 125351036928011) (lf 22541666164741) (lf 22541666164741)) (node (lf 103365704237196) (lf 119859653066816) (lf 103365704237196) (lf 103365704237196)) (node (lf 66526426865737) (lf 765703198936973320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 7969885237237047148570) (lf 3211543) (lf 3211543))) (node (node (lf 5570224147) (lf 1144014369366392856) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261814) (lf 1035933474257109050) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 909818389160394790) (lf 3211591) (lf 3211591))) (node (node (lf 10478164982626875818004) (lf 9371900838335818137628) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5704851525) (lf 9371927890719907987540) (lf 5704851525) (lf 5704851525)) (node (lf 13503584176538449985582) (lf 7305604288900155785236) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3449251) (lf 7969930293024530235454) (lf 3449251) (lf 3449251))) (node (node (lf 125355869642914) (lf 11543429164) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 765688905285599240) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 6125057705276382412822) (lf 17114783927) (lf 17114783927)) (lf 1144000076588236828)))) (node (node (node (node (lf 286739) (lf 954857688331354156) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 8633941012189639344172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513254010252492816) (lf 909808493555515400) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 893021) (lf 855785094336987158) (lf 893021) (lf 893021))) (node (node (lf 95118293082253) (lf 139647305891926) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 139652204838996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698504347) (lf 104465953177608) (lf 14698504347) (lf 14698504347)) (node (lf 3309861) (lf 972878685319921696) (lf 3309861) (lf 3309861))) (node (node (lf 116558702747794) (lf 1144042956669141016) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823216705567) (lf 1144040757645852730) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007335) (lf 7231844329804901122060) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 855785095679164458) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 12885426216) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 137999446966280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931)) (lf 9060024331))) (node (node (node (lf 1597587) (lf 14228217940) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9371981911925203976236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 720660604922314760) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969930271034297679894) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 1144000075715018776) (lf 1433739) (lf 1433739)) (node (lf 65424633159703) (lf 128658296356966) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794255) (lf 909835981346619400) (lf 1794255) (lf 1794255)) (node (lf 3326251) (lf 7010528450110397169700) (lf 3326251) (lf 3326251))) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 9371981922920320254016) (lf 175926223028256) (lf 175926223028256)) (node (lf 16644882660) (lf 936825693676109836) (lf 16644882660) (lf 16644882660)) (node (lf 3375461) (lf 936856480001851440) (lf 3375461) (lf 3375461))) (node (node (lf 10805813393) (lf 5771837480) (lf 10805813393) (lf 10805813393)) (node (lf 12101460473106039095364) (lf 936830094608564244) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056419) (lf 891813891221798932) (lf 2056419) (lf 2056419)) (lf 116557292929048))) (node (node (node (lf 11074183301) (lf 17046683659) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 589882) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 1071944679626637320) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7969741122048971030554) (lf 3260685) (lf 3260685))) (node (node (lf 5436219409) (lf 12885426200) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 1116992771199664182) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 8486367050803601473564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 1035953265466703944) (lf 6644359235) (lf 6644359235)) (node (lf 7315742821) (lf 6124994653782087483412) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 1071964475802632260) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 139646433148968) (lf 15235080355) (lf 15235080355)) (node (lf 5436432397) (lf 134703329247300) (lf 5436432397) (lf 5436432397)) (node (lf 8121147479) (lf 8781623037976501747732) (lf 8121147479) (lf 8121147479)) (lf 85765799510027))) (node (node (node (lf 79790579942186610048679940) (lf 139647305891898) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 12691900403601495457864) (lf 891803990382395400) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3424537) (lf 828752502127362080) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 139646432919576) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 125351037042746) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604257418382180388) (lf 7969669056758351577100) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 8412697168098940895260) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1117012562409111638) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718443) (lf 6125039689778361270292) (lf 17114718443) (lf 17114718443)) (node (lf 3187075) (lf 7969885260326791331908) (lf 3187075) (lf 3187075))) (node (node (lf 125355869642884) (lf 128654404042796) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 891789696731021320) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 7231862349700968775702) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1138728)))) (node (node (node (node (lf 1106053) (lf 1053936880133685292) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1116987273641525292) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 693636807732150280) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 936849887629803542) (lf 1810621) (lf 1810621))) (node (node (lf 774704907479523466) (lf 1053967664244621323) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 15704342614) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241869909) (lf 114361557975048) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 7969876233336327274528) (lf 3260711) (lf 3260711))) (node (node (lf 47830433718291) (lf 954848888546983964) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691372719) (lf 105558888218688) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781959) (lf 828752500785184780) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 7969849217236121141290) (lf 3424599) (lf 3424599))) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 126457663250566) (lf 108859906113544) (lf 126457663250566) (lf 126457663250566)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091)) (lf 85771235328024))) (node (node (node (lf 872488965) (lf 14630838362) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 12214288438) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530437) (lf 891797393312530440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 6272613645666841002010) (lf 3449251) (lf 3449251))) (node (node (lf 1695919) (lf 5771690008) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 139653681234026) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810649) (lf 936859778536783880) (lf 1810649) (lf 1810649)) (node (lf 3178801) (lf 855774093315014692) (lf 3178801) (lf 3178801))) (node (node (lf 48929945346057) (lf 126454307012636) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389089) (lf 1026937269984591944) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288176133265261609002) (lf 909828289194442764) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 1071965570347876400) (lf 3506533) (lf 3506533))) (node (node (lf 1335331) (lf 1035933474257109032) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 765696606900404250) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7969849205141493235732) (lf 1859763) (lf 1859763)) (lf 125353386082328))) (node (node (node (lf 1105927) (lf 981884783653765174) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 15301640250) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419557713690646) (lf 101166075904008) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244303) (lf 972862187813339162) (lf 3244303) (lf 3244303))) (node (node (lf 114359947894924) (lf 14630469656) (lf 114359947894924) (lf 114359947894924)) (node (lf 9076653869361651925158) (lf 1144014369366655030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7674737337554715590692) (lf 3309887) (lf 3309887))) (node (node (lf 119857237680266) (lf 981870486714122268) (lf 119857237680266) (lf 119857237680266)) (node (lf 15235326147) (lf 1117019159478976584) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 7969669061156398088212) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 1071965575314260038) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 1103496271203270726) (lf 5436383245) (lf 5436383245)) (node (lf 8523800631) (lf 7305604289999667413014) (lf 8523800631) (lf 8523800631)) (lf 85770967367708))) (node (node (node (lf 1138699) (lf 136348502523976) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 14630469704) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1071947978161569800) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 747685502295261216) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 1144019866924613656) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 981901273039798330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099004218327990436) (lf 693631311650439180) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 1071957877524906022) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186389) (lf 9372062967922403770396) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 1144050653250650198) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 7231844334202947633172) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 8781587036667273412678) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 9371765739143089799212) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 1071933684510195720) (lf 14027448519) (lf 14027448519)) (node (lf 16712130777) (lf 747680004737122326) (lf 16712130777) (lf 16712130777)) (lf 9060286504)))) (node (node (node (node (lf 1597573) (lf 1105978) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 9371900847131911159852) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839151123) (lf 82466593488904) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902529086) (lf 7305793441184017317910) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253963) (lf 85766739034136) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 909831583300042760) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 8781623044573571514400) (lf 3424553) (lf 3424553))) (node (node (lf 84022336846697872777953286) (lf 1144000075715117084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935550638) (lf 954868679890862144) (lf 105565935550638) (lf 105565935550638)) (node (lf 127008828350631) (lf 7305658327697637818380) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 107764488110128) (lf 3359067) (lf 3359067))) (node (node (lf 35736342732825) (lf 16643981352) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 666609718516678668) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 7453250299084138692628) (lf 2023669) (lf 2023669)) (lf 94567328481304))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 12214517814) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307415701) (lf 747685501624123400) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 864785690750451736) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 1026920777309962294) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777825) (lf 5534689831825006821388) (lf 1777825) (lf 1777825)) (node (lf 3309873) (lf 936838887815643172) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233353) (lf 7822239228152575868956) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624304800) (lf 119852807929928) (lf 106115624304800) (lf 106115624304800)) (node (lf 131407411962027) (lf 7969849200743446724620) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424615) (lf 891817192172601406) (lf 3424615) (lf 3424615))) (node (node (lf 3422871587) (lf 125351037042728) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 101166210785318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 7969876226739257507860) (lf 958565) (lf 958565)) (lf 139647037456408))) (node (node (node (lf 581639) (lf 1053942377691824182) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 17046683706) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106603545) (lf 909817289648668680) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 936849887898239002) (lf 3178773) (lf 3178773))) (node (node (lf 3422724115) (lf 16643981336) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 6051207673089068548108) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1053958868151484500) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 693635709696950292) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 10773348921001831055364) (lf 11543199788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249052440094292082700) (lf 693631310173929480) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17114800375) (lf 828750302432985110) (lf 17114800375) (lf 17114800375)) (lf 1053928084040663068))) (node (node (node (lf 614411) (lf 1053958870366240852) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 16643981384) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388745191374874) (lf 972870983906312200) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3522845) (lf 7969741125347505913888) (lf 3522845) (lf 3522845))) (node (node (lf 46731190542357) (lf 136347495497752) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565801250972) (lf 136347495612474) (lf 105565801250972) (lf 105565801250972)) (node (lf 56631493189671) (lf 7305604284502109274124) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 7969876236634862157862) (lf 3457357) (lf 3457357))) (node (node (lf 103914654638221) (lf 954857684640038952) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 9371999951612480929882) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 6125057704176870785044) (lf 140203773485287) (lf 140203773485287)) (lf 3539325)) (node (node (lf 88859811120685952419553286) (lf 1026915279751823404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 738671705165299720) (lf 1695947) (lf 1695947)) (node (lf 1040507) (lf 7674593214670058078230) (lf 1040507) (lf 1040507)) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p28677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68a85ec515041942ee03e906ca1731b9431f463380b201fc31990a0a137018c84d507fa0fe06a285bc34b212d413682680a4a03f09dc80f46e78dce1be63b886f8a16b014c1bb5055814a415409050b38c16181c857d0af096942c630586090797021c1e550af87f2101c2c450a7832e01ec85350ad87f212d2855c2ab0cd942a620384b4a14f038c852c2ab20d9427e84f83ca8cb7029432d872b0ea215a2850c3e900b20d2c85050a380b242861d1838c8caf195c052509f804a02e284ec0d304d5195e32b864300e5426e28d83968cbb1974052509980b204cc09050978a660efa329c6530149408681081fca12b17ec17347598eee1d642ce5093860a268a82fc059042e00ec03746bb8c861aea81ac133018a0864138866c8d330cac14c466d80b219b4395869903f6003c00290348cdb0164323866d20bd413682681fe8dab1d3c36a50918cd219da356c72b0d5940fe042903ea11f01840748128a11b0714133502381d2408a845c06102511bbe36c86eea113012c12e9087838a079232ac655014940f617780a5207a052a842d07103452e760e19046971b2e345ce412780c2049a841c059017a023403890818c861932116c2ef045941f603e822c843b401410e86a10ed140162de907c8d3f4014075818c86630a4419846378c6e1a7a3c2c7850d931ddc364507f8cd21a121c8c06507ee0d441c846518d5a1cac32850378eca1b7a5dcc5f1176318443b187770ee91a863aa86a0971f40dc0d34b8d971e2ec409f8b8c971f04dc09a8b8e973b2ed45dc813317391a5e03086968be716f420c846b092e17ca31cc6390e2141f62e585f08e431ddc39047658ece1d9283dc65b014941e625a907787f2132a385c7770e1518862ea8620a02f034480b47818f061e047fe46618cc21dc43205075880e161281dc3fb0171408e03090228d4f029481d86a68d4b1dbc35246958ebe1a52839c2bd025541c634286438ebe190a095c061025541ae02e821920d541be09981a2a0db016c052905502491b1e3c186c68793021c1e440958102025282dc6a720b60a52835c03900dd192e3b8864aa037406c14a4f998b3a18447cc87568c7b18f431050698b7a18f47fe502b8b3a40ac39750658d26414e3b886a6a09b414c34a469183620d0a31ac05d20c918ce37780a50c6a1972316c6910d3218b4319863f0dda4132833c6570149413682680728dd31d7c3745065837a07f2831c60b20c3181c25a505f80de000c08f505d811a0a4c325905b8ee21ae282cc08707ea02e282bd0550149414682880a48cd31d7c33450558cd2414e3af8656a0a319647e1811ea09f029432d82970d7f18cc35f504d800e0e3280bc08102f6405a332c76f0cc9412e02d803b018a04cc824c06f2033029480c863ea08f0a2403182bb041519e63a78678a08b02040495031a0621a42821c195023d41063b786908ceb1dc433a503f838a090a372c76f0dc940f633a903b8ee2195281cc681034940de05290190d01055e04181568d2f03a4093466b8cd61d3c34b5035823e01bc819c66520631dbc31f502f8d0640b63b88660a0571e0c3ab50298c1207be04281ee9f6f021c7db50278c661a62812c7850e8b1ddc3a25023857a049a810c699014a18cc32d41ef850a08fa0f3c1e7003a07ba0adc08302b5407e0de81fa82b703c40ad501d8526406e05286b720331dbc32950178092024280ac0630512070c1055013887e0442808c5cb0c3e403e7c585eea01b01941a88394a017007c804c03103c9401e2e9861f0c7b1e0431e87738ee61842802c60b2007020c0ad4f8d8b963e32362c28d064518ee2ba8628839f18ec36241cd839a073c2dd45f388661c442f986398c721daa800c5c70c313ffe2e685ee82cf05240b34ffd8b963fc27f3cfe70d8d3fee2ec838708a53fe62f185c305c217f27fbc1c900653fd60e2804b03d13fce2eb86208d831e0c3604ff18bfe188231bc6370dbd3fbe08e82b28eb71d6c2ce470d8ece1c327f6c6070bbe18a27f5c06d08c630aa7f4c38700da324a366c7270e5a1b3238fc7830e3d3f9e3c187609fcb06c426546c38c6e1b0c1594fe388a61c2638487158f061c52272c02d005e13927f0c2fb0c313f7e142823a9fbb0a0c11e4fdb8b82116c20b84309fb3006c7ebc02f06e93f56028837c9fa7071412d823a9f5f0d647d74fd1810e0ff41ac83ca9f9f03a40854fcd821600b40f54fcb852a1a443b786b68da31dbc3684fc98c0e3f1e17c86189f8b01941c84fc38e9e19aa1c9c3931f83143428b85ba9f7f02c405a80329f7b16fc2778fbb8c221ccc3b387788393071c0e485ba9f7301941fe83909f6f0ffc1e54fb5880e02e27d9c0ef08553ec62e185df0bf93ebe04383fd07893eb626386189f5712e430c4fa5810e0d4c7d24fa987ee3e9e032835107253e961fa83c49f470fdc1c84fa18c220cb43ba87770db93e7e17e86189f3b126430183bd0aa23e6e23e86110e3e3e663c187729f2f0a1c11f4f95839608ea29cc6030aa20ef429c4f938b7a17c42758f918ec61cc63bb87308d67184435987550ef53e3e3018499077a120a7c6c5f10c3e3e2e3b08f898f061e027c3c5bd0b9e11942f9415581f205527c2c5bd0ba217ca7c1c423084a00ca7c0c605053a0c0c1784f7f83960a0c1094f7d8c06107423e45ef8b7a17ba7bdc387075d) (q (ReplayFast.packedGroup 6 0x458e24b9162a2f715f405c5179a06e0cba8bbc1af017145d622e916aa2e71bfc39251718ade18a28b7c07f00fa45928b6c5bf0eb945ae5d885eea2d31c8c3b285eea2cf0fe420980b8a2cb134429d51638832120a8b0c05d0dda1ba4813915fa0ce002c0fe515d80fe0fc4329515b8102034405c5159803607928abc04d20890c561778314a2ab013c0f54d2f819202f40638d2ea2a70e3485c8072a2a306bc8a050c381aa430a8a7c165011945362e281eaa297136c2a2431184e60cac83d86d706214526255818ca28f3cc479a83ab1e593cc61cf83a51e61451604184b3096202e40108158a28703c40a95141891a0552886c08d221a069289fc32b0326421289ec1990556047a86bc04d0129148627190d68a3b147429085baa277186c25a5139895a18621aec35d06b616ea81ec07d04f240f2353c07d04f20bbc3535031a06207f289bc181208944d60bf8618a2670fdc1cc5131822212b40c5512f8e961c8c23e512d8372417c895d03103f544a6016810aa24f0a940955125875a01c4891c64922431c1c207511f8a5a0bb281cc665207144762b78548a23709ec8335119802e411288bc0492089445617e8268a22715c405c5111a116443e0178fc4a21b192c341510b85a20b242dd4fb5851a3ed2884c403072d441e26a854aa20b41c40d2510386a244062018fc4a1ff19cc0a6505d8c86198c334905d00e13f5e21f8fd7022143f6152831ea1f713d41bb803103d543e606881b484c3098430c50f78a5a079a87ac6c70ee543ce1a88fc4a1e300c41bb50ef8ca6197431f86ef00e643b6003838aa1d7170c30c50e98ca640e2873c42f0205424609090910299439601181e4a1c7012c82250e1880a3e9a86fc3470719437619b82e2a1b7012c0688261219305fc04850b78c4e0a34192503584de40d238cc4f506f1167638c859ca14f0ca417250a386520c7a84cc71f08f9425e0698094a10713d41a88378a0d3012404c505d8206116c090505b8c221b84197435786ae0d542dd504d80de40cc82140938096024a825c26f048e06ec81ad05b045d408613882151fe70304020824f1fe5404623b84b485bb04cc82142d585aa16b416e4ff380f241727e6c05d20413e3602e904c8c7b17fc31e439380ca0e4a319c3ef0c6518b602f862c8f070644825422d80fa08b23bfc07f212d1df603f90b68ef709f485347778bfe41a23bac07921051dc62ff8f8c8edf013c7e64767832243223afc19121311d6e0c890348eab0fac8514753809e07923a8c5ff20211d3e2ff8ff280e70164039406f80b201ba038c05900e101d602c80748a77180429d45378c0214da29ac6010a691206301848088fb180c23e44ed8b7e13b20a5c07b029507ee02e81fa845f01f4117414d80f605320a7c07b029d0e3602f838c811b01e4046438b80be0e2a1c7c05f071d080602e820083fb01740fe41ff80ba07fa092c05b0249048602d81208247016c091411f80b6047a21ac5c1086910ce2e08432846701f411943bf80fe0efa2f8c5bd0be118762ff861c85e3181417844838c06120a23fc60308fd0bde30282f685eb181417a42f38c0a0bca2fac5bd0be910c62e084308c3f17fc30f423180fa08c2277c5bf09dd13a62df84e889d716fc275474b8ece1d6a39fc7670e7d1c5e3b387168cdf1d9c33747338ece1cca396c7770ee91bf63bb86fc8d631ddc35840158ebe0052331c75f0cc5194e3b786528c571dbc31546f78ede1d2a371c76f0ded1b8637186e08d9f1b8c36746b58dc61ad2351c6e30d4519fe371867e8ce31b8c33847278e5a1c9a38cc72d0e311c4639687108e031cb438046f58e5a1bd23a4c7550e911d063aa87408dff1d5437f46f38eaa1bca39ac7550e6918c63c186308e871e0c3a1473b8f061cea36cc6d90ea51c1e36c87068e571cac3a8468f8e561a3a38ec74f0e391a1e3a786868c5f1dc4317468d8ee21a32308c77f0c211de63be86108eeb1dd4308475d8ef618423abc7790c2116763ae859c8c631d5c2ce40158c620052317c62f002918ae3158014a10b031402c9084a1b30bbc0cb82790621407e02e901ea087038c02d9042a1370fdc84d46218bfe188231dc6070c753f760428fdc9fbf02147ef4fd3810a3f4a7d1c0651f450f1604383c48133020404c420b80c6082a1e3c087078d151e30485468427018c109420f80c6083a106c06304190846031821084870214121423b810a08ea11ec085047908fe042823e9f2b02147ca4241810a0902314c6070c5111162e384448a9718242a544938c16124a048c0810121025e040809689ef171427b444b8b8e112a223c5c7088d110e2e384428893171c22445498c1215222a6c6090a99151630485448bfb170c2fe4155810605520a9c08302a505660418158872b01941ca439780ca0e5a7dcc3591f713dfe0318f7ea10b421403750d789c200ca34cc2190d3141ae063906a830f0be41314185830e185c0c250d5842a0a52869c6b70529024e04080d10125434627a8376a19f0124085439980ca0e6236bc72b0dad433630b833a8df71b6437d46738ede19ca865c0790182093c020808ca193036c096811ea17b018c85e50c7838607aa862c0ad09691a9e35382329f2f02147cb447b88f611e47cc465987f21622052c6590149430e1fc80b8825302e40138128a183091414a50bf8656) (ReplayFast.packedGroup 6 0x217c3e684a3010e020c2588493111e220420a87090f81217e41784731f6247da3e6c3010f96208c8fb85df0f9a12fc2fe485b853a02bc04282f10d961c3478783270bbe12c42fe888308e621ec3da8857893e03fc8fd4855860218ee2f2863a849b09344254853849e348a404c1d909dd1fbe2a891308fb71f6c67683cd19cd1f6e1e783d31c451f360138019021633723e5c0af0052082a363c2a30b750936302879b0b7a2024411824d10b61f343638853093e21542e791748eef1d8c2f746c7905e215c0a480810106022c67c424da3f21e6c40488230d8e1ddc126882f107509362de80af0102021401480830936052414e86051ca233e46e9824d0c221b3c17982ab041639323bbc82f0fb63a942e885bd0c0a12645dc46c790121e6c41187cb0b7a1ddc3f784a10456154c14e86c7176e0c340a48881096221ea3f7c22b0aa60a7404080270032021424f8bb71a46058c0868d9a8eef20243cd88230f96021c040808501061ddc43f910710fa155c04584a119f2052443d84b123e222023bbc8090f36208c3e580810106127c3f78559011633e462c84b11136217c3bb47ef90121e6c41187ef0f96127c2e885bd0c0a021c0408085010615242a5855b0b6a124c2ac808b19f215bc3b9814923ee22547c4861e8fdf1e6c40487ef053a16f424a86c7060243323f7c8090f36208c2518495053a17442de86051e161fbc62c8d088fdf1e6c043808100320214014910703d2022c3f78d169e17021c0428ea50faa1f6c3ef84190a9613347cc4eb78e2210c2757c49d22d53a9604380850aa6155c3ef91070fb93a8625682fb200139662ad861e9a1b35cc6b08161199934260438081005600640418cf91cba0f4c1ba8e589027021c04285550aa2204c883881684d3020400c8085005207ac1344cdd9a1234341778cdc9c8f0be4040808504cd208e17d80810106208a32dc3f10cb539166b68161198937462de830d0ee13376040808319ba34323f7c7ef03b220fa6d3c4d109d535761158d088f371e6c1744d09810a3574684816102c635c2684cd5d01020214664815f1a1133de0408085010605240458e4519ee091c67a4c59a3da1f7a411c4ab0362062a3cdd1f9015e021c0408019010a00a42e1820b0f360bec72383372166207441187ef1b4e07944048c5903b220fc883884504561864253883b077a349c1278f0a98b3021462c4da785f602148d34c599c8a369c1778ea518b2086475b4da79d5e37a41558ea090570ef423e479ba3f21e6c3e5881d0f4620bc41187ef10760524415811d106920ae0418c1700da20aa417c087010612946e8479b905e1e6c40e482f8f961e8c07f882e8f3720bc3e58823004e006408591f90f36369a7f7cd4b197e05846a64da78f46020c41d8835029204746a54d918bba3fba3cdc0270032042c05780290416021c04184a309261054258832723fa1e6c3e0830d1b22302410c8da6a3fb1c2441a51fb882e117c2194709893e177408e845f01fe11543848432a263134411590f5877a14ea723c081004e00640419131030939160408085010633c472282491c8d3746210849299bb43d41558d4b1ba2059466e51f9804e049a285c50b0b7543d604080831c6a356c0b28cf2976f1814042808305ee2edc87a4e378eba1cd42744d5d810202140418cf51c6e05946ae485f90be0c3444d51f7912a0c3442b51f3803200a40f551ed8292224a71dc087010a4472363c6050d8d3436040808319f7343467d4d758ba247ca686d1ed1aea058c68646c38d861e1a67dccfb1c750ace0e782b2a3eb02040418e3919f205946b051f3856617bc0e7c1cf0ed9216e04380850aa6155c42d885ea3e30c343bb485ba20e216a8f7c639086534060b2815f1a01464e8c984309ac715bc2c44cfb9ac6059467d51ed82be058466751eb82c634528f4cdb31cc2058c69d51e78506072c1065033a066047a8f2c9c706d226ea8f1c58d0b2e114a803c5ff0aa6157480346c78aa608ac3b986c705e147860e881d30b75477e03e826f20f547760e1820ca3b7425c17e90448dcf0fbc1a5838f0dce0efa8ecc17904be02628ebc3f1069614041c751d58182032c5f0423d8a6208f28e9c5d30c3d47462028396a39f038c0ca805b0caa419c836862f0d2a0e2410047818f021d828e6cf910be1472e1e783cd19a147265d88f84a38f336409b8cbea38b0f142a651c385c617f28e0c0d501a2335a328c2490ca146fe1d683a91c4941f602781108ca30234328907ca37b0654071814aa377092483590810119439e02390e6a37314cc2b351b7810a0a1405c4661875610bc3308070a36b036c0718cc08cc31984081505580b641528d9c053236313d40f551af80a600ca8d6c4dd0bd216ea8d5c26f0376091c117519781e2049a82bc3fd232d048e0c89057024546a6142831ea34f098c1338181216609827c5c30d1f0a3e2c7f851a5899e13aa8d1c73b0e5d46862548618a33f12a4221411581d6054a087c1150036043a8cec4af078d466e2108442a33311cc8c8519786b20e628cac7330e8d0df62e18f9e86e70dcc00f837ca3271c443bc5191894a1084222516f8a9e45ba8c7c70b0e6213a42cb8430a31b12741b683e2a31710842245189860a0bd28c3c4d50a8946160d8833ca3071c443b585eea303172c2f7517f850a0c8a8bec5a909ed))) (q (q (ReplayFast.packedGroup 6 0xe8c74547a59d260e8c74a4751887e3e62318c025002e0dd2227c021002e404c0328061089e0e8c70f84bf2435113e25e8e23097e04cc74a434d80ca018c78191f71e01070676c83ad1dad06fe0df8065181a07046e183ad1b8a01846a984bf1af204cc0328c0d2406018c6c98025002e0ddc27a92131b11070603281bf181a2eac0308d53216602a400b84bd097213046e281370f62118422d87bd0f5e46643c981c1055f476c30c41c180ca359c6bc8185069a334a0dfc1c1073e0e941d180610c6236c46e585fb097e35ec0628f0b175a2ebc0318d951b6201846aa80570f621e343de8387089e11441c185ef0ec206fc157827f04fa37346da8751244118c605a806500c6018425c84bd098236fc6cb8d571afa04cc3d586312322111425a85ab0b6a16e429286271b6e0b7c3d247938042400a318c0630e3247f43cc4503804a005c27fc3770a4e1eaa1a6c1610f290aa627a8bfe8383018c600806117f2301c05a8057245e2ff40c89233182612f4608920307d60e6c06685fb05520e1c227845103820d34157807f00f6303c5fd834f891e223a1a6c063180209c460242af8322029483d8687204e0aba0e0cc13180e17ec5c4806318022e1c0dc81c1037e2ffc397876109ea13b42f78898855f064410082a5023a0bac19481a8837f07040df863085532e240318c0100c22fe45c380570f26222c15482af04fa0aac833906d0dd2004407280e7071e140c27f9234855f30545c3922c8553140413f90670dd20e3c008834f069a41b415782a9246b17bc3188760a46704d4918c44d0f6148be25f84c118260e84608522d98121dc4313888ca4571bac3748fc320ce00240905227a44e1862914c4d10a9e13aa1dac5f5076a1bd43b5522782160bec17641df837209c401d80c5026601bc31f864120821a340ef81fd244b133c274522384fa42aa8aac4f522a9488631387bea43f0e7c7a54719804a005c38c4e519c22394290ec1830121374e03280631ba63bba691c4f51a45446605491189c7f009400b921906ed344690e8e3f02c6344290ec16502be33fa90dc1331d2548662e28618a42f01940308de1025e35e290ac5cb0c39484e10b8798a423018c0328c6f04fe09f465a862719393ff61828ffc90bb0ccc172462580c631d40308c2b0bce188c2f2862523e22174651520f97be2ff45ed816117f52f7e5ef8be102c630ba5efc16502be2f7a906d2011925482e009800522a520262ab8808a413105c7fd520785f20d0a902c3a91c3d480e03292031b730e8c1d48db8a4070194605cc0d0736302a6b9c0611ae548061d183a91e8d2176155885ca3ff086476051fd9b2e085c6c551fb882e10c26f3c44d1bcd47e6032806318de3a9e753821b1dc947de032806307420eb463751f5842a085c64551f180ca32f42808cb2a3db086409e8d82a34f307c0988c04a2eb018c0308c751c0204cc73f4c2d80ca01846128c1b185a307c898c501219b08543ff5031870e1ffa800cc99026a30826b9c66b1ae6301c0308fbf825a30826b9c061188619ae335813302723542335cd73025e377a092c2010cd604927ccc021002e04427a7c32d0dc21e2a785c13302723552752c4a70c311e9615587a48f7301940308e13192604cc74547ab8f721eac1c387b09ca3018c6358ee304363a8a708c219042e3ad2702c2190f31374e0328c9304323c82691c017004607aa684c4610fed339e1388fcc8c5b18b40fe4cdd868e0e741c54c9b84fe07f262ccfbf07312ede20283989137146c8ee4893815a02ac3138584911f0d4c1e2488981ba058c0a648838bce18a2328c48d2005193e17782490c9e052c001800f0ca1193e33d86790d5a193c11680050119194613786509103123c7d7487f82ea045243ec47702ba05240ab8c3890d707f4434c69b0db2159242fd1790be9216e0bb811490a30bf40c5914901d6400a29ec4010a7a0d841e3474989b616442c7914b0a8e0edc112847d0d9a0bc2392c7490e49207684582de902f236449a80ff150d2056012801706ed04a603081289023018c10680290171203e3b1873109d11f362aa87cc90171114225842306ed1f7e1b587dd89a213a23e6c36909d11f2e26a82350a8d1bfe3ae86ff07c91f06183832e8f77013404c479b9e9e326c1cf8f568f2331ac776839f1ddd196e7238076849b40c403940778f360934405885123f202bc04080190052082c3fa87bb03ea07dc435852710d207a40ec8c571a2e02f46f680831c92021c764886b0f222144057807705563b0c19381950c3615d432d8ece8f77202c04080851dbe34741248ee28f6b0f34776479f8e2a1152126c79b103a208c12687b510221e7c2fe87cd0f76205a3cfc7c708e6203c3cf8709882e1c223ddc531016202bc2f085df102a161419388190aba0c347a247b58f36208c8fc87b50fb21eec3ef822b010a1e5c08e8e048f771f64043802b0032021488387cd0fba17f423987d50f2e1f4c1bc811d06d638423dac79b104602c43da847702921eec2fe85df09691eee013801908e6043425f91f48f6b1e6c3e5882323f21f0442d822b0f761f342fe84730f691f3604380850b52152a3dad1f90102009c00c810d0f9a220c43d87b5011603fc08e8cbe8f9b47e405784b1064e12fc66e47bb810e020c4498889105e128c249887f082a1c243dd47c1861a) (ReplayFast.packedGroup 6 0x2fba60ac5b508912fde0328c4518960e6c6234bf382a630ca5f2c06118460e6c6144bcb9f8e0bb25d7c2ab0eb52eb6099910500dd2eae29387ab00da40c43fc4b97837207ea445c16f208922161158f8090bb301c6d783a31b6121360128017087a0dd241bc83719260eac7a34837874a0e7464848158b9e17ba3e1c0c7043209c432990550c7e000c037444180ca21340efc1df074a0e161d18f5c83bf3d540dfc3ad1ea5048e5eb83a917a103960df80e50246077c1d1839f074a0e1422084b91ee10e1609181df037e03943e18385110a132a1c2c1bf01ca048c0ef87c3074a0e7c059806300c222141c28e971e9a389477f8f31018a04cc0c8875b043209c485582a51ec21fce199831e8fd306f47e64385837e039409181df074a1f0c031806100460e147068e0122aa08646fa87f3106e33bc12787e88fe7008400b82fd02150e160df80e50246077c1d2888500c6009400b8023070a3ba47439155018a04cc0c88ec10076085c0dc905f0c8219143468687034a06a419487f3048a1ffe0ee84e706ed1fce0ae82fe870b06fc072812303be0e9444280630046031c1c28e7f22ea45540c88eab0076086c03786450d0e06a4194832b1df202cc031885b063e393c152904c870b039409181df043209c41d28025002e0ddc2c3852709ea1ffc3c783850a023a7c3c18edc8f870e7c1d287b906f22f523dcd0b30c31077e0df80e502460194030802303be0d343dc83ab075a3db47139155026e484c76b47b980ca42cc7ba83a911163dba128c2770c69077e09180e500c201943dc8e2909823a6c09980c500c63c0c0ef8f6f007a09440378219228d094603080651c52130474d8191026603140318f03016a02cc02b80250c7e191434381a906523cd4138875b06560a947b28325216e12c47bc915d078a3dca0efc0e500c201943dc8e29037e048c2608e9b026603140318f030812008c1b29155075e3b64378803b042e06e482f87310c821a3479a81df04a2076a3dcc4c10f861ee46e987988f87048c1d581bf01ca130425c802310ba1f0c3f99155102a1d4429688051a121fe23f9c4c10166019403180611d26387c77d875b05560a9418f8f5e8f8742cc032806300c21f0c7498e1f1df62f443ad82ab0c320ccc7af47c38b0e42cc059806500460de48aa8815108e18647e3875109e20bec11d87f30fd21f0c2a3808b100208ac692485d8b0e42cc032806300c2008c5e591471dca38247428f370c32455440a8137018a064413f8ebb0a5a085c89690ab054a21747944751843247e2091c0e5037e01943a88123172e32cc65883a7111632925cbc751172e32ec1cd888b19552e5e3a883a1073a222c6544b938f024012445c441099638fc442c021002e05f4085484d80ca324c64c83a1192d048e072806500c213040918c93184232649198c42824706fc07281229063054c61b4123909a12e43a8806502462214418884717de0e745f6488580ca018c012801700460de41bb884717de2f942c391550a4e2fa45fb913117c5048e42684c100ca018c0308057004a005c0118079110a31bc60e8c3f073a161c2268135032202fc6368c6918ee0ddc8aa827507e614b46288123049e0a94853904e910b21342608065004a005c011888b06ee139c4428c47017e455462e8c850372010410a824f04e2077414a888d8d1a1ae2442c017004a0ddc260802322aa161c2938c2d089a221403c8057070a14046278c8d18ca064405f8271042a093c80d488b898201942c3888d111632942808cac911701941ce888b1909223626080650b0e22346418b89873a3212446c08900f20194030805704e247544458ca518463114656844d026a06441f99055245600441c7488b81124754032806100460e740218c25188e04d40c8888b221a0914127875318b9222e0328021002e05740b08113186e45048cf484d816a130425c875100ca018c0308057004a32cc5cd8c2b18ea31340c8884717ea01e405f884d1956161c64591f1197a09c41f9865d0db2159429883c707a632e2426c06318ea009400b802306ee45542c3852718c6322c8f890cc908f02a400b82ae906f02a400b921c906301945cd8b95073a2e4240fc21519cd1d4605a9062889f04d40c881a886f3009400b85c70b8a0de2220c025002e11041ba40e5897a06fc22780e5096e20c41cd881f0ea2324240fc8370042005c859881e906f008400b85c7022120c625b81bf089e008400b90b31732325c40fc5fb244d13f665b83d317e503962278065196220c4072844f00ca324c2fd8459108e173c2f787610e2a114c20e883681cf478c28240e5889e019464985fb097e311c0668061184a06440318c6f172e2e4c02b84b11712207c445888d0b9640143b187611f123fc430e827d05560fb48369067001e039407386950eb213f4100481f889e019464985fb108e113c0328459097e311c2e785ef0ec23e24032806318de207c1388c84903f12c440f8ff11099207e25881bf109a2e24066861d07da207a5c4c06500fe01ec657848f186d207e0328061184a064402b86530d0201940308c250322008400b810b02ba069c182881e970f015c3c687bd0f621efc2e790050ec23e2438a8ff10c3a114c13e82ab07da107c828444f80ca018422783a9073e12f471384bf1d3204cc3d0444f837e113c3d048999d1a)) (q (ReplayFast.packedGroup 6 0x41ac78f41c181ca00e4091806f1a463942091c6410246070407280a10746018470b80db205a00e40128021002e0dd43c9842d1a72040c63b815d02a6397a0e0c123098218fc332864101ca00e405083a501fa018c03080570f1a077c25e8e8f1c323bd43a887670322036c7ad83ef069607020efc0e500c21e3431f86650c8202841d1803900c6015c7468e171de61d9c0c880db02420e041c181c18c5e07e4329412381420e7c0318eed07463d2c32386bf0c7e1bdc82080b300ca008c2c3879b1e3e0fcc280827504320a5431a8565048a08f478840a1814212fc12f80650246028426081de8247028412f80650e32048c79a83ad09823cca091c71902460284072825f007242cc326812f01b60704157834d20d6190481687938152009400b904506ea05744054751804a005c6348fa483831934097803900ca1d441a6821920d619043468d2303821e4c6a183ad1a891e4e0dc8025002e093c3ff475181fa0194012801706ea0ddc2c3852d232213d42788fa50ea215143fc88050ff6200468483bd1ee51936063803900ca42cc03180611bfa38a410c83ad027a389c03786470d7e0abc674806100ca018c6fe8271004a005c1bb84f5052a093c6f842af86f202a400b9137055d0b9e0dc82711fe61e4c194864d0d2a07ec15282e68f27093c0464719897e0282091c25f00ca039405084c10e3217ec3c9812f0f7a16f422c8123007242cc05484c50c320ce40da84c3108e0bf40b88d2f0f3a0b9c3d385f5054a18143b18559209a1cb473283d919fd20c615290948f27019403092051c4d1c6638c83ad07563db238ccf6f07523dd2261c0a9036a131489a40a180ca028474280e500ca028412f80210986057441880e504be028403284c302ba03f490b80631cf641ac32386bf04e2086406380a9002e430404844c380ca01846f080db01fa485c0318e7b20d619048168039020610b431883671d250286072825f0072019403180610272130c3c98719014206440c98e131bfa389c70483a9075a41ac10c8e1f1c5218fc32085fb208240b4318842d0206003c06f81fb1aea1ef238cc25f01ca031401c806500c6018438c8f011c4e3ccc10c8bac8e33097c0728139018a00e4032806300c20ea40d286850c86198c0378751109a41ac6fe87191df5213603280611e5a382438cc71901b6202e21681028f5312ac30c479389860394032802102ba057c3c981531cc91e4e072815d04be0ea41d681650f26019485991191a822e9c6a2884d0c311e4e261825f01ca04e406280650152005c30b84cb0f522e1c0ae815f10161e4c8228d10901701946a1880b1cc92e1e261825f01ca04e4062803900ca01843ca8b871c4e211c0c88bac970f097c07281390986185c26587950f52031401c806500c21e4c423806f0c8a1a1c0d28191031e375a423c2fd108d1e4e22c806500c601843c9880b0962347c6748d35032217ec5c347a98986185c265825f01ca04e407e80250042005c04481650f2a061417d90030962123c5d983a9177a0dd423987a70f521ef43df8bc7860a2e4a5dec065079e3daa5d9c06300ca3c04059802305fa08ec78c8f3302ca04e406280392375211e6328750901700840bc8152898702cc0328061098606440c781931c26375c70d880b0f260ccc25883229017130c0c8806100ca2ecc12f80e5027242cc07e84b91016211c0c687948ea31d4403291f90f5f085c75d44c384be03946168685188e1ebc3218139018a00e403290b300c601845de8dfd178e036c82e84c31e052ef63d78139018a42cc82f8bbd0f2a12ac42344c38986211a5dec065002e008c8a68bbc988f097c0728139018a00e4342864300de1a0c3258065188e453c1228c650ea247e482f8eba98cb005c8724c4780ca018c68f906b1a5930b612f80e5027203140328021034a05743d7883182a63442405c15d0042019407287af1a220564251816500ca2e9c3dc47af82ba446212fc065216603940308b95184a036c12f87af1966202c623812d032204843348685106232c42618c65017e30b2632c4c300ca01846128191025a2e5485981a502ca30b64238bee906301940308c250322036c09681210cd21a140548017019a30b2405c0650f5e12fc65947af80ca018461281310f61097e072806500c2309464980fd004a005c4058cb10f5e32cc098845b074e329462284cb1062319464e825f186e1e4c634d19106e9097e0328061184a036c0318c6f227a199c8168c6920a609f4054801718ee2fbc86d809104be31741228c7d037208b263bc03f02c6040a634c06500c2309406d815d02fe040c01f8bee98cb319419c806500c2309406d80b300ae313c61b807b063e0c8c15292110c4e32d463483ed02fe41440618bee98d302a40da4c4f8042313a632c06500c230940108195186e313e0b88152906331140328830988b009400b84a906e91ebe03280e500c230943d7812d097e311a3d7c4bf0f5d1fce30c833905d91ebe3d784a901ca01946498c47101632c406687f310632e543dc47f380ca0184612819101b6018c63780b300ae20c40d286850cd21d9c89e82a50fe63272418c065004205740af88308f5f1ebc0328025002e0dd41b38ca4901703940328061184a1304623812d01fa12f403280171966118422d87bd0f5e12e4296880a985b06940ae8165208a) (ReplayFast.packedGroup 6 0x117454b4bdd8ec617d25e5c5fb18852ef608e8fea97673e2431045f381fe17ca5d6c01f03d52eae20085888f031e042f74ba7870e14125c5c5ef170f173c54d4b8586d63f6a4edd183086124460f184f690a31d94802484d8b7a170454648478e5a1d8c8024827804a209a40fc1cb0506090a407c0ab048600b40a9480b8bfe172c8b54805976217d2400c5cb0ba2292a3ffcaab0a9e2ad23fdc6050c02296a3fcc5ff0fe7180455b47e5818a2eb23f1c4ab10a1193e139864e8fbf175c7c547bf80a643423dec0bf22191ede0cb903c8d4f065c35344c38192130a173c0c505cd0c5613c83148c67032431947b18a9e1f7a3d7c03f229d08b613c822c8eff0fc43bf477d87de1df23bac0370ee91dc62de87708f5703c484547a781a6476a3d2c2851fa51e861418f948f3b0f241e3842106a61122316c5010c591e6e2038799850e02e23cac79518be086475e4795842a085c64346518436194231cc6391f0d1e4e0e1820a8f1b11cc2fe476783b21fb23afc31911051d460ec85572349087e0ec8557043e469434ec7310d391c66016801b03d51a3606890c88ccf070c1074651827200e489f464d81a6025a316d20b0c5918d6027811282e305c48f58e428c6312a422246258bb2173c2ea8b848a0703e432844c3875a103a228c1b904fa07ea220c91100da276a0b3c49b02cd10f626f8032816b172c05a43b58a262eda1c0c1cb1fb90de675382190f5d0b9e0ca813320720b720fac9131242076449a41c189563e7a091c68d0d2503967e381b48167155427440a18b9a133c40785f080af15547c940458a02326a012c061008a018c01280a101ca015c1d28e01074638bc70682190982379409c879880af01848598c2b07420e746148c2303822f7460f806118562e2c85984c11f563064691813b02ca306c3ca824f05fa1e72022c4bd004a07d403080a1016601146918c1a808b018401281f5024602842fd80e5183e018c60e845900ae01140dc8215100a1e3c3fc8271070e0e042e781fd0bde1a4c3b0862f0e2a038422a41f58142009405980610246039407e8039074607d46f18f0b004a028403083a31c16009403080a10746018c7028dfe83eb17ec0308c4506f2348c6f98e0b018e01840318dff042e42cc0548619067206d4261815d05ce33b2059c06117ca0e7c1d18e22804b028403280b3004a0ed41cf843d03ea12fc3d241f581420ed41cf83a3004a10f40318efd01ca04bc02b81f51e5d10f625e80b2876b009405980e5076a04b425e84bf17ed0ed60598123076a17ec3de43b5804a02cc22c80a101ca03f403280630bda1ec43d5847508a212a422485ef0b5616d43b085251f12156c30e85750f7d00960598459024603941b280250bf610f409687bd076a10f407280b3024617ec09687bd08b202843d884510bde1d8c3988799188a42cc2fd837906ca2eac3db880917961e7221ec0b301ca0284012843d0882140a27fc497083210c2220c12f097a312a05ad00f0c39009605080e5004a005c05a812d09fd0d360dc881e816b02d4050834d087b12fc059434d988a0e8c1bc80a9002e42cc5f080951f3e411205ac0a1074602cc0918631016a0d341e78c48869b11cc21e837921661fca05ac0b3097e02cc050863108e6009405a83a3002e0ddc1e284f5187a02841d18063187e06e406180e5007e022403c83eb01fa123c2588c4117be061461782710fc61f9481091cf060e2e4a157c48f02b1097e0c880cb20a908f60f284f683f30a948d441c186f207020fac191018a036c835821904e218fc321866520821d7c1c3838322bd02ce07280b3025e1e820b8c16502be340a059c0e5016602840989230816702840b880b307061ec2059c17101ca07d43c68c4d00c631d40fc82a50556328c0c8806318ea015c64582710196029434380b3015206a40d2832902ba057c1929145187507e63c6819101b6015c0fc90510196322a0fac171014203942608cbb07360fac65581f903ea097c11e80db00ae047c828866700f20004816879317e9097e0678c8a847b00840ca823d187612c4801423d8142130465d839b1956039407e80b50c62464425a41f5854a048c07280db02e2130465d80a107d607d4059806318ea0aac6518325073632ac6228625216e03f403287ab0a4a18c42da844483f3018c63a8271191507d60318c7500ae0cdc6458ca304e2033c15581990f1a41420b8c0a101ca04b4626817119560e6c2608cba83bf16ac2dc82de82e30394091812d189a2e6c8598c4502e20ce430c4171988a0284072812d189a130465d80a9036a05c45cd87b882e305741f5806318ea036c0598057004605fc0b882fd17ea30ec11d8079007e030c0ca8c7f04ee06f481e91cf21fa328a091c0e50246077c0fa812f026232620fac1df0142018461083a51c31077e07280fd024612fc6b941238246077c25f84408247048c0ef8c9701420fac07280611842036c0318c6b016602a402b8c430f1a064406681f90cd244f43b38c8f054a07d4052868703520694194815d02be0c948a28c3283eb018c63581f50f3107e60308c210322008434281a502ba057c5f941df898201840918c210142310c91984bd19310706054801723b6311430c41238246031406380bd01420e8c1cf90b31e463c7c69582af1d05048e072812301420e7c03181c11dda)))) (q (q (q (ReplayFast.packedGroup 6 0x38764d0829113e537ce26a91870a9607145084d9b9df23cac6518e910eb6387244cc8991885320617e8c9a96df129c5b74c7b8c163a925b7c42902a241325b2c82700652c466f98b6e957737cc5b78b6494db3fc41828b10940b29b405a47f7804a2c843fb42b38b960acc8c046518a4e19424d9c5e922ba16ea477c3051575194627a8a05048a3dcc0ae85c5095616242ad8ffb20ae0d4c5d590d71d0a42c405d80d122be15043d484cb02f2060c22c82ed0ca202d47878a6f060a23b44d98291190119461768f0f0ca223bc1238ecb18ae3b1c7248d8500b20fac06e87b691df320472982ef11dd19467568f0918f63a043288d9a93571d8c35882910ab209524d2c9ab21262692787cf0f1d86091c78e4e11848228448c34b21a1ca315c7088ea295f72c841828afaa2d70b6c8b2c0f50b75457e0558322945b29741158ab49423152c2b9823a940b45347fd905721ae02ac1918f730b12156c17688c910a2288c5088a17145a28141c383051e7d232650c8989145e23247f48a24941f283c05a515d853e45727fdd14d1ee63fec2c44f73809a425a507ca0f178e28042ae8a02941f3dcc5074ffba29a3fec0268095227f02ac05685849ff713c48a685c50c12461c2a585870ae215cc89f4fd39fa63fea89fc23b0062013486b837501a212b430c91d9095a132c25a84370925439689f90e4a2bb0a8401949ab860e0c344d55155851608323e1c05d0f85453e2e287b8a29b0bf48a2c5c5193742cc3d44785860a3fc43c282f494db326c5364b1196221574586513f84360854635513d895a3e0c0198107088944de57d836715e144d65288367149d44c6547836715012af61828307157944b62338aeaa2333d0c792832b1d1d443618282f09d070c0c4774c819b4a3a0c09c8c80a1cb3b8c7088c80a1a3014408850cd895643aa864c0ed01de16ea16bc2a105ad42ae0de86a68fc745dc05c808f0fc5429e1768ea696e717345b94eaf8b7a11747574b6785fa18243d4485190a248525a3c49d16cd2c5658a845d162a11ac47949039206429c234845f168d2f7e53e8b6188c22a5a5afca8108c22a6a480c46708da240250dca1b142a11b44614a1b88c211944604a139426119c22e8a149427286c2308a12963f2f7c59d846116bd2c5658a8461163d2d765ae846708ba2cfa5aecb5d08c22cd2481cb611206118c59e50a791fe116c484509f904e02e2478cb1715860474478509989322d2a84ac4d10f9941ae24c8aa4a0c712ac83c505f8ba62dc282ec4ab209b4674249432581560c9281ec4cb096645da81cc4d10a6940c662b8ded1d463ad47618baf1cdd4096183832c9e5301b463147739e521dca7b0cf6104b1408624c849d16c9404e24c849d1509403e1b488089be710646f95009895a1112392c7251f1d3fce29a8725090110f626e843c9f23153c0ec8f908f03172c3c04feb8f9a29da3cfc79f0ec11b7635886dc988b311429b4da79b4e17d27eec0cf04ea406a7c8c5ef1b4f3e446d34fd38e2a1d82050c36901413e862be8e7b01710f768b983dc9f3f42643974f99810e427a7cac52b153d3e2e0978e0c9ee71574506453789a214da7b5c5d30c793d8635a873896f7180c3008b7a9ebf0a1c7f64f5b83ee141a7a7c4071fd91b7e39285348cdf19bc36f4f37877a0f72799c0fd08693cc62ef91c2944f15445134f2f8bca18a2796c5bd10153ca638f847e9e47014c80483749e3300b4018842a9e230d9c7ed4efd828e0612772c36709fd27be2a8855913dd3b7600e803106e92dfe2c78d2e93b718045bf45918b3616444ed4ebd85220cb275bce191dea32647928e8f175e3d0a753d08b05a93a6e301860115413a662e885cf147d3a5e2de88049d2b17442e78ac4920f0ef44834e93820640bc0d24e8586a60f1a519c5510ab228ca518c5510ab228c273dc1ad067d39967a7861e9ca340143b08f891b992dfe2ff860316fd372e3018dca9c9f0d4c7db445388a61c5c3914e438aae028271fc5bd22d5389e7c885ee9c471294210844323220d4c70fc05106ed0d36065834c9c373e243a74e13894224d2705c4a50842014c02784489c0b0a447d04d038aba340c81291d296cf12645b34dfd8a9e47343ee4df3883a2d826f8c5570e591ec61b587b11d6e1cda5b7c41716dd378e10585249bc315541b68d2e9ba71ccc36f4dcd8aba174c30e4dcb883234ba6dfc36d231d34ae1b68d2b0e1e10c26dacbab079136564fb8a25023a2322048c0d10121364e07f88e0990f321c39b4d73899e17347c94ba789a615745d34d438bd20b6a697c5c12325050638986710281326e64d8a709a5b08f463e4d2b8e6a1f72692c5cd0be1348e2048d1f8ab61622684c04b013108f6018801f0479340e269855d0a6933fe26886011c6d0f8e04583e299db0db40594a278aaa1564513423d86c20d4c11e4ce986ea13da656c4a112c9252e250894a993715745354c8d81663e448c04c878e2210d263ec3c717570fd45d54c778aaa0282634c35907fa0f1a632c99b134226742ae91d298bf3eec2754c4b810e3e0c221844506a6041c0194c498baa18f2623c2f921d531163a387330fb930be2de85bf155521e6012887890ef009443b46cd8d9a0bda616c02f003e04425fbc54f22c92fce388873697cb1c942414be18bca1492428c8510f0d211e2ff884697bf) (ReplayFast.packedGroup 6 0x46441e0c1770925005e011801716bd0cc626a8a09105e46448cd805102fa0dbc19884ca82f315cc2c440178046116425590b10b8a005c64d8179105e10848c8919b00a205dc0be836f05da124c2658c7d09aa1fdc198d13d22ce08e42b9854682f342c40118a0902f20f0419846db877a265a2c8c22b04a50f062de8b9310a20c142ac884709322c12198cbc7078105e65358e5117bd005e01190b102f2005c2c88a13162a1b6c58f855306611b6e26a84f71be621442ad85470b12421c260804f0db5005e01190b102f23f647918591002e2c7c5098553162a0cc62de884717262144182855d093a2be200bc4d520ba3c3c7659063010e3acc00b90050eda1b8436d819b22ee15cc5098547162a479c7ef8e8106621f0485389a28db7123c0c24591804642245098591163d19ae235846711a116462a985bd2026211a011c527004507963358c431f7e301a011c1e5157227cc2c890b103ca008c51987f315721ea46969145095605e43c283650db522fe03683b08f5316f483588048f0b108424981770891079685880231a5a079425587a9146227c443c842109262bdc0a38a6f14ba28b43c2487994de29741828aa315622ad41de8d028f5342c40118d2d228a07942558a0f0f5210842498177016a46442ad880b897a16223d4d1810eda1b843b08f890f5231942de85591016126452a4103a05e040a3d4c5bd0ab2202c24c8a668783280c7288a0083cb42c401181e513e221345378a5d060a2a345588ab5093a401a0f2c0232162172c2f7876d0dc21d847c485bd0bfe27bc405917503ca319477e41e593ca3abc4f3402383ca008c43c84ab02f228241e0836511922ae21e0c421105e171430487a909aa13dc2248df31c16421c0be83c1117e151a464c1e502f242c40118a710db60bb470e8f1e8db717d43b486f30ec616f41b783950db615645598a8114be1814396897b15351b6e17688c883cb008c8988ab903ca16464268a5f0c0a1564402849d151d079650f8a2f143212747ff87630e163f6c51240238b22171430487a909aa12ac0bc8a09105e108436d836509ee11246f98e0b210e07940be83c10a8e008c45fc5730b0e44da36dd0b1117e2ac452e8a6f0ba60c1472986db1f123fc245fc5911412135445f84f72126382c8ac48bf8b220dbc858817909aa22fc50390930a8e08944d58a0b860a1e024d5c5cb0bde1da437985bd14b2293c4c685591356202c1ec8f7b14a5281e1ca85cb0bde1da437985bd14d629842ac880b14ca25ee7bd838707b225ea45fc5cb0bde1d847c488bf1ffa277a4bdc2ed1a6922fe5038a0d12f60e5450582ed1fd222fa504d0630969164685881790b2228247568a8c941340143b686e114123ccc89a83051d7a464e4c9836713213cce531836714c128264f2836713c516464268591109a17fc4f88a6f151a29744cf83050ab212747024591a00a1db43708a09200a1d8c38589e5231e3ccc2c84a099dfa28248ba83051d7a12744c95175893a294277eca09093a298a504c559101516468c0876d0dc21d8c38586c91412279424e85910862105c4fe8e8122ea066c77e518f893a2792504ca09140e12747ed8a0aa30715b42a347f78046018c0f287f698cb0c1463249db844a276a784c3051d793ab61b38a7e90a73c244298eaca0bb135478784f700a23aca78ec08720b93c3620b8b3e9d673c746744d299a323c34698824b1d81346668c8247049e34a268ccd1904923aca8bac30505e545ce1818a4aa2bf08f41e35159a10e151a594c1f7165142268448b47a0c62d1c787513781ae02e2872c291044542c60bc84ab0362171434fc2fb0d3e186284bc1c50481424e2ad80b4a11337cc5a390638ae22eac8c3505f805a456234fc69f031541761a980329ff70d4c583c3ff07892c16583855d16093c761a984f69e1f461c26a8a111d9700740188ce896232c446be8c130266355a5a3c23d07892c465868c2b02723792586c12d025e313257fc2e9240d2bee2c384ca8e2f12b43dc417982f212ac38b4a6d850a090a502c533045d1c5e17d914e86bf0d7c1e24651a1160b6a0bcc179095a19442e28a0508921c5c2da84f6940b060c64d4717809617140bc84ad0ca211242d8842104c2431404a417f99323c9410c8ef482f319448a684ab0e2e11642e2817f0996425c02584f709aa05e20bfc17f193505e6328914d0e2e116483184ab0b8a182c25787a902f205fc2659097003e012c1e384f70b6a124a4edc55b0a8d1c5e8a686510a4e171438b84f70b5e135c26a87a902f229b45028ab914662d1c4ed884d1009281653689db109a28145188af714de408457d863c8e2f453402581e500621c5a57bc62520bd28165c98a0f15ee0c145024af78b7a1564405849d09322bda57dd02115f60c1458891371a5d29b62da905c8e2f453429385c50096079426c8b0d1936012c30981e5005a42242158a6d0392151c2e4855b15fe02d438b8a6e94db012c84b81e50c2607242e48a6c961b012c84b84ab0c161ea486d847509951c5e30e8717151929b65368aff95fe17bc55c4aff8ec21c5454d8a8f156648245404a6d94da28145374a6d9a3e2a3438b8a6d0c391c5e3c3878b0e2e1b8457f83051ca52bfe57f8b0d24122bc268fcd1f01693a96144820c9d230e1c7334c659d7a3192740c305065d394e4f88ebd133d)) (q (ReplayFast.packedGroup 6 0x8a460141178952113c0cd81a3099611cc1139103181a0e1c04487a9022e22a460883cf181e0d4c63e856d0b11045e19480bf0322069c34186751822440c08b83cf181e0ffc4478477091e053485842278336132c881845901121ea405f8329113e25544ac8227182230341f583bb17f206440d391210d150eee05f87ab21162fec06c818f034e1a0c33a814d08ee0f3c7fd8c0e844f173c3e880bf00f204cc1dd81a70d02089c2e78781016a460414087610ca61c541f984568777173c0c98781044f256c2588957083a1e7a0d1c0890f52113c11383bb006e0ca42b184bd1cae35846ab8d4b027e063c0d14563832204cc0d143bb897a395c6098bf9026a227a113c0890f5239541c880bf01121ea4227807906521b0c0c781a70d0a1a0c340864b0ac6303401b808d048a01640c784a9097a0fe472b8445232237146a9835f027e038c6e088a507760ee400a8653036e089c136823b1b39158e22780890f52158c25e8e571cc5158e6db86c3031e02fc2278329034e0e94344872b033602243d484a9097a0fe472b844523222c4425a835f1146229430d86271b920e0c1c383bd0ac6373a6dbc05f065202fc22786c3031e069c34186750d0202243d480791cae12f48c88fa51cc60e946db8dc91aae0fbc8de82e70616194a731cc1317f204d422688a29caf12a425e8445084a422a460c1cb21791b0e1c88bfb1ace0e9425e8d6a889f05740b081650d86230422783911cae398c6b08d6b074a359a731c4bd0d85395e361844f02ba05840b28bfb1cab12f46b0c4a91ac1375e124826f0525113e460815d02c2113c21f81150f720ccc8818dd7186507b627a81ec9c3b47847ef4dd782c23c2c1d28e5a9bab1aec14947b98952171c3dc4c3b9c3a30ec0998dda9ac34504222444f91821b0c0b2816102ba12a425e844f088a0e448a08d6717f60e946b5444f82ba0454194815d02c2230436184bd1caa35840288fcf1baa113c09a813f021603a460b4dd5a206399a227c6c302c202fc1948dd70d0a06a422781931ba9375e27a836f0c863e8c6eb4d6180a20dfc27a810b01b203a46b04e5580a2392e1bb802f021535866b08e4b026604d461d4e4b817e01e46b0805b032206a434286870c8619a40908dd7089a0e0c7318e5704e602926ebcc371c96395401b8d95843601ba6b0cc171bb60e946eb4471889a11c2460cd61087e01440ae8329022a23040b0815d021603a470e8d94918312a42e390b31f8e2302785c15d20b93a1601b80709c3b04fc09a8c169b2b02fc61d8ddb006e06440998e1d035135863618d61097a18c2460c08b118135860cd80bf02ca05840ae8089065210dc212914117f635ac01b813f00e21914343844f21163fba6afc3f51d091b0e0cd84a90b8e132c239843f0d860594859910302c205747e38a7f21621eac0ab848f1abe347c6b04d5f8116231a68fc1331e1633ee1d18d528d87066c25484cb087e42cc23991030652171c68f86191f8e1b0c0b2815d0f56055c0a984b1091e036467d8d5f1ac330441e78c0e9abf059405f8d5f1aaa41fc1528d949abf0e8c1e78dc099f7022c50c46c382ca058405f808900f2066c1948d671ad2358402f83eb0666357c67d82730326029436a86c30625433600d90cca163359c6b483a317f50bce14e82f29a3f066c25484cb08b2347a601c23b180541fe785907f1aa936560458d949b43036c8584d9f9b420f3c6cf50cd805e0dda858c191025a059401f8103820606a27eec3ed049e3f7283fc19120fe047a849c2fd2199422606681a4a0fb072c141820aa0e300340098fcca0d70d4c63e50638516084282ec16502c236cc08a8e6083db014c0f65051893e03fc21a461d8b9a157430e43618b6a124c1b08c7ca0770ac415a819902412eae33887128ae32eac2b88544a0731d043c450078b7a12844234ff185f20cfa402c5bd094220127dfc0531e39372e22e8dcb230105be0b781530042456a0bac17502b1195e02c86569e6707341074f23810a020413287ea9e3f146c7d347c1807203740af80c5029a1f040384cdd87d6113466e4f11810a0a0c05c4f0f87de0d2c1c54efd81ba063c0a641d3847e08ec0e985448cc300e43304335866a1862765c4d50a8d3ace2b785468de31c2c3784eaf826637d2756c0c700e51b0e15282e88c4317543618620883f036c20f84549d3b15041e34e53845614ea728c29d05611e7e3cf8814834703140d18e1da0e201c26f9d1ef0bdd37c614e83030561372e3b1870b23f5305660a84f6862b065c18a4d038a9e40e229bc54f0a6d319630392188fbb153c3ee47af817e1eba5b9c4a5233511ee301847a962b016c828431183260c42582c05b24552bde10b91ec94670ea401e8070946316fc6f84a2d89321d5a086c0511fb204322c1c5e50b0618a2509c49d1e21283e0288374941b057c1e68e9c9413035481d4a07893238fa501d1790be126ae2bd917a93470c6c05c497b83660cfa471cdb3193204bc70c48c9811e09aa43cc5470f421492327c0c10c9d21de182863c90e3125c6e547f7860a293a3f9c46508da21c23e0c6750c811ea617d81b122911e1618288e2802f453400b4625831a062c075907c8663136476540238c4a2dca00bc5270b8a42c4255802308b21ea464d801710ee0cc45188d2d15721e1443c47a9802e240c01147858842) (ReplayFast.packedGroup 6 0x140410a886a9a1b0b340954cbb801a09d406783eb00be448432e4cab8a020d1c1f9838e8a230bf47ef450b8a22142a587c2fd011e0632570c0b913561962560cac119560e8c7b84ac187360e7c65d4391872234323cfc79f161e0c0c5704abf860e0c1455f48f78f3e0c1c1828ac091cf1e1474188f68f0b1e144734c439d1e310c09b8dde99cb04dc09e813f1a99337e062906e8497337c125824719c9337e66f82491bd5357645e892101fe27926add1cb1b79349e6938dc707a6335a693c3d7079a3352688c5c5218d2f3e2e182ed179d33d60288112964b03248924b0188ba2d0256bc5c50b8e0dca477c27b2371004682a8b0500220e2a472c48702ad1e163c288e48ffb364c49e47eb860e23ba3e2cb0115ae0c0c5924485890a3fea219c41708ba10ca0c2c081010606143e287eb1aba1ff2436cf851fce3e0222bc22b010e020404280830116349c67a83bd029221b20b8c17108ad04466888081010620bc08881850fab128424e87d48ffb200c67d87fc9ab312ac67e48658c0618144324d538102021488a4d11893220ea409c559102521ee24e849910f5044641780270032044236fc3bd0aa21b7c23e4d07849609246c14d05829239721f2c08b07c933de74481331c1d31560978daa97d339146ac4be79a0a38cc0b18d6c97c7058c683440b9a22102a44ac081010a21be5f3886f17c6091c5f4486f8492092c62a40af815e01dc18f48198946124a3f3c86f112a206467b87e69a97021c042854a9a3f05840d24c79805600641bb4c5390063c8c11587f497cf2f9c629824f18f1343e018802f0545342e300855109421cb267fce270fb933f6303861899f70214043910692230dc44884cf986da1f7235dc5cd11b50a6635d829899e742e47874bb19762349265bd02b09d132562e388d5192a11ac5414caf899e38da64fc0c9146532562e18a9898cf07147df4c618a9e33fa501c5d114052f9613980c706562cba29ccc61077a14e42cb8be498c315441de84991fe530ee26d85469873176c7ad4c3781d60aba61ac5c705fa44e2618c1d9245130a616d916b2115303e2dd8525039a303a613cc61074a3b5a60bc01d21e1303e14482c70415300e2bf875e97f70c342e8888d039e40125c7c40707fe452a446c1f71ca1076e063826f037600ec123821b052622340ed4b2f822e086c6ea4ae78b8e182c2528618958f036c0c88e92914b125c20c84d106da02cc1de8f9e91130144221482ba3f6105c7f147e5861a0a7417847e1883a20aa3ebc05102150ee626d918287231f5c1c883b88183093c0608fca8fb315b48a547d782ca0ee23e8c16502be33ca3cfcb2f15ce0c34563462d87e618b2361c28704851a7e2ed81f71be11a2e1fb83968d13170424f872c8ac7158c0b1815f1a1d158e67e81651c79102e2058cd287770eec663445799b235ac0b08d7c889f35940b08d76881735e40b08d668777356c0b08d6e8773342c0af8cf88723058c71c41a783b22aaa0d1ca4303b2277208bc03b1b29040e0cd84a90b8e040c21f811703462e347f08103087e045c0d1819b171a12a42e38fc7034d07b6800813f026638620d3c1a7089e24b20d3c19b020610fc08b81a30952132c22781a7072207b2113c227027e04cc70642278816307a0d3c19b017e040c21f8117034612a42658051089e0ca47d28477091e30ec0c781a702161a0c06c8675029907b60f68226869f0d3c09f8eae83db014405f8329022a042c61d802d005e063c0d386830d12192c35f90cb07720eec6eb81ec844f089c099840b826a322a1ddc23b04820a1c8c3837683db07b401b813f0fca381a1dcc06d20be0d3e6318135183507b60f68c5285530e9475d42298422083416181cc8347113c0d1889c844f383460f83a51c11023601b808c834712a40cd80890b8e1a7a090c0e30241052e864810a822f423c0814105a3c208ea081c19b0952045c082813b0206132c72b8b108207045c082813b017e113c04487a9007e10b41948da10296040c03c84bd2206068c3d5812b211600b4113818f034e1a0c34486810cea192c36b8efd011a11dc12285591ff608a464b83cf192908a624c82a500f20af416082a9196e32841dc8228855301e41e78caf193e0fac114d0d90452194c1898f2d0fc108a6136827d0476319a113cc37186630e402f83eb057a0b0461a8c31032609f45c741a3865230a40d1818f182e06ac1e78c2683570ffc1a741a3817e069c3418675079e309c1ff888f08ee123c4448c16820b02fc2278117007e10b4194810482070ca421684731ff235840958c171856063c06e813b0205052e2168329017e045c01f844f027204160d586850cc6041208bc19b089e12a40d184cb08e6089c08b910301121ea401b8229017e0ca40d386830c96023444e806d0296102c6e18383123108a60c7819121621eac67d8d548297091402c910301121ea405f80790652069c34186810cea194c136889d1a3e1eac84590b1005a03640a5823b029a08a46cf84771ff5045e25480bf089e066c0d184cb08e6089c88180890f5201e41948c11181a017c1f582a917f2064408b81a70fae1f64340865304da0f3c60783ff226d0aa66089103181a0fac02f80bf00f20ca43d5908b216200b400d802f01b2063c0d386830d0219d4325865302960eec046804105520dda1ddc26d048a))) (q (q (ReplayFast.packedGroup 6 0x1cac016853f19920c4411d881f048a14c42b582a719a60fcc02e8cbf032a01ec02d8ed7060a413a188c2a719a6017465f807b032a036476b906d089a336402d83108a7f0a9c669805d197e01ec0ca80d91dae41b42268cd900b60bbc188c3110a4712fc661451d832a15a466586d919ad142e1538cd319b60fcc02e8cbf032a01ec02d8ed701b200bc01682a519963bf4105907d0caa41ec05b8cc90cea1cac177814f08ee47141e58cd50a6644ec2b5447b850a332c6648efd04321fa21fdcccf236e33221a2c3cd11023352153c403221d01ce1538072862b086475682a7800a07ea119d06d045b0a9410740a58cf61b5c35686770d2a06f4155822d03f60a4486c405d805e0a9c66d83fb0d3202941538cdb0516331c02e82871992332c6a69127203d017605282a719b60a2c663805d01e233041468ccf050e332417781bd19963bf418a80b700f63b5c06c802f0d261a54829867520ce08cc0a783ef0a620d121fdc2a719b603d40798ba31742142a153c2a719950d1623b83cb19a90a9e1538cc7199a0b0409542a79a9a00bc15383ed07e6335c7d18cd2854f3bf418a80f1198201ec76b80a5016e00bc7e28cd30a020a9a18ac0a5016e02ac0788cc101ea03cc76b802f0042009c04d8197199e3ed41448cdb17b6332c6638219062a334c6e7862c862b2e8c5d08392855b335427c9056854f449c7c640c7818e2f6a052c0a5199e41cc66640a58a46101c29180f501e62e8c5d0850b004e008405c80a50cf2148c1fd80f11982065c1a28cc701b200bc016851d054e33547cf82431f6e332423b8e54854f00bc2918bb719a60fec0788cc100f63b5c0cb8345198e017407980f5004e008405c851d0cba1bec83d86ad014a1b5433c80d9005a2e8c5cf8ba1069614fc12185851992186c31181bd05de0c5411685bb0d4e053c15682a7099a154c23d453f80ba2e8c5d08531077e11dc7f385bb0a7e1af27f3c62309693e7e02e85310a821af68558cc88d332edc669451d976e334c1f5841319ad029629183fb01e233040cb8345198e017403d80f501e63b5c5d18ba1014a1a641f583e919a6335428e90568d33148c0788cc1032e01ec76b8345198e01741fd80a5004e00841f380b90d7a47046618ccb0d322f6a1fdc021004e02ec7cf80b907f6335a291c021004e148c355c0bb1f3e02e41fc8cd68a47336c29186ab005e0e54669812b068a331c28080f1198201ec76b8197054a3f467c68e099a9a332a355c3f307e23822291c5230bd204aa291ccdb01e233040cb8345198e017403d80f501e63b5c06c802f005a2e8c5d085bb09b6090c66481bd05de148c119853319aa1aac0528679029e11dc7db46ab805e0f9c1e3452380f63b5c06c86ab20a619e432a814f07e60fc423b8cd31fa233521a2c3451fcd147e28f85230b753fbe016820c9fcf00b41054ed79fce09b4016820b1fce3fbc66d82811dad3fbe7f3826d005a42f27f3ccc704e2332a72ec40719b51b4e0188394822f186c6618191054a02ec665828b0266333415d8ccf1cba0cac18986d30a2a190c8ee81169fc704cc0c880d9000646d46e390849f9f0fb414090669afb066465f81971af93ab610c8eac940b031409f807084f709ec5024fcda3ce331a582cb0507153e7e0648bda9ee3161c66d40c7818e332a7add0f319a13c2e8f082429dfb031c5ed4ed79ace333a757c51b04193a4e25484489d130fcc1f88cd31f72335208bc11719893a0e83e807d1991399e06486569cc712fc25e80d69cbb09cc6654e5789f215a466b8283199201f4665805b04da194c34086d9898212f46618cd9065604d40d445698506332403e8ccb0516336c02d826d016e033c1f6865d0caa1b6433a85650ad214cc30d8cd5096a11dc2478cc1236a3956177814e824b066402d82ab024a419c8368695001e0802092c00900160492728c2891a1a331a722c265048e086c4be4e3d9bbe06a271cc32b0ca61a0483d86d7054a0b0486c8cbf198204cc58a8cdf01b2371a166c191032632fc1668cce9c6709bc12382949c4f03cc8b24e0999aa415c6694ddf826635aa597c26f048e428c5974dd78c4e150440c84b49bab33345ce8cc49b9f0e8c1d28cd71b9312f466c4dc782ba054a6e0c19304e6194a6dbd1c107d60fa41f68cd319aa336c6d5c51320ad36861ab91ae9b3f018c5d18ba1022e01bc6628035038600f4019835719a136760cc8d95999a0b0465f4d93a11632fa6bec7ab19812306136826f04e209d46648cc71182336a6b7cccb0436033c13a91e7052a091c6644d6da3822f6c477821b007632ea6b5c127197d32ee064807291df0e8c5ed474d850e10042a083c70062090a35cc24721a91abe6868cc70386033c3a686e90e560fcc02f830909f2479c8ee8cc90512477c6678199197e083c1a2c2c119990c261d18755214232ec1a28cd4852f14cc137807d2356091c35790530db21ae432a88ef06120a5a6b3c2bb19991fa603e87e89ac346a46644d4d84322f6a686cbdb04ff033c13f8219074618b2435c27100ba3f3480d81b7037a09147ef8cc88e0b065c2478cc0849b0004005824c868b0fac382874d0dd20e341a28013068e21ac668470584ea033c1f585650a6234341c686e90e0a103a686c34518f921ae13a83eb1ff631f4247853119821efc0cb8195198a333c65f8d0d198e) (ReplayFast.packedGroup 6 0xe842268125001a0042092c135074206442268b0481f30fac1cd90de81b3334c66384071a1a336a04ec6d31d5d01ce6658279044a01f403982cd018a0a9403180590026027410d8ccd198a0b0471c81c3197e0f9c06c814f00e203e466880530249053e1f38063002600d401e8cd1024b3c7478f8cd507de334a06cc32b01b103e61cf8cd30a36442206cc0130c7e1914368868721b2029666f8dc71981027603982cd054a332c77e80131ace333c195809d199a0b0416182b9197e367c7f19032813b333c664808319820bbc3fa40738266365202ec3f319b209d477e83a500ba332403e8073198e3534316407399b20e945ce8667199e0b0465f91c7089a0664008405d84ea3bf402e91e71a9a331a033c4d509ed01761d2862d1f99016e0a98cc0808b0d441da40258026422a010ccc317b600840128cca804300840098029003200ac0438cd507de334c2898c58804b04cc04e80a30026018c663875b175e086401282a5199e01d485b864506521a1c71e402199862f6c665916705160a346638baf199d004e01782a719a6004c660802107ce0fbc0a7402180ba32fc76b80d90042009c0338073008a336c05284070172016c8e08cc319962f6c099825e80b70494039804519b60294109806701f2331c1538cd300ba32fc02d8ed711de2f6c66590ef03e61bb437790270c920c5408c807483e70a9c66988ef008a336c0338407002633040178f0f029f08b466a412581f2382466340c78432332a022cccb054e334c07c8cc70a0201cc109806700ba32fc76b8021004e353402281911986430c5ed827f19ad01ce03380f9198e0a9c669805d197e3b5c03980c7029e336c2808125199e0a146658cc91a9a39441288cd70d361bbc8eb8cab19aa3e94668414f80ce03e4663805d197e3b5c06c828d050e333c6648199055642ea039c06701f2331c0098cc100ba32fc76b80d9091e335403f80c700e6336c1468ccf03324292039c0c7002633042478cd508ee019c07c8cc7054e334c02e8cbf1dae140409286e7199e14cc1428cc880cf031c1538cd300ba32fc2268cd900ce0644291406781f2331c1538cd300ce333c0398285051a332c6648cdb00fa06f42808d4d19cd01ce03980a50466336a039c05d197e03e46638073023a0a940338ccf054e334c02d8ed720ce190c0a78e0901f2331c02e8cbf00b63b5c01687e919923f7c8d4824506524074665414f83ee0e1c03a8bda80e7019c66782a719a6017465f844d19b200840138313029e336a033c2a719a6017465f80f9198e016c76b80d9055607fc1898cdb014a419c32a8b150c861a5410083870712019c0398bda80cf03e4663805d197e016c06c81f30c5e019c5ed420180ba32fc76b80d9162a016c83386950dd203e466382a70402334a189c1ff01f2331c1538cd31dae14047e88233854e334c07c8cc70a02156c0098cc1005e0084013807d00fe21046648cd507fe123c1e580b9218a150c5f041ff81f2331c0098cc1054e334c01780b703fe01f403f8cc919aa0a1c24783cb19b612d42a1850117c221020ffcccb01f2331c02e8cbf00b63b5c833869503fe336c1438cc91a9a407a0ffc2a719a63b5c2808d4d03fd03e607c823319963bf402e8cbf0512333c0cc8e56846703e41418cc90516336c03e8ed719963bf402e8cbf00b60a2466781990cba1bec1df86530d0241ec36b80b701b200b41c78cc3065608cc0cc84b50c3606a408e8312877f004c66082a719a611dc247877d19a90e3e02e8cbf054e334c1c7844d097e33621c7c0f919963bf402e8cbf0512333c0cc8283199201f476b80d9005a08ca07cc013198203e4017801b0042009c0168ba31742082c106850f13650c461ff822d891e0f1208bc4f904190296016807d00fe332466a8541048501168b09071071d004e665805d197e045c66380a50556333c15280450026336c3138326814b332c0228117198e0a9c669805d197e008401380a507ce0fac05c91c117b61d6c66140a5999602946678efd0026336c02e8cbf032a01ec1538cd31dae0364010802720da113466c814f9cc63ed2052c0451dfa004c66d8117198e017465f819500f60a9c669805b1dae0084013802d014a195483d877b0a7e1be436b844d199233642038243017214c42a08cd506960efc23b90c50c3612fc189832b198502961538cd300ba32fc010802707ce0fac05c91c117b62ebc66140459dfa004c66d8117198e017465f8195054e334c76b80d9005e02dc1468287199e332415582ef014a14fc0a783ef08ee33541e585810969004e08b8cc700ba32fc0ca82a719a63b5c28083f30026332c77e822d17b60aac23d8cce8027084c1538cd307e6045c663850100ba32fc0ca807b00b63b5c83d865d204e1bbc1168ccb1a9a01145ed8013000a0e3c08e9048845b0a9c66983f300ba32fc0ca8ed700f6016c32e86ef20f6409c08b8cc70a02036458a82019f1a0804009838d00da2f6a109c021004e1aaa08bc0c7028e0c4408b802d04260a0c1448cc9199e332c116853e84270c447f74117854e334c02e8cbf0042009c01683e707e60fac66d8cd70516282410980b9054203ec5ed8429022e4312188c02d06220a246b3820a8a17189c8624311818e332c02e8cbf09f2333c28a8cdb0a1e142c02d82a719a60fcc0ca8ed700f641ec32986810a3a)) (q (ReplayFast.packedGroup 6 0x1c0558bdb00d202740c88cc3238201d431f9041014a334c13f8cdb0c4e0c8a052c007004a32fc0c88cc3238206546608e09015a02a40538013014a0d1466840a580a60d4401981b703fa13e47d34075800e009465f81911986470405d8bdb146601d466888ef2206334a04ecccb1c12009465f8007017602b45ed80590ca6419c82487c30c7e1a54002807503fa0e1c27c839719a501a60128cbf000e02ec5ed807d013e33240fc866c80bb43cc6694035999600d45ed805d043608640e68cc50386331a02ec00701762f6c02c8025197e333c0cc80c720ce1a5433486530d0218fc01a80ad0232334404e8cc70556488c7c68315014a13e403481f300b9027601a8bdb013a00ec66281ff8386001c055820a813b00d40128cbf199e06645ed8059000e02ec06386530c7e046466880ab002641246ef8cc30f260274662411997b600f408c40c7806a333c0128cbf000e02ac054801300fa01fc000800b199233540638cc5038a3efc66881cd023218fc82081ff0f26331a0ffc2ab03f5073600380ab17b608641058cc68233001c05d8bdb0026081403791c10399031e01a8025197e333c5ed821b018e331c15587f0818f3a0c01acccf006a031c663409d800e02b404e40c7818e01ec660807f19aa01f46648007015a2e8c5d091e7199a143c2f482b90b7612441af40c7854a009465f8199000e02ec0558bdb00b2194c833863f0d021ba433480a5018e332c66882050436331444d91dd19a613e407c40a5804a32fc0cc800717b6004c8e08cc319960b7419580a4818f009465f819917b6016400380bb0ca618fc05680a9014e004c5d18ba10812332c06b8ccd05720b0c0328cc5013b35b478f8cd280cb070c6d04035804a32fc6678199000e02ec5ed8035018e488a02ecfa719a500d61528025197e333c0cc8007017602b45ed8133198647046658219006a33448798cd307460274000800b22563ab201ac03d040a0ea432b863f001641040fd400780ba334c201805d19a62f6c6658007198e086401a8025197e06646678065236e33241388efd023218fc32390410d7e094414a86b909f20914662900b073104660ff8cd700ba334c5ed8ccb000e331c10c82051eb500d60ff8cd7023201746698ccb000e331c1388bdb04323bf401a8cd1007a0ea432b824d00fe0ab201ac05d19a60d4402e8cd31f8a046402e8cd317b6332c0038cc704323bf41fe8cd500fe0e5427c803510d6333a102c03d075232ea0ffc58700ba334c10281fe8403064466141ff83fe335466d805d19a60fdc0328213040246dc6648533000e331c08c8ccb04e22f6c10c886904a1084e0ff8cd500fe017466983f7023201946658007198e09c45ed82191dfa084c3f4803507f5084e02e8cd3040b13e434540358232332c0038cc704e22f6c10c8efd002600d47c64201999e064c2608cc283ff017408dcfb919a504667448cdb00ba334c06cc51323a101ce1528013023235aa030c0130236364a02ec05d19ae3dc45ed8ccb000e331c02e8cd704e2086477e862d074a372202ec37f1996001c663827117b6086477e827f01b20e8c1f58cdb00ba332404282870172018465f80730f1e027602c865320ce195c877863f0d2a001403a811d03f501ce0cc809d199d01760038cc717b6332c13f8cdb06fe0364009805d199e01cc6c9809d851a004c5d18ba1032a06446608cc3010602e4627861902e6121c0ac4073800e331c0de807d07d62f6c1d18ccb04e2086477e80590026194c83390ef0c7e1a5403a81fb023a364a02ec007198e06f403e83eb17b6332c13882191dfa01640098d7d20ce1a540fd80358556364a003c0070516162401a909b19a500d60038283199201f41448ccf0516336c1368ccb1dfa2f6c02c83f3006a017466a8d5f06a63e942988ecb06ee1c14029907b198a1ab48d5405d800e0a0c664828b19b600d41f98289199e332c77e8bdb00b2017414b8cc480bb070c8d9403597b633441cf8035000e0a0c6648ccb00ba199c7228cc480bb2f6c668839f007a00d4003828b19b60fcc1418cc900fa0a24667826d199601cc661809d0436331466684c900b9027677e8bdb1b3a195a01ac0070516336c1f98283199201f41448ccf04da332c77e8bdb09f2143c102809d19aa07fc668803d068e0e7c01a915283ff0ee46af409d99b6332403e8bdb076e14cc1a5854d006a27041cf8cd1236633141328247130900d627c83f31dfa2f6c02c8013043633148d98cd1073e0e34374908b20ce066465f400780c6332c77e8bdb00b2001c66b905919aa01fc04e8cd3006a0fbc1a5821b0b0e33146668cdb23ba2e743c982c104ea13e46678cbf0332419c3748dcf071902760038cd700c60fdc05c802b0a3644ca01ac00719ae018c1db83f91e2202e4664858719b614cc2c385491005001e6658bdb17462e8404e8cd307d607fc27c85150a32143c66d82750402001c10d8cc5199a1abc5ce87930582159466782b9197e14c42dd81990c6633541ff848b1f31001e77e8bdb03e600d4003803d00761d546688cc50dda13d40e186bf218207a2100cbdb0c7e1b9418441ff813a334c6658bdb23ba331401d821b03e6191c35f8d6f1cba204204ec51b013907ce1d18cba839b377c661414f842e06e401d8cbb03ba1a3c3234125839a0832008c27520cd00361f58191026a) (ReplayFast.packedGroup 6 0x1dca28fc4ab1fc914760cf8e808a3312746df44eb80da304a266c5bd108d12462338ee4891316fc26785551f761f32243c4cf0f9911ee24f80ff0c7210ca1fdc5c723410f9e0cf8f87016b40dc74040a981522a2c24e8a7d06ce0fd455a80b5154212c455b8dcb152d02d60548a8b14fa0d9c05a84ff0e221dac1fa83e7156902a605a80a9097a12e41fa8ab507f611ec49c87fb100911ee49c8a9714fa15545548a5b08f62a840ab81490a4e2abc3458e9088f72dcc57391910842357c42d849287f71fec05a80a9097a104425c841307ea2ad42de8843108a459c1fd8607096226ac61a8aa113de12648e48a47063a220a1fdc017096a2b9c1e0d1910842388c1e040b588f62a5a054c58907ea2ad42ad84870152116405a8487015211641fa8ab5096215d45508a97155e10741fd448787ea2ad424a84a90956128c25b84bb151624e45508419152e11741f387630e161c848fd84331efa283423f40b5816a2ada054ca97108a210c265855b07ea2ad42e780a91516117405a8ab7096226ac55081af11ba17cc49c40a98ab60fd455a847b016a02a455b447b87ea2ad423288dc815312a42e383f5156a210c42284b119fa15d44d58aa1152e2abc20e849908f602a446e89391f0e1d8c390847f0292296a23dc3f5156a11641fdc3e71fa629f21faca7d07ea14b455443f5952e14ac5578387099e0da43e687370dea267446e8463117d0f9e40a8a9680d301a47ba43dd85f20cea1e5ccf7191d030610a80c0877f134c2ae850684b3022c25086b304b10ed62f38650871f16fc2e08b3687130e24230890087130e24232846b16650e2647c845d11f5092e21f8fd4811302241258ce286ff343c1ae434583ee047415a431580a23f5a16dc2d905b60a2409243139cf237e40998c6a86130ef4392853485bb133c67642cd8ba20ae62de8bb88567181414e8758855b13342c68e590a8d02a630b80ad015602a4053917722ce132a155c1e7211a07aa153c19103490a6609d9088852f04ec873429582721f02141c51520c5039e2ec87150e76039a12fcca9079e329a128c7db1c410226044824b1bd2093c701424d86ba3f12123c0ab036908ce53c822d86da29ca109d1e504260d9c4df421386da4792105c937151203fc46d420581a2025a100c56f0ebd07fe181830d163907f61fa83c483f704ec844902f21cd07e606e86608317062c024818883db1d5c2c984e8839b0be457341cb86ba0e520dccabd158905d60ba81b91882085c73b41b98436085461f41759cda30f410c8e6a82e73d84275411f953a265c4f48751153d046e181819f140504663048618822f15cc88940f98b263e4a071c19f10bd031e017801f0215029654280ff1265027e04383ff01710276471809d1aa204f4610409d826e04c460340758b5616e416c4073a2aa151a037c2fb230901a656083a91965019624c8551077a0f743f0406380c60192030c1ed1885017621085cb2322112422c836519fd016e0719090806b0c3414e811d08ca0aca012c45d0043105c1b6849d0861004e07581748023032c008400b8f0a239c183830d11d1002617d833e800f013478e400582a63f7c80184a7161d000e00188c11995000e00380031b6e000c00380d7000a3354004811a800b009465f83f1000900260128cbf000e0fac1f98cd7238200160108cda800700d40028cc70006359c5ed9015198a086c6654003800a331c01a8025197e2f6c0018133199a330c15d90dc8007009465f80030402000c03a86470d7e18fc3728025197e06546608035000a331c665801300120b1c167800b19a6016c662805d1992072c0a98fdf0a2209aa02ec007017638ca02dc007238202ac05480a700262e8c5d081c300ca334408b80f88017001c0128cbf032a33045d18ba12212454428f4009800e000c0128cbf032a330401a8005198e332c05d80ab17b6004c0048cc9165e3752004c153035a46a2001c035000a331c0048025197e001c05d8bdb00b24124001803b162a331415281fe8013009465f8007017602ac5ed801317462e8403e807f00f6027c000800919923354660806f0396054c31f8fdf20061994244811f161e0cd487e4005806a009465f8bdb002638240028cc500ba19143438ccd00160ca419b8cc30322337c3c1815d00f6016a005cbdb000a33140dc8007017602ac01a8e0900ba18fc82081fb054a002c6658b2f1ac1002e0128cbf000a33140dc8e0900ba18fc82081fb199a00d400380bb17b6016409980731986194c19b800a80bb00146628bdb007638240128cbf000e02ec056806f0266330c8e0820503e6017466840059c12009465f800701522f6c00980690266330c8e0809d0c7e081466880050d361a54377806100fa01fc6648c6719a901865ed8007004a32fc0998cc32382081466880bb00b2419c030910319a60e8c87681f2800b38240038025197e2f6c03481331986470404e863f040a33440298005006a333419b91c7106207ea002cbdb040a334400380a9014e004c0db8005006607cc1a88cd2813b00d45ed8025197e01a4666813319860cdc7048007017601640098ba317424104005865300e6065480f8cc11992054c3d281730c31002e03e800b199207e40fd40699c12001c05d8ccb00d20ca414c8e09000e02ec5ed806f00ea000404e40699996382401a8025197e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a516c82722ed283641391669413209c7da4879904e3e0a40ac8151c5921c607f88d0902b17ec70a4779904e40f2326c64d0b111dde7dc8524856712c415947278a321dda391c46b15411c7e2ba852e8d4f090c36182850c51185626d8878891708942a3447da452122c39c4419904e1c8a1c7c2850c0e074c1af8e1c856729cc159838f14f2106453b836d0aaa12744528a8b0a562d5220cc49d0bbe15bc1e891710c220a14527847d083229da23ec36d0aaa489453d441988321cbc38f847d08fe0edc0a481d30d4e24b2308d11d145a3aca1e8c8270c7615d42f2860709b61f641dc8b8f1f5e0d7c1e291b717c221e4607801f1a22185484e858885670e3c50683d1056614bc2f285750c761d7c18d858f0c222d2c59a8b4d06da2b2c268829d0ba215545148f0d196d18462ba875f145212643938b3b167a2b241de84d1053a1744308912e8e970a742e8874a8e4f209c31d831b0aea229443a8723a2ce16222c7c4db0fb22e3c7d7858f0789184620e8b3285670e3c5a48b3716a6126420c861116a20ef41598b4f0aea1d7c5578acd08fa1c8c3b28f84856710645a984d30b9a1b7c2ad875f155e2b3415987768dbf126436f46118ade080429785e509b61f6431d8b071f5e0c6c2c7c0311bc50f461c78a2907a22d2459a8b4d0aaa12743ab870d004a2cfa1e8c38f145212641e885550c22205459d8b3d077a1de4393847d0b1e0ae240ac36d0aaa22945ad8b1f10e11d261de88148c230f442aa8499141a0e3c5148749167a18443678a9716721f6431d83b9076e0c041128a090b360bc254bca2917611d262b783d106e6181c1b687490bca136c3ec863b1f5e0d7c5e78c0e8e930f441c7836d0aaa1264514875710e21ccc9128a9687a328341c78b3708320f447ce8b5087a32d4c20c84990ade2abc1e88b4f0fb218ec1db830108fa1d248b443d1893217341e88aa8955f2c045a943d1883212647ff87630e161c8427f83d108f92aa6514872d0ec62c042f74a0d95de2bc45768ae906da15545068870954314645ee4a9796ae11745a14a8b945232ba53ec0990f76012c0334a5b967a0db45a94a3389aa3aca290c8270a4100866768bf3004128b62708b06945318145274a0d95d611745744a098c063e6a501ce272115097e12f8bec938312a423a49bf8b1616546f9499d8aaa2232348c2fb0d2124e617c92188ee711ac07f87729207363460282171b0524063ca8ea91dce086c63848fb8b8e23e62548cfc91df070404a48e989460462473c4a5231523967c58da891c7307410a8c1a844f05d4113813f026a0d3c10a8c1c91bb085c6fb48c190de34a409b8088913711dc0a6488d8c0628b2445c43f21a117862f085fc90d7320c5c48c8a90d3105c91a485b89b615fc5f04847843631d20aac42102a921162a2854b050e04122d2c2850b49210e75a85fb1d8113b626784ec906312b422548158fba203e8ca8d028fb71f6c5f448039006058c0b08d7a9007000c0af8d128173020c05c47db97ce05940af8cf08b4305842d04591894612a4215448b8d6a1642214c08b00050d7e24583ff06bd109e254844a806710a4213803284a31f6c1288ceb07ae38aa3fec62909691fc61f6840e8fd310ec7d947e18c6a33d427b44ed8e6a1bcc3a084ed0762085c28447c3809607aa3e0c4130b11138e2ff8605162509de0de8277045d08de27182370a8d1e6e62a8c8e8803100474e4799810a1e6a3c9c9a10f1f07644f94785898216223c1c49d19591df668380028ef701f4137906682e7155c14881d902e51dce24e836d190e33b208ac503022a239422246f18aaa15645144309883a052418443af88b63f6c37883ae8ed70bf449d475b815a06d23acc24d0a491d56301860514a91cae2df8c608e4b1fac57945f38aaa17ca377c3050ddd1c162698c388df7086410946f9826a2fe237ac08104c91bbe197903720091bb63fe8a8e8dd31544803428f8cce0a3a36cc6d90d091b9e02990828db319a409046d7814a235a36ac8cd01fe2942369c8df127603fc54646d1a2e6297a179c30305e51afe7c491d28d7b16dc16d40b5816a460235cc2f905d909f6121826484f309f413c8ede8b67203c13245a58b5a16942d985b91e151ace07981268d5f054c2494453883a114c3274639831e18e228cc5550a310efe2e983be852b063c14a400d819a0032356c5e302551aae17d8e7a8b23154c2c8464f89321f822d0c1970c9d14fe254853e839716840e5425d84ba3fd2353c60921251a6e05e8e84804717b4011469981a6455a34ac54f1a551a4e2568c4a8d1f04c458640238b96008a33dc2f904d519e61c489028cdb153c622466186a20d6c22444058a8a152c20287988cbb03448ab465781a2222a323c04f1fed18e605f8d1e86bb042c087805116e504860ca812085a700bc09382cb05a60d72046c249011901a60348ac1074a0e841ce8ca880d301a431c83ab074e32c231ccf6d075a3292034c0691edd18ce9068f52839716a42db85af039518be0848107087918b614482108c430d441bb45f38b7a1d5c71f87330b1a1f322e0c3030a8516162ee8387099e07dc28445738bb622322b5c5750ebd15a608e8568844307dc11040e7870e039a2b4c30d053a1882103c20703a9150e14e8d908a7f11cc222453588e603d684580e901ea18c2291c49b0292) (ReplayFast.packedGroup 6 0x1a843b186c9068a29c42e08291110a07745278a5900da08822e0c69f118a28042e08a208d3f134c0fb869f0a1227e41c389fc94e300d42f682330a4e0d142e885ef0ec61b244bc888513191f468318588868b17442f787610d821d8c364898f119e29343e88a6b053a0d12119c4ab046521562568b5684670bf45ab4035846600d42e885ef0ec21b045b78a92846708cc3ee47e99162076445e47dd8ba217bc3b187610d8216f468587e88467174442a85ef0ec61cc43ee9095046521562e885ef0ec600d43b086c10d9216143e881dd0b82277c7c8898c8b0b0bf43dc403594d217442f78a650ec21b043b4874114c2263c4678a4d0b0a00d42a18a6b10aa29c25edc6011d2d26fe4c781d913c114de115855d0a6d1a2607f849f137e1a225b7c8d90b82295a3f8c60718691fa6498892b113a1704494435b872a0d6c22140cf819e1fc2046c0bd011903e62c580f886ab0d543f446b3805e2dba164c2c90d65030613880c083db16fc0f64bcf8186434a5dcc05920912a8617d8aa08c1b101c6eb40f98c1a03e20fcc13d03f12ec60658dc08a73126429c4b15a052387234ac49d0d29077645e88851199048e09181dc91e711b447948eb91d6117489648eb91d6119457a4b138b561d621e3cb13162a0f1a5d1c05106f523ce23088f292a712844a94ba1861a294a5cfc49d15112e760938697084a18c2291c41d0a4525be250896e92bb12844ae4961893a25824b1c4a1093a258a4aec49d12b92b4e2e785d115a52b767078137191d23de2e885cd15b91e7e47b879e8fa302a45328a5313ce221451f43bb87761f445f18e3492bf1274250895e92c312844b04b8f8aba02a20d6c0ab035a0c9c0044967894212744b3494b893a252a5c4c49d094224ba49fc49d094224fa48bc49d122d25062508940970323642328a929237128448d4b199632098a5abcc65002d2d56068826696a712844964b51962646425a7c49914ed26964d289a09697034c133496f893225ba2cac59508612d264d2861e968b128c3574b43864e0cfa5a0c2ed23d12cfe2e785cd152920762f3881c967b06cc7f8418d8096013c0c64b3b863a15f44414b3989563f8248bc4a1122d0b6e2d485b70b5e16d42e2908f05b52cde055915686670ccc30c4073a3ce01ca59ac0ab20892cce2ac89e6965f154405449238ab2248a58ec55913c52c668718266962f128c30c41e98062007c0f44ad18c0a2b4203ac07502492c561ff8b1283a7074c2a44b1388421294587c6af01d6124a4aec49912b92c362e3860b084216ea584c0031a0e35c245bc46108da22da317c4ad0b6a18bc2224b059c2e04cc64b47c384c61f0c1334afb8822427a444c88908892bce203875e84b3156412c4ae38bfe18045c04ad18c022c224a4c4a11291255e250849912ad2b1e0968ac695870ba434847df8fbe29fa50ac2f90231281e2aa84cc92f728ec3bb8a4f0fd70c345c947df9476293c3bb8ae70fbd1dde0b38a808e4b0c3470d46cd836200220ffc6cd15861b340ff8ae28d9b1c9418187eb15a10ace3bb914a82cf0acc366816711e312a42398fb111e20ccc19c88fd95f63fb2478c60721d51d2e590899088fb478412043f58b7e38da0b3ca7902ce12c45278a610d9a177c15985c7071e26444f181d9052211f41fa438f8ade0e3a0b3c2b30d9a12c453b8607186a24b40b38a4e8e2b177c3084167829212c4250860708e630d42ef8a6114ea234420e819f022a184423f85351b6a02a439483bd0cfe39a46ec813102cd18462b78e3b22e2184414284188d9b29fc53c85550d9a12c453b46cd949e1b344968715083a29d238ac5bd1452148a366c2b30b8e11542548fc914f212c417d81190d9a293c2de8a2914ea278c53b80a9147610743f784d10e961d1a366c2fb10460c644bd875e89070f442974479877a10740a486cd090511564688455094229fc53c845514c215542df8a29033e1cb482d876306023e1c692863b16851156582892d14fe2b9c23c85d10566171c30381c11f0a293c3b187610d921b0438a845514c217047c08a1504562d1222ac2a50566171c2b784b115e616a42a382251f022c5c4788455163111e647e82b30b8e181c0e08a3b0bce2bcc53f82b30b8e181c0e089e3149e12c484c822b08f21d8c7c38499167d11e636487450a6e2fdc2ad888306020bd423c8a7691fb23f430784b1140d2c16582855514f12c166178a290e5a1d8c53f8f8714e92c06506877895e715bc258838fa2e20e3c3084aef811204dc4374aed8e5e1d0c29b4455883a11521a7c34f15da39d409b8ddc95db0d3c61e44fd95da13f41e783cd1a6513f67a483d71a6d097e12f84fd079a0f5c5f84aed9a723d641e98f4a815f0c6405789a28fc70c6c3f14aeb86ca20c2573ca7f15c323442328a7491fb2d4c47e84651681281e5148b5316822d242e78a06959b369c0544acb9ae629ea3acc5b50b721d624bec24f12f925ee4bd89aa958b18ec297477989561de2413c5cf05711e6641387988173209c05c4033904e00ca323c8270c8d101641384048c5f209c317409f904e027a21ec8270879045e41381169583209c82c4007904e001a55bc8271f7d2ad64138ae09367209c4d949a3904e268a4d5c82713552abe4138f1c9553209c8ae47e3904e1f8a550c8271f411a4e4138692952f209c8db4a8b904e)) (q (ReplayFast.packedGroup 6 0x1b742088413134613041a0414f86de1eec2f682e9072a053c2f5cb210bd51b762c488630db917ae4c889791336244c4ca808b070e34d20a7d0631015041608d8a7d0bda0ba429380670952171467d89b9020a23142c3877309823b2c21085eb029d23162c484cb0f3f06cc08b410580ce26e42e284d519f6308c2f581050b0e13240a78eca820b18240bc810514462fb2151c0c7078d07fe2668e970c0a26d20a7cb150681046e08d8389023611644a0803513fe0c8412284d50c12171427385ed187a0b9446281ff23222d447dc85270bd62c3486482a3046e161c0a741ff806a23142f682e51282046c03389ff187a0c8412284d509ce149c3b987c5029d00ce7ec8edd06ea00cc5e5411b928220042f6803500ce135417285270f8a046c1908f431eaa06e60dc81ff070e1e7a08dc0350bda17bc3b08f89118a0b944a0880b0ab62c8408d4941896200d403389410069046e5a4811a93ff00d42e289ff166e2d1c01a49418ade250259bc0350c120bfc1fd497f8c1e25fa4ffc2ff11d125fe4bf91fb132925fe2ac897e93eb15644bc49b98ade12c44a045958b2a1cb21f1c4a107c526a633d8b370485053e6478eeb1e823b0c0df814e8c9b025c89f864c92e3135476e807308ea211a4a0c7730b1122fe64c8ecd04363c92457c96d115e25c41c388be8ee7161c7d2918688d71dcc235858d0e4d1f7680287610b9617fc3ee82b913521fac2ac89f48fbb1f743928940935315644ff49838b9617fc15c88bb8aaa15644c1411b9176247c4dc89a9023626d2620c91f0936275261ec1b908c207fa4dec58700d120ae1b3882a9377020442389ba830b06143fa49bb9a523c8a29cc22b0a7107560ea85ba916b423c16f45498a9209020eac1d510f109de80f906504ed11ee4dd8915137a22d423d89c2984716d427b843708e9261e48e808b130d30861bc8c6f042a321236ec58701ae26aa159c4db0565094e12986dd1d792bb65769228982b189c20c4c1196620ef45954539829214e22c1c31b0b052dc60558285163117760ec83988bb7176c56a85d915bd176e2ed85dd16e1302e423907d1a510e460f283910f2d30162688e5297ff15fc61d8f2f046a0c7a5fcc65d04c92fd663e8b0e97d316a45f4832297cf41ac8668b4496d312a45f34a5b96d2296a2c0c5e705b3422c16c456388e63ec2227c563089e000a228c0c108a107be7cb81ef0c51152611d8fdf016e16043fe44e18a8e152427083c4825b04b46114baf9a2a34c45fa8d2119de2ebc69f427f9a9234c45fa8d471a8a09fc69041f3807607ca5fbce9f1e0e32f47188f3b175e3da25f8c77d1b011226250848897db045c2a34a2b8aaa28aa5f4c28d050a151a5f3d0c5176d2f8e2c683988a0f133c2834be1853a0c0c6ba490d845624325eed13f0f8128ae2ac8a2a96b716fc6574b1f96b60ef45a6487589aa075443a425f893a3782128cb1f04be04bc12847c5a0ae43842a241d3a0ae074c01887c4976f06d42654ae5824e027256ecadd09920f2a55ec0d7213d1f162708a1083731f140dc830d157a2b9250ec55514392da61b4836716d128762ac8a1c95bb2b747a14b178c162c5a1ccc5bf18bd074e1cc8bb720ae02dc0e94a11942215125e5c3c316891e6e3cd8e0e96eb10fc08643bb8776483a5b7c3ab241d2c26205920f073e158c0018b0902c235925b5cdb91b7a0e7c6e14b579816304258fcd271ab636ea584cd77073e35e2570cbff042a300255ac12f02662c22538ce2f237e30aa51ccc8b1e720e8c79a4a238366035a30ac56d0c29288626c84f68fb7270c48a900713890eee3ed8217077528062508a30870b06fc1c249fd9f7247448c348c5a0fa0a0c76545438a8631aa45bc8b7118927e62548fc6906f3bd409b8df88fe720dc3f948e598de0e74636487580ce2abc88343859eaa0e1464c45439dde0e8c77945218a8e15240438520839f17bc0e78542908f211c8fa91ff18c5211e77488471d5521ce6318edb07463b62431c1b313552036406821911c920366cb812f1c011f4e1b9806888af21d4431880d0fa6115c43949b386362ad24a9c95318e60e846374953874a0eb4780494d929a31d24a7cc751e060e8c7824517963e2dd45b5845b16b5093628b824c929b3bfc1cf8f02901f203c914494998fe32f42998cb8835303140d4494788b20eac1d2914704363b4a464c8c708c6288a462c8b908c62732319c633118a487c64b41bf837e325c1d08c92837f0e940df47f38fe63d320a1c06d02852316900839b19211fce64c839f1ea90ebe1b383ae8f672f2c62647ad8fe61ecc23087ac913f254c4a484a1129a2e9c4a748858932235a166c4a105991f7625089468d4310840ee8353092510f68d6843d13651a7e2e58a9a83db17c43b187650e6207b22e0c4d30aba30e21d9cd531192427a1a2c61718290b3624c89328467128416641dd8842413201ac1dd046600d212ac8a108ba228a119c8d108c22352110c8a308c2227a0eec03508da2b8201ac0a9006a232c0ee80350aa2088451c85f50ed21bcc3b186b11316277451b8291045609542938a3f148a28ec1c3806d07620f5c1d942218bea1d8c398898b034648a452141dd806a07742fa87630b7a342c49341dd8bda08cc01a8585148617d43b18519147900d63ee85ed006a08cc29385d10bde1d8436087690e82) (ReplayFast.packedGroup 6 0x8c24e80b5965e0ad2019c0550bda019c4fe82ed08ea19e47aa88bf193211ec01983a30ee63d72019c0230bde1d8c38586fd0d92019c0868fd906ca090419884d500e627f467d80550066007c0268265044a02d45c482be816b008c2f787690de61d8c3648a6305ae2a3c05a91890336264c497814707750b5e57a8ae915f226b41c3837907610afe218843523f610542cd8a6514a62d141db82250802443417b858912da058c20483de848317b433c8241057e258c4b0895d0bea12c43b089671f12187215fc24113de133474b82bf0bea1804258876312ea2db4344890e858b2cfc15c42bf9d363a5a15ac7f91c7d0ac605b8322848301540338edd05fe0ac2110c56f1105081e1bc8c2118b9039e2da85af0d790156082805501ce1d7c59d84590bda19e43d684a910c6283426540fb96a246445b98353078d039e2f68017040e039c2938055020a03ec103845914360884045855909421fe425485bd1a5a2d448a78241030a0d9414384090dfd0a1e854858884830ce483c42078bda19e402ac52700a907fe15188e683330a7c10340898bd20e0411f8f9708fa02dc3ac40558bda01540cc8055020a022417c826304d6039c18c875f15e60cfc1438a8a81cf0be413585c513f22c5c2d784f7218a455a044c0fb020a022407385e703de0c641a08af30ebe06cc25f8b3b135620444dd40e7820a015404480fb1a5a193407382be830b13dc16d834481cf20bc5a884bf095e0ad2044c10500aa03ec2e284e70bda12a40448607167623e418c85e70ebe12c411f833902ae161c2658c23045207fc2658b750f76039c36e886f08ae061403683bb0f2d07fe27b84490b6e22d2073c4cb0f762dd436e87c707763c8a044c055095203ec2f681ff1846022427b844909ae0f1c15f40898bda015407d90b303fe308c1fd833904820afc5ba80230bde1d847c4864d09521a848a184bd0b12156c90a80e7011221bc55a88e081cf289451780e71431090607d8241047e00b405b815322be206415fc9ef00461fe416682b883ff03ec02a87b9067212a4265841122be2d4425a409985ae3a9a02ac5ed058a0afc07d85c509ee16bc26c805505f2098c7e386c314da0cfc263858880ab03ec15f84f709b209040878055003602640ff405586660afc08280fb09ee16dc26c805516760c64106881c80ab043c27b84d709b2193402a8b650faa204c79687e686670afc07d84f709b2090426b85b50962128c5fa864d03fd0afe2f682bf058b0bec08d42bf9dba03ec15f82f91352098a15fc7bb021a3b7407d824103ff0ca42f684751a5235746d48c131b16076c6d140fb820a03ec0ff86090b8a27e459c8a1b04020afc161c4a104430884236846512a90afe2ac84cd16bd07fe1c480fb83fe041407d86090b8a2ce44fc8a7d09aa33ec2b882b5098206cc08b8588856b0d0418b909f0207104c06b40fb820a080403381ff0b8a182425486190672135459c89f914fa0d9429380230bde1d8c3b487210de603ec3b981571ff6132c2c4854b16ea156c3d088510206275448f89b5139e10740a48c4108fd040e1dd88af12b503ee08284d503fe1824033837119f60dbc55485c50952186419c8333167227e453e82a508422c3416182c5056a00b4508810316ea123c07d4103908e2ebc6cd81031cfe39d42288e86856b041426a81ff00ce0dc467d836f15522c3416184210c12149c01185ef0ed21bcc3b186fd0b8a12a430c8339167227e41b285ed0d5e21d41db85410b12102415a860f057e246c3ed8f7b0942246215fc60f06ca05d408183e0856b008c2f787630dfa0d9415a83df020605d44c4808b123d0ad61b284cd07be040c0ba89f483ff18242e28b39020a07fc26a80670c12171433d865d009a481c7f88ce9056e0afc1ab41ff820a080430485c51672019c1b285ed056a245c2fa81ff0ec61c2c4bf42b580ce149c4b842b18b8a135458b8ffb1421066617d8854829f17b400b4105820a17b408d82fb006a019c4dc8016823717146ac8016820b04140cc8a3d023604141c4411b823604145c480a90aa2053a08dc527020a0664198820f023617b4033880b0f76264c544892f13ca07dc04582e91a3906660cc82b108ce28ea158c199056202a42a88105127e053a158c199020a24fc08d8067101628ec4ee84670ab23cb44dc8a4a833317440cc85f10ec61c2c0828b8902360ac4033836510162c747ed8b3285632cbc0ccc105171206642e8866b0bde1d8c385892d06ce3f6c4984199820a2e242e8819900ce26e44a08467099a2a020ccc5d10cd617bc3b1870b0bd6046c0828b890cd617442f787630e161da43a087610d821bf405485270b8a27fc15887050ab606642c484b91f9106660cc89e31426279a158ca7b14262a520ccc1f709a61c14284855b00be06641b284f70b5218a425987c1015d06668fd8431086a29d4419859b083603fc1f282b5056240ec20681990cd23f3a4ffc105171219ac2e889418bde1d8c3858f2d1502284c54d480b85f219ec0c382350d3219746b18b428bd726445098994829f2f6c05441058952046c08282f9229d04162938105095217b417490b3243228841a284f7041e41a40e585ea820b053c08d80770bda0ba43dd880b020a27bc4a08d5f16a20b3426688e113422a044f9846d181525062c4855b05062c8442889a09017))) (q (q (ReplayFast.packedGroup 6 0x133408d42db89422f1c49e42d79252401c52f42c5804a15544958a4d0942181415c85cf14c90b0e59d8418857f089488641ed8b7a07b42c6858b1c6d0af64ca89e70ea22a52120c49d09422282119cae708c211b446a420d8f0a0d020ffc4451112392c22141f5894a1a820eec4a503b9066626f8198839f15b42c7418b8c1221120c2c4a309950176252805c81cf057436b4033873e2f52012c0250066208c07383190ebe2bcc55040e7806601de2f68ac2806700cc012867b00ee0c645798b3b15163fc203bc025006617b40138e4700ee218c57f40779c8e16243e0841113462b12019c025006612c43af855b00ee009c1008a2701521344073818503ea07644ca8997061226320c2caed101e08ac1de8a5481cf24844f389e90612277a019c0e7004a26340c2863b006506164c585d1060226544588465039d039e74c802500ee1554073812d89620b32073c2b900ce18140ec89de80ef009c096802500ee1d7c258855b01cd05d62698147883a1b7a073c9eb126a02a452b8539153901de012807701ce160c2ba841881cf009c09689eb1c2624d40548a4314ae08ac14e8147152611e40738a9c828f009c0968a5714860a740548aa709a623dc5688a87152616f422e8868825b17b401380250a5e12c41e8412988b22baa073c42117ce07fa012c0e7004e00942f681b105f2481c7f882e9062e0ecc29785770cb1039e073893d0942009c5568555004a04a43fc811a825324f40138aad11c211ac54781058b8e041208dcb870571039e01280e702360ad4366411b85f21ee409440e7804a039c08d8585004e046c49a85c7020a1ba4054411b823640143b1870b0362009c543849d13323fc4903837314f219ac15e82bb11b20d9c0368175025a10d208dc027150e127480287630e16205c2198a92820b18244fc40e7804e290c01387eb14ad019e07c8be3057100960738067004a046c47081050e6a1da4540846d1715041617d84a913421e3c2e392290209046e013806701ce26843c780f913e628ac2de893d09423eec8078a80804b268454789f306da202439b8711004a2a6a073c0670236061417d84a90b8e40143b1873101ce051c4c840e785f612a407385c7200a1d8c3988c3102090616033811b01ce40143b187310bfe2804489900f1259039e2e390050ec61cc425480e705f6278c0a3d0950209046e0338027030a083480287630aae076408d4067804e019c556406f8f7641a404b88e72189019e033802700de27ac11982410ab220fc25685c7200a1d8c36484cd09322a742108a570c1606c417d811900120d0c05486b306020adc115843d05ea051c0c5429b9f721852037c02713d60a6c03780270b8e0bec25690050ed21d042e58aa714f204640548ba715250a6e013823393d6172c2ff85591c260ae2037c0270481019e0378027134217b4174869100cd083680287630e621c2c10682fb095608cc4c98519004a33e40548c95023108ce4e3849d1305083648b898280df083403785ed05361e3c1748bbb1d421e3c0138a2b046620045af85ef057e1d8a119c0f904650afe398900f0eed08ce492823313ed0a6e0378027155908360378027155a08341b68a8e841b009c5158aad0f1e13bc39a8769100217c208dc731053613ba037c11b0bda2b0c03784a9200a1d8c39885ff004e17b43ee81d910120d941748a31059a10844738b0f12f63ee462b839f1d8d01be2f6820d14360ba403783010f01083601389eb01cf1554073411b804e40143b187310b96046c10682410aaa07644048f930b320db40d882fb200a1d8436085ed147a0ba4469833d06023644541429ba01e08b2120c559099a1274543420d93d606162aa918f0999046e08d89eb025315545c484cc823740143b185ff02362e24518411b92be15642664105823202a2033c8bb200a1d8c2ff806712f2280448940e7899a128449040679c26133202ac5ed0a5d00ce2f680270a5d00ae17d8c7a804f149c15f810500662cec01384590f5a2c02013c06700660afc08285ed00aa00ac2fa87630d92046c0c28b3b05da039c0148027041a0ed48538b2105360c043fa8c5305e1039e1b783710bce2cec30385c516022aa421b82408057041415f85e7006601542e285ed167612cc23a8b01003200ac0538ce90252039a033c06713720afe0a7803282af173c2e68886821b0e1c6a24033820a0154019810d0b8a17b425888f9030a0dc40ab82ff05da0afc042802701022fe4085908b07210afe1b7837109662cec84f8aa9057e1f04212850b0b010afe2f386070b8a2aa4120c4f10b7504361208b5f021a090459782c3099909061208033021a015408285ed057e13dc0c285af07f50afe59783650ff2008c2f787690de620144ad88af123d0ad61808b92830b0bb40c24241821a015459784cd004617bc3b487410942008c12080a9126224dc2ae8ba70ee20c144a14241913e2542073c2ed01cd043603385ed00aa0bb426a87c5021a23845408ab313423fa454d410d8bda0154176810d04823b2c2ad88508483479c590410d932a244c4c788b107ce263205ac5bd016a1d8c2f7858b16fd02d63858594806700cc12080b5021a1fec162424189622572086cb2f016b00cc4dc806680670e2401185ef0ec6015401985bd021a02d44a5896312ce282c6858944816b008c01980b4821b) (ReplayFast.packedGroup 6 0x3b8c5908ea3020e2ee22eec0d51cf216be0c781911c9a1eac6fc44c38e06130a2d0cdd30ea1166e2fd8f348b2b2a5c3cc87fc8b1f0bf408c41c596762bcc35381ef038a3fc4545867a8b170c141294581818a43a22b9c7d302cd05fe5148f5d1a7605fc48a83db100915061768db28a7324b44388a728a4b13d41b9451186f2211a287c039164913ce152811d0bf6139409584de89cb40341ca868b005e049c53844df8bf638a2001c00317e1136600e912889af01f488d443992a6253a1fececf1e4e093c69e43d5908e04320d3c99f034e27c21dbc30d0ae50ace61d907d05650d8e2df8a78866321cc61383ad07423172173c3a1181a04c461242d988464402165c4631e510b1e7f884f50b0e3b2c0e2875302a62c2215fc02714fd04a60cc852d002e171453f8a81125a12842668b1d0aa202a415f82f91fe204642638128857f0664540852d14fe293c80287611f123ff453042938be240141494129825215042c442938b9a2d6211cc2ed0c6508ce49184cd12b508267928f431e2a34ec74785a11cc107d63fb8a608333060c2b78589030628cc0cc84f522e2177c31d85e71efe16ac2e281f505ca12f425c84c1088604ac33c8eb683eb181c25c84b11f8e402c5834199830613541ff84f70962223a0c1c4b11b6904a67f882f907f904461458515045104261388215172d041e065824f2196067c1494089937e29a202ec23906b217a42c2823909ce289c0448107015218040848499076201742588792821307b40948e96820f08e42738a27011217b4083836509de1cd43b482330be9041e41884591599022611c8359054a12b4273815d0bda042408383b70c260bf417d817702fa079c17681830112315c7248e6f05ce423c6f6408986b2139c0f385c7011206642f682ed144e07d431d87f90f260afc16c85b9088604445b2809908b216dc2dc835904123abc25e836283eb1fa41ac85c7211e018422c84390bea1d8c39881f50b76143c19841f589ce079c1ac82c7164202a484a899083070edc30985c704720d6421d817703ea393c21f85ed05f60bb427382fd03ce289c0be8183020e042463c83770c5e10f41a882cb0b0e14541c2874a859717b417684e703ce149416580610fd2345c76483d500cd0ede2e3871686c70d8c31983b70bea1d8c3a280a9149e30144f1435980ee00d211cc2390c1230d42f4832e847301dc26d8d4b0ada1f641dc84e70bda41f426b82e509b210fc1ac82391f721f7c506863286b30424083856d077241f417284db1a961f6430485c709ce2d940f5835910b61a5c1fd81c102fa144459085892062269456e87e889b301dc27384d90fb215b42e3860909b60ee483e84df095a11248668c170d8e17242f787610bca2adc5f485ed05ca41f40938b210b1226944c58add13421c9445944df8b560aca26cc4db0ada1f641dc84e708b241f426bc4ad1c463ebc29285ab1112110c60b8692895f2df456d81f713a511fe2b6852e88fb43dc0e281e7002e13cc8058e1109622c1a15fc5cb05710ab62cc82bf055907868848ad515be2b3c1c389a705f20b9417e852f08fa0784763847f1dde115c34c87d083c32b5456f838705f20b944d3847d1d8e07841078eef08ff085c649447d8cce3c847778219192511ee60b91b288f302ac18f4451807a01c464f80c51cf9072678c81c886f311441bc8479042a30842268c1c88f331742268c1a86f30de410d82191bcd11ae09e8af7026e353a233cb1119ca119c347813b1831119e67286f917f91146228844d1bd6237460f4227844e211a230c13d075a04dc6aa42538522094a22ec94708a20e746414457a0fa099222ac3a1191111466108eba886b18b48318fec886707dc08e8d4e881b483c20683a3081510a62f185fc883730cc72f83a31cb5106669a8beb074634e220ac5e7063202621a1c5ab068504364e189d7139a261c45b810c84b3256450b829104b110364018e41100634046b444059d4a45547f641e189b2078427b43fd96aa2c621fac5e30f190f9e463810f0da6025c21488ac87cb134c36f43e18baa373481c8ba687bf173c54943c787fa10120e1c1c300e50ef61de88c6866317a419843bd921a23b21dacd2f0b2e0fd21d8c99703b227a203ac5e30b8601d416a400380061df41278d988723031c330438f805a0a7c2c0438196d62d5a1b3ca0309ca422a1a2c4731ff10d0e2da85b918510cf620b845b0f61099e54582668667179c1c743319a8603a4328432f85361f62196c0850de900ce0198bd8861300c45d6407780ee04b2181c73105ef48a405442db89ce0b5e0f38024858b155c2ee41bd9252127c52841a1a34a1afc397412d825a12842aa811b03ae019a096c1a1127a155408d81d7025a019a0d0c11b03ae155480287630e620b14277411b8236009c7098027023606842668a930b9e0ae43018aad09622a720d0cb2f03420b6c17b41a18ab20bdc2a8830905ae0094013811b006a0cc45568bff15a617c43b686e10ec21b043b186c91486295c1818f811be20cbc19681bd034240d40fb8aa68663009c08d8abf17250c26013811b12690bde0128027023629a216dc027023624d452b88d90586067c3778aac85af009c08d89ea858715bc71d82c2858b0da4496411b858a046c09682c50236155401280270bda07b41b484548237155416b82db0c0a)) (q (ReplayFast.packedGroup 6 0x16e0ca80050cca19cc3299043237a09b418582a5063e3baa021d21906e500ee01d80bd18d500ee02d8ef5211e37e4021815d000a0f5c77984c91cf206443de803b1dc5016e2d7805b089a1944777405b82ba00140d486eb01463bbc1e98ef11f5e11dc0d58e4d032a016a0d5cc691f5e2f040bb88e8835305740028fc30d0e04841538e4d02da39e2051c347073a010c0028cdd07163c3c77980a307e63bc42608ef71cf21ef477182490e9a3b7a0c2c0050d36191434386a082f7000400882731dee2824775412f80020f5c88b8d1c820f1a3c29740f787421afc53a40e59f723bc2048c9071209001e679869a800b001c7798005008b130473c403b848a09241278edf08fa3a8a01bd1031ddd0036087810b01de110a003cc6b006e003400380051cf200042628ef5222e19aa01bc00d000e001473c8c6b006e405c0488d8f003604bc3614037978a2f0400080051cf20034072401398d6032403d8bc1178a0cd47758ee30f6e09cc76f8e67164213d412e400d800e001473c817b1b1e31ac09e84bf1de9001e6358231030a3bb42048bc1178a00346fc80070a860d4401d839502560d0c7e04007800e057468e8c6b006e3b8c0098ea31642432c8408cba8027061477680131de20d4c3df4013879e3472006c007030a3bb463580051cf204bc6c7816d02fa39340ca843f1a3a10240098543001a0dca009cc6b00b23b8c03c80450dce3bdc7518b211fb900367718d1d09ea3a8c590826b12f9001e0c28eed18d6001c77a8837027a363c07487d6800f1abc002c19b0c5d00060008661020e02ec0068e79019e00147768c6b002611443228687034a001c68e800d1cf203dc726815f1b1e012400080ed0352042a07bc0051dda041c0d480011de603dc1578668800f00147768107001a39e477980070cd106a60ae80051dda00040068e79019e198408380bb18d6004c8828450830b0f5c68e4005800a31aa0b0c3cf1de103ce1e783531de1033e0c981911dd60b246fc400782ca0582002c00d1cf2033c6fc819100b200040838ef30176440c77783eb0d4e013477181850c861dec76f81d1000a01fc03d8ef11c9a03dc00340058002003473c91031dde1a9c7718059019e37e40c881071de60fac05d804d030a190c3bd8edf03a216e40798eeb00223bdc2d2860d01ee21fc00241858002041c77981f3038e46c2079c00d1cf2440c7778ee3020e3bcc1f580cf1bf20644009805906562ec434081a8819f000401dc0f32115004e00680010b6e16b45e08bc514060c4a006c0010b6e16b45e08bc518d6003450184bf106d00360068eed014e02b40558ee31516347463580010b5a16e433081071de62f045e2869b0c7e1a941e78ef106a60c4463e8e4d0a62004c3ba81631b1e03b40288b650c8e074475191ab1dbd004e00080ab048a093c1248ea31dbe071c11d400d815a02ac54586bc800309bc77685eb1dea31ac0d58d1d01a239e409f81071de63b8c02c86610176029c5e08bc5049a3bbc1f581851dee09d4067800d164a1c0c6fc8001007200ec5d886530256363c7518eeb031e03a41688e4d06ae191c2468012830b041c779824d1dde0fac0d58d1d0bd63bd463580d11cf23b8c3308693140a00041778eeb030a142a177c0591762130a137c5eb1dea31ac0d58d1d01a239e409f81071de63b8c330868908a2192438380cf079a3bdc6d58ef083573b8c635807900b219840838ef301762efc1e783d907b60f5c7788eed06a641ac18885311c9a06ac77b83ed04ea09bc34d863f0dee194c2b38565032e3daa137cc6b0bd608c677a8837027a18520d5c1071de60f3c77883d71dda0d4c1888e4d20d614c41af8485035639e47718bc1178a100429e8edf0b7609bc124862305de08c43528bcf0f7e2c82177cbc1178a0bbc77583350d8906ae63580370bd63bd433081071de6281409f86450d0e18e472686b71dda0f3c0d5416182c2363a361d08b1bf11afe22685ae8d7b347435bc10707ae3bca2f5c5eb0d4e1abe25f8e788d4f041c0cd80d68d4318e41e78e4d035706ac77845eb849a3bbc33081071de602ec0688c6b0c5e1a24776869303e601c401c85ea8d27041c779824d1dde0fac33080bb22451a3e27a8b208d1331ac7778661017600f403886490e0e041c77983eb0cc202ec207462f9cf218bc635424d815a2f045e2824d221110061eb840106a63bb20f9cc6b164207cc751466b827a363a330c1071de619848818fb91dda19a61e68ef08cc3041c2a1465987560e9477680451ddd05860ae816103d1041e08385871ded195606c8ef68b5f423c6fc410798d6034c68e803701aa39e405d81070caa1e442d7862f00e116be32a8eef07e63b8c13a8c6b00b2034c68e807901aa39e405d863f0b5e194c0c78e4c8cab041c77680d31a3a19467dc83d31de118be18981390c2916be31f81071dda3b8c13a8c6b00b2034c68e807901aa39e405d85af0ca606446fc83d31de21776247815a8b5f0fcc1f88eef11023bc20f4cc371c99041e771827518d601640698d1d006e01e406a8e790176440c77783f3020e3bd41d28a050c7e16bc3294107a2063bbc1f98ee304ea31ac02c80d31a3a01e406a8e790176177432a864b03d2041a30ad08f1b1d07a602984f506ee07a412287af0bd7363c21f8524820f01e463580590ca61adc32a864b006e) (ReplayFast.packedGroup 6 0x2352022c4b11109010e3a888b0807f25ac1c38958807b00f41c388ff033e2c6a01ec909033e2c8a01dc527037e2324083858723ce2bbc76583bd10a500e617c831915e6179c59d82011fe20714133403785220c1c732401587560eb475c8fa91d7d004e4ca81d913cd0046255811a801f36146d2821b180d001e1888117230d00160078e79000a1304779400580223bc43da800506a23f142018005806e00540098bc1178a04ac1a180070c623bd40078e790022363c0028001036a04ac3d58ff91c9a2064369825516ba05244754037801e1aba00ac00f1cf212fc77a8013000e2f045e2812b068610a48048678802737e40098ef3001e0112009c0111de2003c73c83cf079a3474776804d0cba195c0ae81811c9a004c0648c6a8027065420480071b1e036c0088ef11dde0fbc02f800f1cf201fc0028c6b0a8600e4038801300b618fa007c0111de2003c1f78eef07e21952007c0371dee005477a800f0cb231aa007c0371dee003c7758193002a3bd40088ef100fe001c6c7800118d600e4062803b0f3209e201bc00f1dd6064c00a8ef500223bc403f80071b1e0a0401e8d1d007e02fc01b8c6b00770164021403780763bb400a8ef5006e31aa021d019140900f601d8eed001e3bac1408bc1178a440c777805f007a3bcc7b981c10d3100f60c980111de201fc0028001019a43a40ae915680770044778807f002a3bd40078eeb03260a0463580590756031480c803c801f005477a80111de2000401d83f9152e3b7c0078eed069231ac02c83ab018a00f431f86430dc60f4c68e808114123bdc26b877f031e064423b8e4d02b637e2007cc6b002a3bd40078037874a00da007c0071b1e00e4000803b07f22a5c76f80151dea2814320864b001e34740b2808c801f1904816863f0d4a001c6c7803900020fe454b8edf00223bc400280811ee61a64504824502ba3bdc13d800f020100ee00a8ef5000e363c0028ef30a1e31aa00ac015007612f42a1403b897a00140038d8f18d600e406280710c7e190c00a8eef0092347401d8df90322010a01dc03b00923474026808114ea005477780111de20fbc1a58005000e363c6358039018a01c431f86e5071a1764321805f08b201fc0008bc1177e2f0c5e28043031e033c0c98e4d1dd603c48cb8a0905a23bdc1ab84fb16ca06dc31580df01c2167420f40438102004477883ef00be01fc329817b1dc500ee77680111de212f41e68ef2802b12f401d401187fe02f46358005002a3bcc1f5805f002239e404380071b1e000484f826d0086030c726404380f6063c0af8580802312fc0084015897a00461ff80071b1e030c72680dd0086347477a80050002032c7768011012e02540ae801f18d6439c0fc83c50cbe026c23b90fe8023001c6c780cb1dda011c0618e4d01ba01ec0218d1d00020914008801f009631f46358ea30a62016404f826d046a3b7c0dd822f0d5200541a380bc8023032c776835f07fe001c6c780c31c9a03740218d1d1dea00140008bc1178a41140ae90e70cbe19cc0088e79030203941e486b306c211dc0a68195032e37e4775910b024d00460038d8f1dea030c72680dd000a439c331818f03f6004477940e585fa2f0408c40cb808634740008bc121ae1214835858f22ad030e2478311005e400a021cef5000e363c01f80c31cf202fc0b28049008639342478fa51dda10bc2ee8ac71bf1010e0618e79000e363c0b280491dea03740c780110cc60a5c0218eed0d063e9433a889a80231a1400840c38982012205ecfb91ddd028e254837280933bcc061800518d6012434d8649079e1c1c7788fb91dde0fac20740499de6150c7dc81608087001c6c7815f1dea012463540119dc6001c6c780dd031e19dc0a6847700022b040218ef700223ebc7774011831e01ec02f83f30021010e002828d1dc6010c7754049800e363c0c782991de603140fc8eed22063e947778477074a0a52021c0cb217d00ee8818fb91dda19a47794007800e3bbc5e08bc5007600bc07680ef00863bcc1fb83928077028c77680491dea00ec1d58c6a807702f472680e518d639e40518eed00923bd401d8005007a19143438639219e3472072c0a31dda00ec260812f1de502f60518049007645048cf810e807b00f450240078b5e02f477880010076445c68e80a31dda012477a839d000a11340038c6a817b000401d91171a3a010c77980491dea00148478df9089a130473c81e90db218e2021c0a300863bb2051d1031dde012477a8c6b074a01240518ef318d600ec34c8d1d22063bbc0288ef5000a1a6c31f86450cca1c7405e842d022603a40758df91c9a113409040bd80923bd400284710b5d028e8818eef009203dc77a4049897a3bcc0218eed087e010c776803b0002455c50780f31a39010e097803b978a2f0401d8d1d00020124477403b80763bb463580a31cf2010c77980e50309010e0b68e4d02ee028c73c8c6b00763bb42558bc5017a3bd421f8042817b02f40ae80050002440c77783a50d361904322864b0d0e06940c98eeb07f22a5c76f808d811a3b8a0b6c0a31cf231ac01d8eed00a2001431c86850c861a6c07283151dea0e947778fa90a4e1882072d1030a85028e0ae816d036239342d784c118d602f402c80791de6028c02d83eb07d2039477740a39de631ac002863f079e1a6c7788fb90a85)))) (q (q (q (ReplayFast.packedGroup 6 0x1c06580350a4e009c2f680c90966026c59d909f23ba033c4498588819f417c85340cb8a4e009c064803d000e171484b90af0c0e12cc59c8d09020626ac057909f0ebe0a3a04fc09f0193149c003852d1096055c2f887630e4202a441a864f1075027e2ad80070b121f0429384110972027c83089390196009c84b80d10191032e003855b0f8214b42c48411013e149c55884b91272033c84b80cb01a3026c057828f1419033e2ad85890a4e027c2968ab10812001c0658a0d019e0c6c314836522f9033e0548aa300ca2a62065c0a90aba2ae204fc55b0b1212e425e84110a4e14b43e080071b6a00f42e2809f05ca00d455880cb19fa1a2c506803b000a14047908e8b1ea230441958f3f152e3c4c29989d903ee291a01dc5270d1614b41448f7f041e199c00e802d14421e9c801812708ae082403088ff007622e2065c55b019342b42c4409f8ab61624856809b9676283201fc22b0b1500f625d8007007a00fc0d981b121c642cc49c900b18fa486419c84f5098213f201ec4c10a4e14b401e852d007e026c2e2860704c2027c176803f09ea13f204fc0070305026e01f858909ea14b400385c5013615ec67e915f21b60bb427e409b8a4e14b401e403f8a5a00fa039c5d30bb22dda025c4190836058c42e403f809601cc013803e80e70ce425d914e807f1e14039828b007d01ce02580070a4e41d40d9807310c615f42bd865b10221052039c6070b8a162410684c70669012e3c280270a4e00f42bd857d0096212c516404b836a104c06882ed009613dc29e84fc8097001c0548527007a43840da841305da2ac42ad84d3097e12c41c28a75028e2d3201fcb21133d00f6003801717ba06d2003c4d519f615c401e80730096027c00381791579001e01e80730b8a026c47484d500a6161c76587a5230e04a4209809f1c16032c293803f004614b400b81c3009e012c00f801b0ae20e5c67d84750cf22534003908b16122fdc23388a3114222a428082411055027e2608073007a026c705803f09aa14b406580170a4e070c0258571072e33ec2c4879f08ea0bb4067867902fd026e01f84d5007a01cc029852d0196005c29380c9003e15c41cb8cfb078a461c2c3809b0f3e0bb43198957013e278a04dc4d5007a01cc00f8571078a461c2c3804b19f6037201fc03d00e6012c67d809b007e161c06e403f813600f429685271562135403980cb002e012c064801f003615c41cb85c51d96461c2c483c5081223a470587a514fe00fc16382fe807f1e0c4b2896b007e0eba065c073007a007c26a85710b8a28cc2b79187078a06643d288e88137037c26a803d00e6014c027804b019214b42938571072e005c04d84130992131c2258a7f021a0f9c33c86d309d5026e26a803d00e614b400b804b03ae03242938571072e33ec2c4879f019e026c4e14073819200f4296801d0a4e13542b88397004e13dc039804d06e2032c6b180170cf211d41ea40cb807a135427b804d00a214b4293802715620074039801b0ae20e5c3b984c1019612c400b40cb81b6054c06540df8982358a065c3bb0186102a064c03d03c6135427b804d04ca08d4013852d04d61dac33d801f1222283c2e286090382006c2b88cfb02a6427c50680d7097e19e45a0409f84660a4c3b285bd145212842ac8756813728a450b89591636022c1488ba504b100f6065803d0a5a135404d81290a96421c15f409b819614b406f8d63002e29f42c4803d09aa33ec04d80c90fc2282406b84bf0f3e14e433c854081370c042968d63002e29f42c484d502f2149c2b88cfb0c12171450484b501ae108425f879f16e60c94176809b09ea027c59040df807a33ec20985871d96461c094828515f5032e01e8cfb0196104c2c387cb15f5032e2c4855b1ac614b42938a7f05261d847c49215150100f629680cb1382032c296852709aa15c41cb85c5023212f425f803d01be0be406740df8a5a358c00b858919f6037a01ec52d019612f46b180170b1212fc67d803d01bf29f406ec0d7022d00f606e852d0a4e009c55884d509ee032c25e8d6302f212fc2e281190ae20e5c12282f90ed60c8c44c80df087e00f442e8f211e7e3b1c649813917c9037e296847481bb14b429380271562135427b80cb097a358c00b8179097e15c41cb8cfb0c12171423a8b7506de10dc114911f127229f406b8007081a036e48e803f040d033e27a8238819b0e1c54c40cb819612ec065852d0a4e13542b8839719f6130446282ed0709032e29680cd0996161c8c380cb0332005c29380cd0996161c76591e7230e104c2e281190f4e14b426a8571072e33ec06783c3213e1f2c06d84f506ea009c8c8810d211e211c11383791211036e26a908709ed033e2c391871d96171408c84d50ee60f1427b825b0479033625180cf019a461c7fd84d50a5a149c2b8839705da1fca066c4a309aa15c406640cf8946185c26a8571067e032c066c56f0969032e26a85711d961f0454b40c9803600bc82f8ce8818b017408d40c3956227341c389c2817f373481c83be817b1fa446c409f859e049204dc9c31726271204bc4db0915025607f8a3c811b37f4054407183ee001202fc3051199016e469852711b2235446885df082e116c34a80a90afe300c159404391b6016c25888d70c0616fc3ab87330085016e4698497009312c446b40478b9e) (ReplayFast.packedGroup 6 0x297c3468521143e214c1158b6c81d702e401d85e11ff203ac00281f7132503ae1418f7f0c5a199c10780e9003a00b41a082f90d1a1484054855d1e8a0ff418689fa81d318b419d40b9807617f405c800708be04743568e1881731a4449880a781fe001a01dc5fd01fa17242f08ff90a5a28fc522898b1476290c1c380b9147a029c20b845b06d6127c218803b0e1d02e62fe85ab0a7d029e7fc8691124d02761c88fc4812300042974063897e00643098c3505f2091c30b85c7013a02e421386310b5616e421284c1176e2da484580a700c6024460a81de812318c4212908b05f20b8c04840b98032184c61a80010edd02763098c3501f500663098c3505f2091c3ad8019097e2a2c1329191048600b41ae40198c2630d417c80eb003202e408d809d08e629fc239875b048e099412180311f8a08e204ec01901d6184c61a82f9048e185c04e40b9803203ac3098c3505f2091c30b84c9013b003400e827c8033130400c4091813a001a025c6db0151006617c8613186a03ac3ad824701720f2408d85c7085a43cc02586b908e603d45b485df01b6099429f881f003203a442380e10a2210e404887948097184c61a82f901de1dac02580ec81df11cc2b18b6880970e14239843f00961daa076cb1f15e234145a640eb8c2630d417c90f8817302e40b785b280cf019c5ef80010aa2180407583df0571019e054854f0c020e2407582b900ce173c2e681d7018a2a52075c38901d611640768b7306ca12c407780f10d3e37f2078cb6114e903be232802281db12645488465000d03ae0008b8081d3211c103851108de1c6c3728f0f12010386072846b01c204c447140e592062b8410d82191afd038623591a681bf085462d40dd8bf62c8206ad14710d502ee2d08ebc801b0034225403f8aa600fa030c99301fe244a020c061000d006600c899100820ce43dc404185c610843ad82d90b5616e423985350ffa0b7c26084b50a2a01a42028001182d00664c8847309520104221801905b21304034401988e612a4020844b001a006422185ab0bfa2dcc26590ad0176026c17140bb88e612a402084cb16e623c4856404188e612a402085ab01a9010623985fd20e612a423985c7000e42cc06d844523223fec2fe89131322119c32e833705c6091c16c81b5054a0aec26080a70176142c21c80dd147209fc138804100a60cc4084824f1f95010621c84230b7216d42e3887906ee06dc27384f5230e0cc40ea823f048a0424020812281bb118c23082e7139621f44d740db80a2031c0858e1f09e2432206ac00103fd034659d91c2819f00044cc40cd931e266c170838709e6262a065c6091869017e2d1805e806f175c01b40c98cce115a061c55907c502862588714813f02144dd40738c06148a02fc5b11625016e17e83b280af0c141564047866e18b461f8c75027604d46009023183901162a890f48087075c02b403d8ea2468c2e0403b86d613b201cc6971779009e24e8b8517e6121a003c00111b2008c46f852b11b6236400388e111aa17542ff85550b7e170c4688369004e121c469872f095211cc39d8ba70152046465784a1110a0f0444e402786d2001c47085ff0aaa105c22d849d1a5d001e0038026804717b4011803d008e2382011c5ed004600ec47088bd0aae139c02280bd00cd008e01c80230962238201cc8d70c06008c47088850aaa0f4435d82b88047008c03b803911c2010c03b84e70072238415a8589046e0be43d18ff101aa1f0c11a8afa8093127450340438f46156c3b883010f3e3fc2013c02711a2181c24387350ed2016c2e18043117a070425880490e2a02a202dcd2511bd010e2ef85c309f2155424382450e5e1d0c25888d700b602a419991c308e6010a02dc7ef1199001e27380068093153c024852b11a2236c1b484870e6e1c0425888d71e6e348c3a44049913a126c02440478152153c3008045104e235201ec8df0152134480287630e621f34468403b917a237c2e585570bfe401415c803b0ec6236c500849d113a0174469403b917a155c46f80a111a1008e467805f1725001e46c8023000e23c446940278a56236a003c42d000e016c46d402391b2155446f8077004a075c6b988db180602a426880471f25001e2678555093a33b439a88cd0c0a45b2000c0010962001c011852d14fd001e011852d0a4e2ac406685270002442429680230b8a2c5c01e800705f20bb42208c92800f001c011852d007a009c2938ab1007644243268a35011611045f7403d800e02a429380230a5a2ac403984d30aba14143a087891b9900ee4b9895912ee0f844b54027807a14b400b4023800212c40a780010962149c013803b0c0216f401185f10ec61d847c4809f0aa21cb204fc9670c3a2582013c0010842001c01382a31d25009e27a8026807b12c4000403b800e02a2000d0af0a4e14b406580c9013e00f400385c5007616244d586230c4e2cf400082ed071e455404c40018c4e00d417290631562000406784af018633f447d84b7157644641f2851681872ac42ed861703c2132c0fb845913b22734061845280770324065852d0c0e149c884809f007a001c2e284bd0972026c2c38a0d1f563f1c01a81e105ca00ec5588f57000a07dc06140cb8a5a032c04f8aa3000e149c5588a99083a0f9405440cf96622cac0ba8b228197032c14390ad0197)) (q (ReplayFast.packedGroup 6 0x56023801914ee139c2958a6713d2079c1d8811f132e1ce414886a30446210c00a82a8808f029c2958019096601e40238413015e189c2c440af800617ec1a04047815e196c02340a7897e000a04cc5fb0c65006606380a714ee139c29580070142170c30381c10bbe44241b385fb00d215cc23d80db07f60064233403b813200ea063c4e70bbe181c2e18fab097a0be406391c281933c2c78c8242818f026c042808123e60992053cfb1097a158c53b84e706e614ac8848632813317ec00140938006470a03fc5fb196501e6170831900f101f6239800280f7000c79840798bbe0e3c202809880e709241278eb080e300043ff40538aaa01ca022c053008a1d8c2f885cf106501163648071008a01ec03e882123120bcc17a884f10360c041104071815201c4029916f0e8e1d94030407180fe01f403887630e8a01e442080a909a6154429d40798a4e20f2022c04500a601e480280a7109d01e602980930ba201e2049c0450125029e0298045104a08042b580671ffe2102049c5f100a501e6022882500a601dc42c85271a4a2102022c8250ec600040228093039a20f4358807900fa201c2ab876704ad024e41e882d0dfa01fc03c8555231901163b180a70ec61c843a28093018e01ec03e8891112e3e3c2cb8044818f031c0eb83028127182475080c9040220f404983fa8193014c03b883c814f1c84053409380a60be44038557109e024c26640c7804a014a053c07b00fe20b48b18838812b043c2e3814a80e3014c030c0670be9014e030807100a6024e41c849b0f91014e030807b00fe014c39484811071014e038805300f601e433f88250f9205a40cf800680c312c44278053104a17fc424807100c21f3c000886710c214ac244884080c301ec03e91890d961ccc42480930a5601844144093800220f2038c849095601c4859837c80e3014c412880700f2000441e852b1082133c0b987ec80c3121c42040539092000c239882d0b86014c3e490b31671014e029867d0e1a001c42b883280a7127c03d8079014e05aa025c465023a2f8201cc317213d00c61988439042a085c4238455040d00ae0f28006803f133c162401d817a205c6ae81d900c1003e8598ea0800b014c87d4003800a000c254800f067242cc875400f800612a4265800f000612a400088f103fe1084856400f8b860bec28f802b1ab242b2001c007000606c47fc812b0b862e3459c40039ff204ac29580031f720e5c80683950d1602b400f9045000e043c1284003821e003c7fc80030416001c53d84631aae04745224003800e001400190b3021e170c23383391f59000e0878039001e3fe4001803100d2001c29c84670126007410240319dba083c29285108007043c7fc80031dba083c00380390a4a01c2001c0070006043c01c800f1ff2199c034803108662b2422f804a8007043c00380391ff201a4038853920fa032400189e2806300c410581f7023a37ec67083d71bfd012e0038539101a304a01cc00f000e025407280cd01d203bc01c80c7001e3fe434b800713160474082804b1f6e2052072c0eb01d203b401c8007001e039408e84671aae03c40b18cef0cba109a078c11d1bb6055429f40cd9ff2262c7fc800f007203b4066812b000e04744bc84670116081467740cd92f20ca47fc8005001e001c34b803909b2031c3a980e5023a37d44c880cd185613e407880e91ff20ca43f684a901e6380483e8e0703b63832078d01701e103ce002899101da001c0078de520ee06747e284df07060d3470640f199de093c70640ef8072031c07485c3094a108450a8bf481db00e448940e9800e00e4030810f001e3fe4074898b023a04ac6ab40eb9ff204aa074c007001e117c4c94039800e003c01c809588c6264201cc52d01d20dcc04a8ff902562ed4256803881d302547fc812b176a0bec2e18e252272084a072cff9131502567fc800f000e04744c5404793563fb2007c9950a56003a00ec0e5041e0844064801d166900c64658095124d00b62278b6f02e1003e0038a75152a3fe4036800f147e07dc07e80051ff2170c023820f005a00c409390b308ce0ce42fc8f330b2243aa023cc75026204ac60e400f952a00147fc8a3f03ee29d40368047001e3004604843517422a6a007ca7500da3fe454a8a3f03ee003c07489e7043e000454940e9821e12a48598c4680e30384423403d89b6144c7d785448027004c549403985f643aa007c2fb0b86326a002cff90bc200e40028a3f132a003c17d80e900e1003e01c852d000a2a4c26789951ff228fc7d88a9b0bfa16a42f080eb03ce279c15e803d0e5e02a439d8c390ab6151c7bf8b20800b00e400285e11ff2003c4c5899101da001a007c52d007200142fe85a70bc23fe400386910076079c00780711476068c165400f841e136400740ed823a0e1c23184e51c521a5c6e2400f8cce003a075c2f907ba2dc419340b9929a23941d583a51df500ee2e18fc70976481a01cc5e114f6178405c8ff9148a00ec544899b0bfa16ac29f8ff90072001a01dc5e1152a3fe42f08691126e29143848006800b00142f0803b0d22082a05cc5e1152900ee29685fd01fa16ac7fc803b088d00162fe80fd0b563fe400284470a5a00ee8668ae5000d001605c803b0bc23ec47fc80eb139207dc00282831efe18b4333820f01d20074016834105f2) (ReplayFast.packedGroup 6 0xcc59c40e38066280a06ec033038102ee019818a816b00cc16940a78066303a052c0332191025e0198fc6812700cc13040778066186202ac0330b75012e36a8928806f2d7c2fa87630a322a3a012c011006e01dc02a90050ec61cc43b086c11f121b24012804b006a1f342cc8057000e28dc1838d9114a501de01b8555006e12c400a801106d212640f64055804a0c842f682eb00962d7c09586d110be066c1e58006809700dc0088025009623cc74a8054809700cc01b812d004a012a02ac5ef0aaa1d8c3988369137e13ba01bc025006e29a2025cb67006900de5218a93000e012c52b402580220b5c019805500ee2ab480287630e161d9417c8b17002a00942de8b2f1119009601982f9162e005403b810509222a1a00bc307006e276c1294015802a038c00b4015802a001c5528a41152215a452a40238c66004200ac0170a5a008c0088a9d06d2121c39b8711002a404c5428fdb1521005600b834514ce03a40198017002a2a940498997000e00440368a55004a32044f44025818e18dc78440239f2a005e0008a9d14ee2a8c00b85cd0be21d8c3988486802f024c00b8aa51546009c05280e8802f2a8c049861b004a025c00b8ad91606008c5bc8bfb13a1008e55180970046009401a80930c36005c56c8b03053a2c9c18383b9044a02ec178409780662a8c0118025006a182404981c113d22a8c0118025006a29545208a67132e0a440ec80970169029602e8a9e8087425400840258046299c55180790ec23e247fe8a548047029401184cf1546015455285cb00860092011caa3014a024c54f805d150a1c8c01140a5953a2a8c02a80170125025e80287630d92374404b87e4813b0da40084093800e00440498aa308da000454e811b059a075c07c85f2812702944998a67033e2a440498473150a215c389867101ba029a049ca91014a299c499819f132e01b40498a85014e2eac42b4093812610a44cb806d1522118c0528a671266067c25487b30eb6027403f83871f29024e5488463014a299c499819f148204740728473173a38642fc809281cb2a14073814110ad029e54280e708d20512052c001153a0294551805501ca0b342aa80a6814b0394008800308e60b844cb8007021e01b40528c06812f156c04b40e581ca2a8c09680e980022a72072c00308b2004423989331482001c5428a9101ce215c08e8713132e19c40a140e3802a14b454e40dd80da265a063c1d921c902ee18686cf0f161d3a05ad0050eda1b8410e9025165102be1d08010811f0e9c0084033816a00cc5cd808f172a004456b8b91073612f45cc408f897a02ba019c033015e023c25e8bcc811f00cc0578033097a02ea019c0110b8a171c1b98033011e0ea41cf84bd17ad023e00885c50b8e0dcc01984bd011d00ce01983ab074a2f4205dc5c50b8e0dcc5ea909b0df62f2205ac5c30b8e19e2047cbd117a60e8c5c8405b86123f1200fc30520b50046008852b14f6016c05a8991011e007c27c8a610022000c0c391e701b9023e008852d06c629e419485d3011e07d42aa863c816b00442968a79099e023c008852d14f2075c51485550731007e008852d011e28a453c8991003e278a047c05b011e125400889e3016a311c3058b4e816b023c4f18991092a00442e18a610a5a29e40fa80b50aba02a42c78b52816b174c04dc60f23a606847328787042a1cfc283408f811e2644008852d14f2026c19481f50175026e008852d14f226443a8872f0e8628ec008852d14f212542e18a4f14c214dc054811905f624b424f834514e5023e4c88011011e14b453c408f8ea21cbc36083b7149d019e2fd8ec480b700442968776802329fc0008a790022001a013c0c7004e026c03c876300ce2cec259800109560bf402d8269145a427c0c6808f0555026e25984b100aa03642b7917109c211e42ca4067896216f4071806710f62194409872c80cf000425880670136358c51390130b7a1cb405a836d16f5038e00084b10b7a1cc450e90130e5a180c2c98feb16c503362de87550e59031e06382c300f21d8c25885bd12ba3a6c597872c818f12c4013861101b1009e00080e30b523acc112802700aa03342f385c907121c9c0634027819a00042ef85e515622a64555802714fd038e2ef85e701b2000425880cd20422a6455580a9067a29fa06cc0550069033600085df151a2a1c2f38055006a12c42cf812d0956163c0b38a1d20260da40f640c7948629a44368a568043133c01040558002015417d84b1104606c416b84b30fc60cfa02ac055018e18ec32d85750b061794258811b039e0b5c81f82f90b122d2c4d940c78ad60152062c15303b902be06c8588814f01e43b185bd0e5a13343018aa480f301e42f885cf200a2a6a03cc5f500cf0b0c033406183ce046a022c04520350046030801109ce059c4c881d900f2182405783fa80c301842738167014e2a042e5808d0236017400c40a789ce059c14987611f122a040548dcd14f5004603c85c700c200442738167150240143b18303023202bc06280a680c3139c0b381d700c2031c18187630525031e03081d70c1201e41fd80a709ce059c057c5ed1502278c17e8105125a298457381f501c5029e2ab8aca80f31c8c539406183ae139c03083b90fb215b40f382350b121f04560406186061d8c03040478966165200cc3690459))) (q (q (ReplayFast.packedGroup 6 0x27c03982b701cd035607e856d0aee156c03e80550002009405484d109521e740a38027002a11248668152806b01f401a40d3804e02842224039800200e2008c39b002103461cf8010819f0e8c00840cd874a0042064c3a9002101ae0358010818b0eac008406d80da0042060c469002102ee1d680108173118c00840ab870e004200ac4930029028e25380148143129400a409f8c16005201dc03b0059026601781ac812f00bc04ac04f012a024c01e802d000230bc02883051892015204ac0950c16126400a409581ba0202049c55500020092046c02d0ab200da01fc2450062019401f4085860a013a040c4a1006901ee2808eaa80f318140274039813a0092017c4b1000a00040178483015100be29884b1002a001405484990002009400883690e5500b60178ff1097600b2017c00100a60dcc030802f002200e42c48079030e14bc38c85130c6a016c1c040798b12156c0008025044a19b423f80a88073391c208841300720be40178413163210441748a9707b9014e0e68585002a000401285bf006a013c029805480e7054400a4025804a2aaa038c02500e101a60128ab080cb00940d34063804a261a030c02514b5017e01284e280bb0094378405b804a1b4a02bc025109501560128a9880a30094537404f804a2972024c0251491010e0128a8c807b009455c4037804a27c201ac025127500c6012899e804f108400a4025804a17b40484025804e149c01240278bd2009c1978527004e18241dc856d0fb20374018811b061207f42c4403181ba03ac12d811a804f0004013803500622ab201ac0a9006a009c0188ae3023600dc38c8309018a00f201bd0050ec600c401b895f165e209a01ed0050ec600c44b78b2f019900de01889690b7a342a01ac035006e2cbc00a80790eca00f201bc60b01ba00d403c876d0dc2009c01b803105ae01240218aac809300c452b40438062010c78489ea808700c453440358bda2b0c01a403d8b7a2232013c001004e00f43f880d900f21d94028403d800203642f68b3b0966046c8f9909f0e3e1f0201bc0cf006300dc024803100f21d8c3988043015100c6027811b007a00c2027c0790ec61cc42aa81d7009d00c601b803100930d64019812c806301e43b187310092075c01b803100660bda018c04903ae03e403c87630b7a15540184049809201e43b285bd133a0052024c03702360bf4074403d819600de16d803d006e012402a80790eca139c028ca270b7a223407a404980aa00dc25880ec806f00dc02e800700ae01244f0805114d5015e4f98ab300a3027472140498b96139c008802508da0da403c8c77011a32343b1876114b21b247c48056806f155401b80510092298a028c05100ab139c012405180f213343b0849d1f123ff4528404f813a13ba01ec4e700c100c65c4872c805f12ac016d0b3012d00a622d8010800b00140088029005a02640028473220230b42599111097e17ec015402d800a11cc0064029897a001200dc4f100a900362968372800b01ec01491030052177c30380050a6a422c071801b005e13c41bd4005800a00f4014800d009e00c402d8051095212e43dd810f01ae00b4070405b8062000c00286070976016a018c04f007a00342558051098206bc0168031002100b67f68f4f0a2a00b2028c03d11f9013e01e8fed1f6200a41b2800d000a12c400a85df0c0e001c027846700a20d5407882df0b6e0a8414f8095155e152425584cb08123dcc46080bb130201944c2404f8a5a00f47f684bb0052013c0d78003000a181c02dc2ff00ed013e63c89aa807b3ec415d831d00520034008852d009e00c401e404f98f2283201ecfb1000e177c002800d005241cc18e82bb0c4e14b400884b3054a028c5458d63007a07bc23188c1130100f600883310872001c25986071472027c0848779007a2a2c060827e807b036c233402d880a080c4084029802200347d8800305c62cec29584b32212011c4de84131fda427c06a8029010a0204823809f01723c8c44a83a5075601cc6a0400da1ee0016303803d000a003425c8092801b028401e805b0a5a1c6484583090962001426084b90bbe181c85a871906120054008800d009e109c215805f02b200b2006c1eb01de0374006402da33e00b2002c005007a018c184910080c714a48844005807a016c002804680b712f402d405f85fa189202dc05f221214a401e805f0966016a02fc473002214b41b98098808f01a4008403d8bbe017c132803d0962011a01ec4130156017c0318265007a00448848068815711cc055805f01920992016c10f005a119c45588a7114a228202fc0d10c2e098c19680d30966017a069c0d10c2e12a413180ab019312c42ef86070142032202fd09f152e3d7a01ec011096612c42ef860700d2144c01e850d0a363fb402f85a500a90346068801108e614b41b9852b221212f404c40d18c0e037406840b98172211c103845d128e0e7406f40d1865a12cc00180f701a6427c00185df01a103de87c84ca81c3211c070800680c712c42ef84b304ca165406b84b3097612c42ef85950156181c05082430192305c03192188147028c26540a78846137405340f589620052019c03316cd032601980c881e700cc1bf40db8066036a078c033022103be01981c881db00cc19940eb80662c5a074c03318f5039e019843c81cb) (ReplayFast.packedGroup 6 0xc4485806d129100462ec80ab09a6142439e87210c9d003e0048005005a2a54024800d006a01a4808863100fa101c1ff85b50102077c0f891e70a9a2a6c0218305017e2bf2006c02d006a004400640058952012426540038012001c27c8b8f000a000c0e9800103ce008c05c8013001e04f409f80c5019a36247698e7300223f52007c005171e000c00080b90026156c27c81d303ce008c02080390f0a0d3a001c005171e008c27c8003000202f40f38c63001e074c76c400f804613e428080ab019e0344755807f1daa479c7b98ec11a32230a001c005004600040f38003001e01b463189df03b2295a007c98d0007001400081e7171e008c2ae84f90c36074c001830500ce00fc76c400389f2074c011800300da003a001c003194614040158c74801f13e40e9800103ce008c035800f0056006403d8ed88033019400c85010076412c78d40199dd2412c770400f804613e47b28ed10a023cac77c904b23ce3c5a002cb8f09f200642b0855f0aba003c5c7804b008a001c011805300da0014659850118ea00ac0268ca2800b030430d8033003a0012029cb8f009615842af855d001e01144ca404d860a010a022c007048a008c27c80ab01720064023805900da01ac022804d1e050116011802b1eca00ec1878044809b0914011861b04ee3c6c11a803b008a0c3c02b8f6480972e3c003802309f2294c00c804700da263200cc39703960062023c0ab017232ca020cc510a023172010c02100a500fe0558042801f0a940044003801e000a01dc079000500e6160800280570aec0014023809a000a008c001087612a40ff817d005500260048002801b000c0268046800700bc020801100060032008c02d21660e5c1ca81cb002202d401c400d897a008a001c00300e60032008c02d216600441cb40398006017c03e80e305a9004600180b700fa01c2001c12b0005002e051806e8007010425e803b00720044016802f007e40340058c930006323a005c02f007e01b4067800b1e7d00460208039002242cc03080f3220100ee025803b0071012e25e80408077012c0208007216600bc03a8c8f0f36032401d8f3c809700bc01f404180c61304025812b0081018e01680630071012e02f804a80c70214041900d00c63d52042c085011e02ec64840859e9a032464c4083815e033c64c40818106020405d80af1939020e6508f63019a3d9a040cca3019e3d9203fc039009a3b6a001c0030371003e03f800e80fb000c15840798b36003a03ac003134901ce1fa800e80e301d4007406f86fa003a034c535001d002e001800a80cf000c0444065800645fa030c5f7001d017e2f1800e80bb000c596405b8006298a02bc003064501560018a6a80a7000c5344051800623d2027c003136d01362fd800e809717f4007404988e6003a021c00314c900fe0018320800b0014497403d8952009c03980d2807300e4003403b9116092c00785f709e2029201cc0391d1a00ec25f806e8077325c8478db1027a3d7401c84bf1d1900e664b8139160a423c6d8403780da001a01ac4a9201a0d6a018c90b01722a5200ec00f095211cc29681ff004e007c00784a908e6007200fc0030eb64042004c00305c500164c9800314c6001c0cf800f0a5a00145c48a83150e007c37680090095007e0078005151e000c531800714a202e403681450cde1472004c0030bfe16fc5318555003d000e00780030bf600c401a810f0012001c01b8dad007201b460340398062464a01bc00f006200d40878009000e0dcc603852900da266c8068995015636ba018c07d001d0036006800e805b14ac007c001001d0096041804c802f155401d400f805e010c007802f009e00f404a8037007e00bc01e8051005a025401b800f004a016c26d80650062005c024402580a201540178039007a00b40128069244a2ecc397402d805a01c4065805c80a3020400780250b7e024c01c8056801f003c028403f807e02a2021c00f007a0214028400f8086003c0164043808600940168053011a027403340438a4e024201dc09d16b500b602f8043000200b40f38065001200ec5d480e48077000402f8043036200b40f38065000e30b45d1908f007200ea02fc001008600b40f38065001201841b9810f1b0d015e017803d009e01e4000875d0e6a015c43b404380a2010c017805f109a024c027803d012a0c1401b849d1c0a00c2008c0111922033c7a34011802203246494067810200bc012805f00cd01ce70f844280df385c7ae8137192d019e0328fbc80c702ec649405b8fb2025c2f4829a80af0094049858d09d101360438014807739c462d81331bdd007683b9010803302b405883c6801342cc01d80350012000402d8003003a079c40b805b06e60064033403589560bec015d0b300ed002603e80fd006a1ea40d884a905f6062400085030892440c026802b005a0ba404890d706ee42cc2f48009014e1aaa01ac07d000e00d4016802f00de000403281e71a2e018c0368c56806b01f4048800100fa00b40f3806505d2009404e803700ba17a400484ef0e6e1ce438086b5065e01f40008025013a00b402e802f00de02a401a808b0186095c2998d1a805712a40d882fb03121eac015400980fa15e42bb80090366015c84f40098aee15e407e802f095203543d482fb104606242818449213e4044004804d0132)) (q (ReplayFast.packedGroup 4 0x14004800d0522002c001800113d6001c03690b301ba205c0878c12801b002c003806d1915002e002800300022a1c003845f1525000e002802f005a000c5478ab306da002c00380c1001a1c3c39a82dc801b00140178a8f09fe4144006400b800a00bc0018a8f06da00244f980370021000e002802d0012001c036800b00062794544800f0ea1000e005800700da00b4004836d002227b426785d3000602cc004872f1f12187c18289de80232024007c69d018d002e002802d00162e7c002800715120db406085ff0aaa0ed2005c00b0bfe005a005c0030ba6002400583050135002e0028a51037a125c005400d927a002e04f800a80130004004802d00a90026002800700b603040108042800b00bc002800907f24042004c009013e0284013802301a6003400a811502ee01da006c0a1004e008c4448443004a027c02f83531552006c01e4005800a003c011800d01a5003e008800f0012001400f84ad005a008c0068035088a16d4212908b202201f420383ff0102077c8f3854d002600640158305000e00744d8402b80a2013c00ec06d0172252200ccb0b060a0172009c0ab00063de47bb80bb196900460078009000a00b44d08049001a00d403490110c6201f420383ff0b6a077c0f891e70a9a00445c1890f00da011a008c0490022) (ReplayFast.packedGroup 0 0x5005e00040018993133226842ff89950052105c12f40038046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28677 : (runProg 6 (evenMask 217) (s28677,get4 s28677 0) p28677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h84 h88 h90 h93 h100 h102 h107 h111 h112 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4174 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5230 u93 93),Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z6735 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7223,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4588,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2319 u47 47),(R (R (R Z6829 u28 28) u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3469,(R Z7424 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4859 u76 76) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1553,(R (R Z5558 u93 93) u107 107),Z1553,Z1553⟩,⟨Z2632,Z6927,Z2632,Z2632⟩,⟨Z3677,Z7613,Z3677,Z3677⟩⟩,⟨⟨Z693,(R (R Z5064 u84 84) u107 107),Z693,Z693⟩,⟨Z1767,Z5859,Z1767,Z1767⟩,⟨Z2866,Z7083,Z2866,Z2866⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5280 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7266,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R (R Z5393 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6851 u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3512,Z7489,Z3512,Z3512⟩⟩,⟨⟨Z515,(R (R Z4921 u26 26) u90 90),Z515,Z515⟩,⟨(R (R Z1602 u79 79) u93 93),Z5615,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2656,Z6967,Z2656,Z2656⟩,⟨Z3735,(R (R Z7690 u28 28) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z772,(R (R (R Z5087 u26 26) u84 84) u90 90),Z772,Z772⟩,⟨Z1823,Z6030,Z1823,Z1823⟩,⟨(R u121 Z2951 121),Z7113,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4295 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),(R (R Z5319 u26 26) u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2180,(R (R Z6782 u68 68) u88 88),Z2180,Z2180⟩,⟨Z3352,Z7302,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4772 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6885,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3572,(R Z7518 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z569 u28 28),Z4960,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5674 u100 100) u107 107),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2761,Z7009,Z2761,Z2761⟩,⟨Z3789,(R Z7736 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5134 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1911,(R Z6410 u28 28),Z1911,Z1911⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7152,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4375 u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1119,Z1119⟩,⟨Z2250,(R Z6801 u68 68),Z2250,Z2250⟩,⟨Z3413,(R Z7358 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,Z5502,Z1427,Z1427⟩,⟨(R u121 Z2550 121),Z6904,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,Z7574,Z3619,Z3619⟩⟩,⟨⟨Z654,Z5016,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5759 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2843,(R Z7058 u28 28),Z2843,Z2843⟩,⟨Z3858,Z7772,Z3858,Z3858⟩⟩,⟨⟨Z897,(R (R Z5195 u26 26) u90 90),Z897,Z897⟩,⟨(R u38 Z1947 38),(R Z6716 u68 68),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u121 Z3046 121),Z7195,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4192 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5237,Z961,Z961⟩,⟨Z2030,(R Z6739 u68 68),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7241 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z247,(R Z4608 u107 107),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5377 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2330,(R (R Z6834 u68 68) u88 88),Z2330,Z2330⟩,⟨Z3473,(R Z7444 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z484,(R (R Z4874 u76 76) u107 107),Z484,Z484⟩,⟨Z1563,(R Z5573 u93 93),Z1563,Z1563⟩,⟨(R Z2637 u52 52),Z6934,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3707,(R (R Z7633 u28 28) u88 88),Z3707,Z3707⟩⟩,⟨⟨Z701,(R Z5072 u84 84),Z701,Z701⟩,⟨Z1779,(R Z5959 u68 68),Z1779,Z1779⟩,⟨(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),Z7088,(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨(R u121 Z2128 121),(R Z6759 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u128 128),Z7274,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4746 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5404 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6858 u68 68),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3521,Z7495,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z4938 u26 26) u90 90) u93 93),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1606,Z5627,Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z6978,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3741,(R Z7698 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R Z783 u48 48),(R Z5101 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1831,Z6116,Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z7124 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4307 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5325 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2187,(R Z6787 u68 68),Z2187,Z2187⟩,⟨Z3359,(R Z7310 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z4783 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z5444 u100 100),Z1379,Z1379⟩,⟨(R u112 Z2498 112),Z6889,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3591,(R Z7525 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z609,(R Z4979 u100 100),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5681 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u118 118),Z7033,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3806,(R Z7742 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R Z5156 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u102 102),Z6434,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z3018,Z7159,Z3018,Z3018⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4400 u93 93),Z156,Z156⟩,⟨(R Z1127 u118 118),(R (R Z5346 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2257,(R (R Z6807 u68 68) u88 88),Z2257,Z2257⟩,⟨Z3425,Z7384,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5522 u93 93) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2581 u52 52),Z6910,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,(R Z7584 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z676 u30 30),(R Z5023 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u38 Z1724 38),Z5777,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2850 u56 56),Z7063,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3862,Z7793,Z3862,Z3862⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5200 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z6720 u68 68) u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z7203,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4220 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z5245,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6743 u68 68),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7249 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z294,Z4627,Z294,Z294⟩,⟨Z1193,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1193,Z1193⟩,⟨Z2339,(R (R Z6840 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3498,Z7457,Z3498,Z3498⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4903 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,(R Z5582 u93 93),Z1574,Z1574⟩,⟨(R u116 Z2644 116),Z6939,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,(R Z7644 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5998 u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),Z7098,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,Z5308,Z1047,Z1047⟩,⟨Z2157,(R Z6766 u68 68),Z2157,Z2157⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R Z5410 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z6864 u68 68),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩,⟨⟨Z550,(R (R (R Z4943 u26 26) u90 90) u107 107),Z550,Z550⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5648,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R Z6988 u88 88),Z2719,Z2719⟩,⟨Z3776,(R Z7708 u88 88),Z3776,Z3776⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z5110 u84 84) u93 93),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1842 u52 52),Z6176,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2959 121),(R Z7132 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1089,Z1089⟩,⟨Z2209,(R Z6793 u68 68),Z2209,Z2209⟩,⟨Z3378,(R Z7333 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,(R Z5453 u100 100),Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z7535,Z3606,Z3606⟩⟩,⟨⟨Z632,Z4987,Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z5694 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7043 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3824,(R Z7748 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R Z5166 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1930 38),Z6602,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3022 57),Z7173,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4073 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4480 u100 100) u107 107),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5351 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u48 48),(R Z6812 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3439,Z7403,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4826 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R (R Z5530 u93 93) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 Z2589 116),Z6918,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7591 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z681,Z5050,Z681,Z681⟩,⟨Z1758,(R Z5809 u107 107),Z1758,Z1758⟩,⟨(R u120 Z2854 120),Z7070,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3868,Z7808,Z3868,Z3868⟩⟩,⟨⟨Z917,(R (R Z5206 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z6725 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7208,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5257 u100 100),Z976,Z976⟩,⟨(R u57 Z2089 57),(R Z6749 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7253 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4686,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1207 u56 56),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩,⟨⟨Z499,(R (R Z4912 u84 84) u107 107),Z499,Z499⟩,⟨Z1586,(R Z5590 u100 100),Z1586,Z1586⟩,⟨(R u116 Z2648 116),Z6955,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3722,Z7668,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R Z6010 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7107 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4283 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1062,(R (R Z5314 u26 26) u90 90),Z1062,Z1062⟩,⟨Z2166,(R Z6774 u68 68),Z2166,Z2166⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4766 u76 76) u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1369,(R (R Z5417 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6870 u68 68),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3546,(R Z7514 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z557,(R (R Z4948 u26 26) u90 90),Z557,Z557⟩,⟨Z1644,(R Z5667 u100 100),Z1644,Z1644⟩,⟨Z2743,(R Z6996 u28 28),Z2743,Z2743⟩,⟨Z3783,(R Z7723 u88 88),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z814 1),(R Z5126 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1873 38),Z6336,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2963 121),Z7145,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4347,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5335 u26 26) u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,(R Z6797 u68 68),Z2242,Z2242⟩,⟨Z3386,(R Z7354 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R (R Z4793 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1390,Z5482,Z1390,Z1390⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7548,Z3613,Z3613⟩⟩,⟨⟨(R Z650 u93 93),(R Z5000 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1698 65),(R Z5701 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7054,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3835,(R Z7754 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z877,(R Z5188 u84 84),Z877,Z877⟩,⟨(R u38 Z1939 38),Z6638,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3032 57),Z7182,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2304,(R (R Z6818 u68 68) u88 88),Z2304,Z2304⟩,⟨Z3446,(R Z7413 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4839 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5546 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,⟨Z3663,Z7601,Z3663,Z3663⟩⟩,⟨⟨Z686,(R (R (R Z5057 u26 26) u84 84) u90 90),Z686,Z686⟩,⟨(R Z1762 u100 100),Z5823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2858 120),Z7075,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3876,Z7829,Z3876,Z3876⟩⟩,⟨⟨Z928,(R (R Z5223 u93 93) u100 100),Z928,Z928⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6731 u68 68),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u116 Z3106 116),(R Z7217 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4176 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,(R Z5231 u93 93),Z954,Z954⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6736 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7227 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2320,(R (R Z6831 u68 68) u88 88),Z2320,Z2320⟩,⟨Z3470,(R (R Z7434 u28 28) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z462,(R Z4866 u76 76),Z462,Z462⟩,⟨Z1554,(R Z5560 u93 93),Z1554,Z1554⟩,⟨Z2633,Z6928,Z2633,Z2633⟩,⟨Z3689,Z7614,Z3689,Z3689⟩⟩,⟨⟨Z695,(R Z5067 u84 84),Z695,Z695⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨Z2869,(R Z7084 u88 88),Z2869,Z2869⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5283 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z6756 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u111 Z3254 111),Z7267,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4742 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5395 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6852 u68 68),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3515,(R Z7491 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z518,(R Z4925 u100 100),Z518,Z518⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5623 u107 107),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,⟨Z3737,(R (R Z7692 u28 28) u88 88),Z3737,Z3737⟩⟩,⟨⟨Z779,(R (R Z5088 u84 84) u93 93),Z779,Z779⟩,⟨Z1825,Z6032,Z1825,Z1825⟩,⟨(R u121 Z2952 121),Z7114,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4298 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u93 93),(R (R Z5321 u26 26) u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2183,(R (R Z6783 u28 28) u68 68),Z2183,Z2183⟩,⟨Z3353,Z7303,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4775 u76 76) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R Z5431 u100 100),Z1376,Z1376⟩,⟨(R u112 Z2491 112),Z6886,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3575,(R Z7522 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4967 u93 93) u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z5675 u100 100) u107 107),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2764,Z7017,Z2764,Z2764⟩,⟨Z3801,(R Z7737 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5136 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R Z6411 u28 28),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7153,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5342 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2251,(R Z6802 u68 68),Z2251,Z2251⟩,⟨Z3415,Z7366,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4799 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5509 u93 93) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6905,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R (R Z7578 u28 28) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z657,Z5017,Z657,Z657⟩,⟨Z1706,Z5762,Z1706,Z1706⟩,⟨(R Z2846 u56 56),Z7059,(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩,⟨⟨Z909,(R (R (R Z5196 u26 26) u90 90) u100 100),Z909,Z909⟩,⟨(R u38 Z1949 38),(R Z6717 u68 68),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z3048 121),Z7197,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4200 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5238 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z2031 38),(R Z6740 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7243 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4614 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1174 71),(R (R Z5378 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2332 111),(R (R Z6835 u68 68) u88 88),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3475,(R Z7446 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4897 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1564,(R Z5577 u93 93),Z1564,Z1564⟩,⟨(R u116 Z2640 116),(R Z6936 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,(R Z7637 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z702,(R (R (R Z5073 u26 26) u84 84) u90 90),Z702,Z702⟩,⟨Z1787,(R Z5962 u68 68),Z1787,Z1787⟩,⟨(R u57 Z2938 57),Z7091,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5302,Z1032,Z1032⟩,⟨(R Z2131 u107 107),(R Z6760 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3317,Z7278,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z321 71),(R Z4747 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5406 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6859 u68 68),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3522,Z7497,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4939 u26 26) u90 90),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6982 u28 28) u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3756,(R Z7701 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R Z784 u48 48),(R (R Z5102 u84 84) u93 93),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1833,Z6142,Z1833,Z1833⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4308 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5326 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2188,(R Z6788 u68 68),Z2188,Z2188⟩,⟨Z3373,Z7313,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R Z5446 u100 100),Z1381,Z1381⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6890 u88 88),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3593,(R Z7526 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z620,Z4981,Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5683 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u118 118),Z7037,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3818,(R Z7743 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5157 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z6506 u88 88),Z1923,Z1923⟩,⟨(R u57 Z3019 57),Z7163,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z4404 u93 93),Z159,Z159⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5347 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2258,(R (R Z6808 u28 28) u68 68),Z2258,Z2258⟩,⟨Z3427,Z7398,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4816 u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2582 u52 52),Z6911,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z677 u30 30),(R Z5027 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1726,Z5784,Z1726,Z1726⟩,⟨Z2851,Z7064,Z2851,Z2851⟩,⟨Z3863,Z7797,Z3863,Z3863⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5202 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u107 107),(R Z7204 u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4232,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z5248 u100 100),Z969,Z969⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z6744 u68 68),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u126 Z3199 126),(R Z7250 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4636,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1203,Z1203⟩,⟨Z2346,(R (R Z6841 u28 28) u68 68),Z2346,Z2346⟩,⟨Z3500,Z7461,Z3500,Z3500⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1578,(R Z5586 u93 93),Z1578,Z1578⟩,⟨(R u116 Z2645 116),Z6941,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,(R Z7645 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),(R Z6001 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2942 57),Z7100,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,Z5309,Z1049,Z1049⟩,⟨Z2159,(R (R Z6769 u28 28) u68 68),Z2159,Z2159⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5411 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6865 u68 68),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3531,Z7508,Z3531,Z3531⟩⟩,⟨⟨Z551,(R (R Z4944 u26 26) u90 90),Z551,Z551⟩,⟨Z1633,(R (R Z5663 u100 100) u107 107),Z1633,Z1633⟩,⟨Z2735,(R Z6993 u28 28),Z2735,Z2735⟩,⟨Z3778,(R Z7713 u88 88),Z3778,Z3778⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z5113 u84 84) u93 93),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1843 u52 52),Z6206,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2960 121),(R Z7133 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2210 u47 47),(R Z6794 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,(R (R Z7343 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,(R Z5475 u107 107),Z1387,Z1387⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7539,Z3609,Z3609⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4990,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5696 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),Z7046,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,(R Z7749 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R Z5170 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1931 38),Z6610,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3029 57),(R Z7178 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4484 u100 100),Z164,Z164⟩,⟨(R u7 Z1137 7),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2280 112),(R Z6813 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3441,Z7404,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4829 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R (R Z5531 u93 93) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2590 116),Z6919,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3656,(R Z7592 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z682,Z5052,Z682,Z682⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5810 u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2855 120),(R Z7072 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3873,Z7819,Z3873,Z3873⟩⟩,⟨⟨Z921,(R (R Z5207 u26 26) u90 90),Z921,Z921⟩,⟨(R u7 Z1996 7),(R Z6726 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7210,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4255 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5268 u107 107),Z982,Z982⟩,⟨(R u57 Z2093 57),(R Z6750 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3211,Z7258,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),Z4720,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨(R u62 Z2358 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3506,Z7470,Z3506,Z3506⟩⟩,⟨⟨Z500,(R Z4916 u84 84),Z500,Z500⟩,⟨Z1588,(R Z5596 u100 100),Z1588,Z1588⟩,⟨(R u116 Z2649 116),Z6958,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3725,Z7669,Z3725,Z3725⟩⟩,⟨⟨Z758,(R (R (R Z5083 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨Z1819,(R Z6014 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R Z7108 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4284 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2171,(R Z6775 u68 68),Z2171,Z2171⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨Z334,(R (R Z4767 u76 76) u84 84),Z334,Z334⟩,⟨Z1372,(R (R Z5419 u93 93) u100 100),Z1372,Z1372⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6874 u68 68),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3547,(R Z7515 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z559,(R (R Z4950 u26 26) u90 90),Z559,Z559⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5668 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2744,(R Z6997 u28 28),Z2744,Z2744⟩,⟨Z3784,(R Z7729 u88 88),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5128 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1876 38),(R Z6364 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2964 121),Z7146,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4348,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1107,Z1107⟩,⟨Z2244,(R Z6798 u68 68),Z2244,Z2244⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5486,Z1391,Z1391⟩,⟨(R u121 Z2544 121),Z6900,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7557,Z3614,Z3614⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5001 u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1700 65),(R Z5703 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7055,Z2825,Z2825⟩,⟨Z3837,(R Z7755 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z885 u26 26),(R Z5192 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1940 38),(R Z6713 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z3033 57),Z7184,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4560,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2313,(R (R Z6819 u28 28) u68 68),Z2313,Z2313⟩,⟨Z3447,Z7416,Z3447,Z3447⟩⟩,⟨⟨Z436,(R (R (R Z4840 u76 76) u100 100) u107 107),Z436,Z436⟩,⟨(R u126 Z1542 126),(R Z5549 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2625,Z6923,Z2625,Z2625⟩,⟨Z3670,Z7605,Z3670,Z3670⟩⟩,⟨⟨Z689,(R Z5060 u84 84),Z689,Z689⟩,⟨(R Z1763 u102 102),Z5824,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2859 120),Z7077,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3877⟩,⟨⟨Z938,(R Z5225 u93 93),Z938,Z938⟩,⟨(R u71 Z2013 71),(R Z6732 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3117 116),Z7219,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4182 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,(R Z5233 u93 93),Z956,Z956⟩,⟨(R u71 Z2022 71),(R (R Z6737 u68 68) u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2323 111),(R (R Z6832 u68 68) u88 88),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3471,(R Z7437 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4868 u76 76) u107 107),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1557,(R Z5561 u93 93),Z1557,Z1557⟩,⟨(R Z2634 u52 52),Z6932,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,Z7623,Z3691,Z3691⟩⟩,⟨⟨Z699,(R Z5069 u84 84),Z699,Z699⟩,⟨Z1771,Z5868,Z1771,Z1771⟩,⟨Z2877,(R Z7085 u28 28),Z2877,Z2877⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4263 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5284 u107 107),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6757 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u111 Z3256 111),Z7268,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4743 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R (R Z5396 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6856 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z7492,Z3517,Z3517⟩⟩,⟨⟨Z519,Z4936,Z519,Z519⟩,⟨(R Z1604 u79 79),(R Z5624 u107 107),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2665,Z6975,Z2665,Z2665⟩,⟨Z3738,(R (R Z7693 u28 28) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R Z780 u48 48),(R Z5089 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1827,(R Z6057 u88 88),Z1827,Z1827⟩,⟨(R u121 Z2953 121),(R (R Z7118 u28 28) u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4300 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5322 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2185,(R Z6785 u68 68),Z2185,Z2185⟩,⟨Z3355,Z7308,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z339 7),(R Z4779 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,(R Z5434 u107 107),Z1377,Z1377⟩,⟨(R u112 Z2493 112),Z6887,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3579,(R Z7523 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z572 u28 28),(R Z4969 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1659,(R (R Z5676 u100 100) u107 107),Z1659,Z1659⟩,⟨(R Z2766 u118 118),Z7018,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3803,(R Z7740 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5137 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u102 102),(R Z6412 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7154,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2252,(R Z6805 u68 68),Z2252,Z2252⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z401 1),(R Z4800 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5512 u93 93) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2556,(R Z6906 u88 88),Z2556,Z2556⟩,⟨Z3642,(R Z7581 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨(R Z2848 u56 56),Z7060,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3860,Z7778,Z3860,Z3860⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1950 38),(R Z6718 u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z3055 121),Z7198,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4208 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z5242,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2043 38),(R Z6741 u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u62 Z3181 62),(R Z7244 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z268,(R Z4618 u107 107),Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R Z5380 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2334 111),(R (R Z6838 u68 68) u88 88),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3489,(R Z7448 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z488 u76 76),(R Z4899 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,(R Z5579 u93 93),Z1566,Z1566⟩,⟨(R u116 Z2642 116),Z6937,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,(R Z7639 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z704,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z704,Z704⟩,⟨Z1788,(R Z5964 u68 68),Z1788,Z1788⟩,⟨(R u57 Z2939 57),(R Z7096 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨Z2136,(R Z6763 u68 68),Z2136,Z2136⟩,⟨Z3318,Z7279,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),(R Z4749 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R (R Z5407 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u126 Z2393 126),(R Z6862 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7502 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z547,(R (R (R Z4940 u26 26) u90 90) u100 100),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5643,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6985 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3763,(R Z7705 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z798,(R (R Z5105 u84 84) u93 93),Z798,Z798⟩,⟨Z1836,Z6149,Z1836,Z1836⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4310 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1086,Z1086⟩,⟨Z2198,(R Z6789 u68 68),Z2198,Z2198⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5448 u100 100),Z1384,Z1384⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,⟨Z3595,(R Z7527 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z621,(R Z4982 u107 107),Z621,Z621⟩,⟨(R u1 Z1674 1),(R Z5685 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2771,Z7038,Z2771,Z2771⟩,⟨Z3821,(R Z7744 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5163 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1925 38),(R Z6518 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3020 57),Z7166,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4064⟩⟩,⟨⟨⟨Z161,(R Z4408 u93 93),Z161,Z161⟩,⟨Z1129,(R (R Z5348 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2262,(R Z6810 u68 68),Z2262,Z2262⟩,⟨Z3428,(R Z7400 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4824 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5524 u93 93) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2584 u52 52),Z6912,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z679,(R Z5028 u107 107),Z679,Z679⟩,⟨(R u38 Z1729 38),Z5785,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2852 120),Z7068,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3864,Z7798,Z3864,Z3864⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5203 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),(R Z6723 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7205 u28 28),Z3071,Z3071⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5249 u100 100) u107 107),Z971,Z971⟩,⟨Z2083,(R Z6747 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7251 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4648,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1205 u56 56),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2348,(R (R Z6842 u28 28) u68 68),Z2348,Z2348⟩,⟨Z3501,Z7463,Z3501,Z3501⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4909 u84 84) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1579,(R Z5588 u100 100),Z1579,Z1579⟩,⟨(R u116 Z2646 116),Z6942,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,(R Z7648 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6002 u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2943 57),Z7102,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4280 u26 26) u90 90) u107 107),Z35,Z35⟩,⟨Z1053,Z5312,Z1053,Z1053⟩,⟨Z2162,(R Z6770 u68 68),Z2162,Z2162⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5413 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R Z6868 u68 68),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3534,(R (R Z7512 u28 28) u88 88),Z3534,Z3534⟩⟩,⟨⟨Z553,(R (R Z4946 u26 26) u90 90),Z553,Z553⟩,⟨Z1635,(R Z5664 u100 100),Z1635,Z1635⟩,⟨Z2740,(R Z6994 u28 28),Z2740,Z2740⟩,⟨Z3780,(R Z7714 u88 88),Z3780,Z3780⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5114 u84 84) u93 93),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1844 u52 52),Z6220,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2961 121),Z7140,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4336 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1100 u30 30),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2212 u47 47),(R (R Z6795 u68 68) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3384,(R Z7346 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R Z5479 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2538 121),Z6895,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z7542,Z3610,Z3610⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4993 u100 100) u107 107),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5698 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7048,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3830,(R Z7750 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z859,(R Z5171 u84 84),Z859,Z859⟩,⟨(R u38 Z1933 38),Z6614,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z3030 57),Z7179,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4084⟩⟩,⟨⟨⟨Z166,(R Z4500 u100 100),Z166,Z166⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6814 u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3443,Z7407,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R Z4833 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R (R Z5542 u93 93) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2602 116),Z6920,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3658,(R Z7593 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z683,Z5053,Z683,Z683⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5812 u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2856 120),Z7073,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3874,Z7823,Z3874,Z3874⟩⟩,⟨⟨Z922,Z5216,Z922,Z922⟩,⟨(R u71 Z2007 71),(R Z6727 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7211,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4256 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5271,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z6751 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7261,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5391 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6849 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3509,Z7479,Z3509,Z3509⟩⟩,⟨⟨Z503,(R Z4919 u84 84),Z503,Z503⟩,⟨Z1597,(R Z5597 u100 100),Z1597,Z1597⟩,⟨Z2651,(R Z6961 u28 28),Z2651,Z2651⟩,⟨Z3729,(R (R Z7688 u28 28) u88 88),Z3729,Z3729⟩⟩,⟨⟨Z759,(R (R (R Z5084 u26 26) u84 84) u90 90),Z759,Z759⟩,⟨Z1820,(R Z6016 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2948 57),Z7111,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4291 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R (R Z5317 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2173,(R Z6779 u68 68),Z2173,Z2173⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5422 u93 93) u107 107),Z1373,Z1373⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6880 u68 68),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3548,(R Z7516 u88 88),Z3548,Z3548⟩⟩,⟨⟨Z561,(R (R Z4951 u26 26) u90 90),Z561,Z561⟩,⟨(R Z1655 u128 128),(R Z5670 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2757,(R Z7000 u28 28),Z2757,Z2757⟩,⟨Z3786,(R Z7733 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1879 38),Z6374,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7147,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1108,Z1108⟩,⟨Z2245,(R Z6799 u68 68),Z2245,Z2245⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z5494,Z1392,Z1392⟩,⟨(R u121 Z2547 121),Z6901,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7563,Z3615,Z3615⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5753 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z7056,Z2836,Z2836⟩,⟨Z3840,(R Z7759 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z887,(R (R Z5193 u26 26) u90 90),Z887,Z887⟩,⟨(R u38 Z1945 38),(R Z6714 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3034 57),Z7188,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4568,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u47 47),(R Z6822 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3454,Z7418,Z3454,Z3454⟩⟩,⟨⟨Z440,(R (R Z4843 u76 76) u100 100),Z440,Z440⟩,⟨(R u126 Z1546 126),(R (R Z5555 u93 93) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2626,Z6924,Z2626,Z2626⟩,⟨Z3672,Z7607,Z3672,Z3672⟩⟩,⟨⟨Z690,(R (R Z5061 u84 84) u100 100),Z690,Z690⟩,⟨(R (R Z1764 u100 100) u102 102),Z5830,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2860 120),Z7078,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3878⟩,⟨⟨Z940,(R (R Z5226 u93 93) u107 107),Z940,Z940⟩,⟨(R u71 Z2016 71),(R Z6733 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z7220,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4191 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5235 u100 100),Z958,Z958⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z6738 u28 28) u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7234,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4604 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5376 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2325 111),(R (R Z6833 u68 68) u88 88),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3472,(R Z7440 u88 88),Z3472,Z3472⟩⟩,⟨⟨Z473,(R (R Z4872 u76 76) u107 107),Z473,Z473⟩,⟨Z1560,(R Z5562 u93 93),Z1560,Z1560⟩,⟨(R Z2635 u52 52),Z6933,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,Z7629,Z3696,Z3696⟩⟩,⟨⟨Z700,(R Z5071 u84 84),Z700,Z700⟩,⟨Z1773,(R Z5957 u68 68),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7087,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,Z5299,Z1024,Z1024⟩,⟨(R u121 Z2126 121),(R Z6758 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u111 Z3257 111),Z7273,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4745 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1352,(R (R Z5403 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u126 Z2384 126),(R Z6857 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z7494,Z3519,Z3519⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4937 u26 26) u90 90),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5626,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6976,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3739,(R (R Z7696 u28 28) u88 88),Z3739,Z3739⟩⟩,⟨⟨(R Z782 u48 48),(R Z5100 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1829,Z6074,Z1829,Z1829⟩,⟨(R u121 Z2954 121),(R Z7119 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4306 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5323 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2186,(R Z6786 u68 68),Z2186,Z2186⟩,⟨Z3357,(R Z7309 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z340 7),(R Z4782 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨(R u112 Z2495 112),Z6888,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3589,(R Z7524 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z599,(R Z4973 u93 93),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5678 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u118 118),Z7027,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3805,(R Z7741 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R Z5151 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u102 102),Z6422,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7158,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4056⟩⟩,⟨⟨⟨Z155,(R Z4399 u93 93),Z155,Z155⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5344 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2256,(R Z6806 u68 68),Z2256,Z2256⟩,⟨Z3424,Z7379,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z402 1),(R Z4812 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5516 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2560,Z6909,Z2560,Z2560⟩,⟨Z3644,(R Z7582 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z675 u30 30),Z5020,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u38 Z1723 38),Z5767,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2849 u56 56),Z7061,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3861,Z7787,Z3861,Z3861⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R Z6719 u68 68),Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z7202,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4216,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5243,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6742 u68 68),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 Z3191 62),(R Z7248 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z287,(R Z4620 u107 107),Z287,Z287⟩,⟨(R Z1177 u88 88),(R (R Z5381 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u111 Z2336 111),(R (R Z6839 u28 28) u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3495,(R Z7449 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4900 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1569,(R Z5580 u93 93),Z1569,Z1569⟩,⟨(R u116 Z2643 116),Z6938,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,(R Z7643 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R Z5972 u68 68),Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5306,Z1046,Z1046⟩,⟨Z2151,(R Z6764 u68 68),Z2151,Z2151⟩,⟨Z3319,Z7283,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),(R Z4750 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1361,(R (R Z5408 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6863 u68 68),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3525,Z7503,Z3525,Z3525⟩⟩,⟨⟨Z548,(R (R Z4942 u26 26) u90 90),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5646,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6987 u88 88),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3775,(R Z7707 u88 88),Z3775,Z3775⟩⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1839 u52 52),Z6151,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2958 121),(R Z7130 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4311 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1088,Z1088⟩,⟨Z2204,(R Z6792 u68 68),Z2204,Z2204⟩,⟨Z3376,Z7328,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R Z5452 u100 100),Z1385,Z1385⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z625,Z4986,Z625,Z625⟩,⟨(R u1 Z1675 1),(R Z5693 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2777 62),Z7040,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R Z7747 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5164 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1928 38),(R Z6538 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3021 57),Z7169,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4420 u93 93),Z162,Z162⟩,⟨(R u7 Z1132 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2263 u48 48),(R Z6811 u68 68),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3434,(R Z7401 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4825 u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5526 u93 93) u100 100),Z1461,Z1461⟩,⟨(R Z2586 u52 52),Z6913,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨Z1746,(R Z5794 u107 107),Z1746,Z1746⟩,⟨(R u120 Z2853 120),Z7069,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3866,Z7799,Z3866,Z3866⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5204 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6724 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7207,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z5256 u100 100),Z973,Z973⟩,⟨(R u57 Z2086 57),(R Z6748 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z7252 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4679,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1206 u56 56),(R (R (R Z5386 u26 26) u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2354 62),(R (R Z6843 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,Z7464,Z3503,Z3503⟩⟩,⟨⟨Z497,(R Z4911 u84 84),Z497,Z497⟩,⟨Z1584,(R (R Z5589 u100 100) u107 107),Z1584,Z1584⟩,⟨(R u116 Z2647 116),(R Z6949 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3719,Z7656,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6003 u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4282 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1056,Z1056⟩,⟨Z2164,(R Z6772 u68 68),Z2164,Z2164⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R (R Z5414 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6869 u68 68),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3545,(R Z7513 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z555,(R (R Z4947 u26 26) u90 90),Z555,Z555⟩,⟨Z1638,(R Z5666 u100 100),Z1638,Z1638⟩,⟨Z2741,(R Z6995 u28 28),Z2741,Z2741⟩,⟨Z3782,(R Z7717 u88 88),Z3782,Z3782⟩⟩,⟨⟨Z811,(R Z5122 u84 84),Z811,Z811⟩,⟨Z1871,Z6245,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7141,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R (R Z5334 u26 26) u90 90) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2214 u47 47),(R (R Z6796 u28 28) u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3385,(R Z7349 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1389,(R Z5480 u107 107),Z1389,Z1389⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7547,Z3611,Z3611⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4994 u100 100),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5700 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),Z7049,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R Z7753 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨(R u38 Z1937 38),Z6634,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3031 57),Z7181,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4506 u100 100),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z6817 u68 68),Z2295,Z2295⟩,⟨Z3445,(R Z7412 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),(R Z4837 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5543 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2611 u118 118),(R Z6921 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7596 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z684,Z5056,Z684,Z684⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5816 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2857 120),Z7074,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3875,Z7826,Z3875,Z3875⟩⟩,⟨⟨Z926,Z5221,Z926,Z926⟩,⟨(R u71 Z2010 71),(R Z6730 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3105 116),(R Z7216 u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5276,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2099 57),(R (R Z6753 u68 68) u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3233 u64 64),Z7265,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4739 u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R (R Z5392 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),(R Z6850 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3510,Z7485,Z3510,Z3510⟩⟩,⟨⟨Z514,(R Z4920 u84 84),Z514,Z514⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5608 u107 107),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2655,Z6964,Z2655,Z2655⟩,⟨Z3733,(R (R Z7689 u28 28) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z770,(R (R (R Z5086 u26 26) u84 84) u90 90),Z770,Z770⟩,⟨Z1822,Z6029,Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z7112,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4292 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u93 93),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2177,(R Z6780 u68 68),Z2177,Z2177⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4771 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R Z5425 u93 93),Z1374,Z1374⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6884,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3550,(R Z7517 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z564,Z4956,Z564,Z564⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5672 u100 100) u107 107),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2758,Z7005,Z2758,Z2758⟩,⟨Z3787,(R Z7734 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5132 u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R Z6409 u28 28),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7148,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4356,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1110,Z1110⟩,⟨Z2246,(R Z6800 u68 68),Z2246,Z2246⟩,⟨Z3412,(R Z7357 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6903,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z653,Z5015,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5757 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,(R Z7057 u88 88),Z2842,Z2842⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1946 38),(R Z6715 u68 68),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u121 Z3045 121),(R Z7192 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4576,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u47 47),(R Z6825 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3458,Z7419,Z3458,Z3458⟩⟩,⟨⟨Z453,(R (R Z4847 u76 76) u100 100),Z453,Z453⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5557 u93 93) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2629,Z6925,Z2629,Z2629⟩,⟨Z3675,Z7608,Z3675,Z3675⟩⟩,⟨⟨Z692,(R Z5063 u84 84),Z692,Z692⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨Z2862,Z7082,Z2862,Z2862⟩,Z3879⟩,⟨⟨Z942,(R Z5229 u93 93),Z942,Z942⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6734 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7222,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28677 ok28677)
