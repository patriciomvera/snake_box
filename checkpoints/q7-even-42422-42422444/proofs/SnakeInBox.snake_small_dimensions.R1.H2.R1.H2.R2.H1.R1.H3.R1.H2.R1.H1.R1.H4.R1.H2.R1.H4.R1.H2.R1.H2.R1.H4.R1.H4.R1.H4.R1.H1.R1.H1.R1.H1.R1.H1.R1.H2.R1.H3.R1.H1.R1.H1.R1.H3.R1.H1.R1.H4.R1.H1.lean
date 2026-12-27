import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s38847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 7969885260326791331908) (lf 90117)) (node (lf 1026915284114751620) (lf 123159932829786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 138000520839176) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 972891874627551240) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 9328836660) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 105557948629044) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1130522264061280282) (lf 1728707) (lf 1728707)) (node (lf 1153058410315055288) (lf 7305604288900155785236) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 9150593966940080570422) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338135) (lf 1130522266879852612) (lf 6510338135) (lf 6510338135)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 10537312397) (lf 11543593004) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 126450683002952) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 127553683800072) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 828759099868315690) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 85771235524636) (lf 8191264204709729747014) (lf 1597573)) (node (lf 1400875) (lf 94561892728876) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1130493675819008012) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 119852807700491) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 136347495612468) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 1130500274633703462) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449862207) (lf 891813891221798932) (lf 7449862207) (lf 7449862207))) (node (node (lf 5838659603) (lf 981870486714007580) (lf 5838659603) (lf 5838659603)) (node (lf 4228341815) (lf 136347495497786) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 1130534362313244752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 7969930271034297679894) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 12214403126) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 112157300277324) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 972868784883023880) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539291) (lf 7305766433879904206896) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 1044957173300052048) (lf 4630585349)) (node (lf 59926672416811) (lf 7527136367765052981292) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 1130500273425743892) (lf 14027448523) (lf 14027448523)) (node (lf 1126035161941164210) (lf 7969732107153134878732) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1035927976698921014) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120901705) (lf 1130514568553513002) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 7969930269934786052116) (lf 3318163) (lf 3318163))) (node (node (lf 153937533648904) (lf 918820091662532636) (lf 153937533648904) (lf 153937533648904)) (node (lf 106115691421873) (lf 1026943867054456890) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 891789696731021320) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 7010528450110397169700) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880251736208) (lf 15435874362) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120453641) (lf 1035947767908483158) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907238) (lf 972874282441244680) (lf 16644907238) (lf 16644907238)) (node (lf 3424615) (lf 999903583229689918) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 1138794) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 8265123224305089069100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 1130512368188047382) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 1071957875780075532) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 123152416636939) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 138002669437008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7674584207470803320854) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 1008892085552283676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9150503900445091135552) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382180388) (lf 747680004065902600) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 1044943976207532068) (lf 3506497) (lf 3506497))) (node (node (lf 15235080355) (lf 15301640264) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 137998105485324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 127556100014088) (lf 7315742765) (lf 7315742765)) (node (lf 3506547) (lf 972891881070067792) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286727) (lf 3408255) (lf 7969903274725300846660) (lf 286727)) (node (lf 10846928735012479320070) (lf 136354072559706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939107644646129676) (lf 138001997414408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040902862) (lf 999917870841004040) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 100059450884107) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 112155286896692) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1130494776941264932) (lf 14564352197) (lf 14564352197)) (node (lf 893021) (lf 7305649324896429572116) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 918839882200645690) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 1130517868967493702) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 7969849206241004863510) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 12885426228) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 1026940568519524424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 882795691481792520) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 936849888971980842) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 85770967367708) (lf 1044949476047454278) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 981879282806980652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 138001058463756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 9329000506) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 1117012562409111604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 1130512369261789222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 127555698065428) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84023517546408279781031942) (lf 864776895194464284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 1035940071326974010) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401323098192) (lf 1130534363252768862) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260715) (lf 855785094605422618) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8486484170782192386124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 101166478606344) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 7969876242132420296752) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 1105992) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 1026915279751938092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1130514567077117972) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 123154362794070) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 1130534359763107882) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 1044953870738587668) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 8486421093999130017820) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575601) (lf 918839882200711232) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 127552744161288) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7010555471708161441828) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 112163071557696) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 8412724223781565628506) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 107764488110088) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 936856486981271620) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 94567328546860) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1130525562327777302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161204) (lf 7674737324360576057356) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1712273) (lf 10469408796) (lf 1712273) (lf 1712273)) (node (lf 7010591510958326464662) (lf 981884780365398070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 138004682702958) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 6494019608349008805910) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 1116978477548781596) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 8486484164185122619456) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132933) (lf 882787994900283400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162439) (lf 1044957170347261988) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 119860458373196) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 138001460928574) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 972885277557686280) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 127557845844056) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 1044949475913236548) (lf 286739)) (node (lf 127005338427555) (lf 136354475212896) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 138003205521416) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 1008906381149601846) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 112155958018100) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 1130507971080994852) (lf 14497235140) (lf 14497235140)) (node (lf 2056381) (lf 7674593213570546450452) (lf 2056381) (lf 2056381))) (node (node (lf 29139004465171) (lf 1116978477548339228) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 105560230330426) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1130517869235929162) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178789) (lf 7969876227838769135638) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 14630469684) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 1026943867054456904) (lf 15369609413) (lf 15369609413)) (node (lf 128108608643271) (lf 999889283538255880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 7969885246033140170794) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 11543085063) (lf 8781623065464292442182) (lf 1335443)) (node (lf 783720904639398026) (lf 8412535047308448284716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 6051207673089068548108) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 9328836680) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 1117018059967332404) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1130525563401519142) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303889002688) (lf 7674728321559367811092) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 100065692762246) (lf 9150449837458353291292) (lf 100065692762246) (lf 100065692762246)) (node (lf 864796144030826654) (lf 123151745466426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 693631310173929480) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 936849887898239002) (lf 3211569) (lf 3211569))) (node (node (lf 15101075615) (lf 136351656640566) (lf 15101075615) (lf 15101075615)) (node (lf 1035941177349128326) (lf 1008918473831350348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 936842186350477320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 1044943977012838448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 8412634126500250615852) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 1130534358286712852) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 1008926169741606919) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 100061330079798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1130514568956166192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 7010456384819777716246) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1026906483659030556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559225) (lf 1035933474257174592) (lf 12953559225) (lf 12953559225)) (node (lf 15504007363) (lf 855765297221763080) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 891813892295540772) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 125357211287616) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1026940568922259546) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475786) (lf 118759604551688) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408241) (lf 909835988728627270) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 94567328989228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 918834384642424884) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1130496975293464602) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456441) (lf 6272568606372032331796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 10469572636) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1116992771199778870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1130517868430622782) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 7305703369191469744150) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 105564659515436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 112155958018120) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 999881586956746760) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293511) (lf 1044939578295173158) (lf 3293511) (lf 3293511))) (node (node (lf 10773132750418740527108) (lf 13691076684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 138004682154094) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 936857579513495560) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 7969876249829001691198) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 9060401163) (lf 8781623064364780814404) (lf 1106053)) (node (lf 1035923583015338118) (lf 15435907174) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 666609718516678668) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370640) (lf 6272559594774731063308) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 112711552835717) (lf 112159514787898) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1035940071326974004) (lf 4362477613) (lf 4362477613)) (node (lf 14497120404) (lf 1130517866685792292) (lf 14497120404) (lf 14497120404)) (node (lf 140754267504828) (lf 7305703368091958116372) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 123151745351738) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 1130522267685158992) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 7969885235038023893014) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 868404) (lf 1302683) (lf 1302683)) (node (lf 1026932878448541828) (lf 126450951569480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 101166210138120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 936849889374634032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 425995) (lf 1044949476315889738) (lf 1089541)) (node (lf 95668988559498) (lf 918828887084318764) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1130485979774369812) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 7305586270103599759372) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 112159246434380) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 100061329965110) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 138001058709546) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 8191246162823429537812) (lf 3219847) (lf 3219847))) (node (node (lf 5972877333) (lf 1026906483658915868) (lf 5972877333) (lf 5972877333)) (node (lf 175926223028272) (lf 1008926169741606970) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 792710503452475400) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 1044943975536443418) (lf 3473717) (lf 3473717))) (node (node (lf 15101075601) (lf 704570) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 1035940071595622476) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093924) (lf 882802288551657480) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 891817192172601406) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 15033524320) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1008900880974135340) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 1130496975025029142) (lf 5436465225) (lf 5436465225)) (node (lf 7986798679) (lf 891813890684928012) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 100062672257078) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625000986) (lf 1130534360165761072) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 8191048005539336503318) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 8412697168098940895260) (lf 87421711769747) (lf 87421711769747)) (node (lf 17248559289) (lf 8043699256020504772672) (lf 17248559289) (lf 17248559289)) (node (lf 13134604257418382426180) (lf 972858889278226440) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 7674728330355460833316) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 13690830920) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1026943867457142880) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 891817184522125320) (lf 1941613) (lf 1941613)) (node (lf 3539313) (lf 127556637884486) (lf 3539313) (lf 3539313)))) (node (node (node (lf 352267) (lf 4832264203) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1116992771199516724) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 7674521155976508391444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366271999406604316) (lf 138004280098878) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3490073) (lf 855785094336987158) (lf 3490073) (lf 3490073))) (node (node (lf 10537361549) (lf 119858310889516) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 112157300195400) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070777794724) (lf 891797393312530440) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162443) (lf 7969885243834116915238) (lf 3162443) (lf 3162443))) (node (node (lf 94569074278532) (lf 15301640278) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 137999044263944) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960551) (lf 1071965570347876360) (lf 7449960551) (lf 7449960551)) (node (lf 3391869) (lf 7969930293024530235454) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 8191246189211708604484) (lf 155653)) (node (lf 125355869642884) (lf 125358956118106) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 16845832200) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909359) (lf 999913472794427400) (lf 909359) (lf 909359))) (node (node (lf 1663115) (lf 119852807651339) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 918839882200645684) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1130525562596212762) (lf 1728659) (lf 1728659)) (node (lf 1121531562716496056) (lf 1044919785877618708) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1026920777712959542) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087639) (lf 1130525565414785092) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 127555698081814) (lf 3277083) (lf 3277083))) (node (node (lf 12684861589) (lf 136350985551916) (lf 12684861589) (lf 12684861589)) (node (lf 55530236715075) (lf 7114244168) (lf 55530236715075) (lf 55530236715075)) (node (lf 65428391780391) (lf 765702099425329160) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440973) (lf 7010555475006696325162) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1138823) (lf 819740903416971292) (lf 1044946177512521798) (lf 1138823)) (node (lf 58827831877675) (lf 94562832252972) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 1130494775330652172) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 119856096297018) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 1008926169741606964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 138001058676774) (lf 65427317907527) (lf 65427317907527)) (node (lf 210014640652382) (lf 936849887495585812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3691241495) (lf 1026906483658801180) (lf 3691241495) (lf 3691241495)) (node (lf 4228341807) (lf 981896874993221690) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457348696) (lf 1130525566756962392) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 8191291199919214952470) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 112162400469046) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1117004865827684428) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 999890383049900040) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178845) (lf 1044939578966261808) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1409392645) (lf 475147) (lf 1071984268622544976) (lf 1409392645)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 138001058529300) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 1044925282898968588) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 112157300195339) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 100062672142390) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 1130517867088445482) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 8191291198819703324692) (lf 3350935) (lf 3350935))) (node (node (lf 153937533632520) (lf 8043699236229295472668) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953575613) (lf 123152416636986) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 909804095508938760) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7969759141945038684196) (lf 3359035) (lf 3359035))) (node (node (lf 123158188507280) (lf 868410) (lf 123158188507280) (lf 123158188507280)) (node (lf 48933166964745) (lf 119853881704534) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644907236) (lf 999895880608120840) (lf 16644907236) (lf 16644907236)) (node (lf 3457383) (lf 1071961177267748926) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 981879283881033772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 1130514567211335702) (lf 6510223433) (lf 6510223433)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 125351439925259) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8412634131997808754742) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331868874) (lf 138003206307928) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 9150593952646429409308) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 981890277923536960) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 792716001010696200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 7969930278730879074340) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 868424) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 137999716098084) (lf 120410416455883) (lf 120410416455883)) (node (lf 893029) (lf 891820483057057800) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 999913478834339920) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 1044946177378304068) (lf 155659)) (node (lf 10847144907794593103878) (lf 125359358771296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 138002265882632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040902830) (lf 127557845057544) (lf 16040902830) (lf 16040902830))) (node (node (lf 81000833945388945089052676) (lf 100064886734902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 119852807815220) (lf 12819226795) (lf 12819226795)) (node (lf 14564352149) (lf 1130496975964553252) (lf 14564352149) (lf 14564352149)) (node (lf 208914994790492) (lf 7674584206371291693076) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7748434236364146507923) (lf 918820090991247388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 105558888153146) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 1130525565549002822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 8191210135125922136086) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 589876) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1035947767908483144) (lf 13758931139) (lf 13758931139)) (node (lf 13208400242012121219110) (lf 891802890870751240) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 1071957877793341482) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 85771235803164) (lf 8781587036667273412678) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1116987273641361452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 8191020978444014092300) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 253963) (lf 136347495383051) (lf 253963) (lf 253963)) (node (lf 105564995960976) (lf 1026943867054456884) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511405016791359471638) (lf 1130514568285077542) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018081) (lf 7305766418486741418004) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985488019) (lf 864776896133988380) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565935550638) (lf 112157300195386) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025179345) (lf 138004683096174) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 882806692369694746) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 981896876067078220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 882798990016725000) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 7674737344151785357360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 1138760) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1116987273641525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 936830094205911060) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 1044928581433901068) (lf 991351) (lf 991351))) (node (node (lf 1433759) (lf 123151745466379) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 8043645207327418089526) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 138001058758704) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 1044957169273520148) (lf 3547567) (lf 3547567))) (node (node (lf 50029859659795) (lf 918820093004709916) (lf 50029859659795) (lf 50029859659795)) (node (lf 141300197744817) (lf 105558888218688) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 675621309442588680) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 7305703376888051138596) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 12885606464) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 8486511200076538052698) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 108863999754248) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 972885284000301124) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 94567328596012) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1026915280154820652) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 1130534358420930582) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583256) (lf 7969885229540465754124) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027202705) (lf 100066027552796) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 1008906378532274230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1130511271360757822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 7305676347593705472022) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 11543150636) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 981890278997311552) (lf 5570650179) (lf 5570650179)) (node (lf 130307766132901) (lf 891795194289242120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211591) (lf 891813892429758502) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 123158993305676) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300426) (lf 138001997799494) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693613) (lf 999906875724562440) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 1105931) (lf 8781587035567761784900) (lf 548883)) (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 138003608223752) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 1008906381418037302) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 981896874993221684) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 1130511269615927332) (lf 14497235092) (lf 14497235092)) (node (lf 2105581) (lf 6494019607249497178132) (lf 2105581) (lf 2105581))) (node (node (lf 3557007381) (lf 819740898920677404) (lf 3557007381) (lf 3557007381)) (node (lf 12953559197) (lf 1116998268757737530) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373598) (lf 1130525565817438282) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195173) (lf 1044942875756363798) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 15033172020) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 123152416637000) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643239) (lf 127554354970632) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 1044943976610185258) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 11543830572) (lf 1044957172628963398) (lf 1597587)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1130517865075179532) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 6272568601973985820684) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 119852807815179) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 864791188308705334) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 138004279902246) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 100066162565254) (lf 918820090991411228) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015575691422) (lf 125351037157434) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 738667307118723080) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 127555698114586) (lf 3375413) (lf 3375413))) (node (node (lf 12953297041) (lf 12885426234) (lf 12953297041) (lf 12953297041)) (node (lf 126457193447558) (lf 9150593979034708475980) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 972870983906312200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375461) (lf 7969930285327948841008) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1106006) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 8486421102795223040044) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 1044931879968833548) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 1008926169741606923) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 981884780365283382) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1130517867491098672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7305604289999667413014) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 85769021210652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559217) (lf 105560230395968) (lf 12953559217) (lf 12953559217)) (node (lf 15504007331) (lf 882786895388639240) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 936849888569327652) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 126456722931776) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 9150612001129799385178) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535475754) (lf 122058139484168) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441009) (lf 936857586492899398) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 100064886702132) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 100061329932340) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 1130500273828397082) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905775325369) (lf 828744804740546580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1130522266477199422) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 7674638250666331865110) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654468628) (lf 11543314476) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14161584323) (lf 981896874993221704) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040484) (lf 127553415331848) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 136353133035596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 137998104625160) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 972886377069330440) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 7674737351848366751806) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 10469212167) (lf 1044957172494745668) (lf 1138821)) (node (lf 1035927981061849222) (lf 136354877866086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 1130484879725854732) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370608) (lf 6493920523659648335884) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 112711552966797) (lf 5771837447) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477585) (lf 1117004865827602484) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 1130525563267301412) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864223) (lf 7674638249566820237332) (lf 7986864223) (lf 7986864223))) (node (node (lf 85771907383428) (lf 8412535038512355262492) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 125351037042746) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 999913474338046032) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191246163922941165590) (lf 3227943) (lf 3227943))) (node (node (lf 1302679) (lf 16643981364) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 136347495776328) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 882796790993436680) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 972878686393663536) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 1138740) (lf 1044953874362466378) (lf 872488965)) (node (lf 1417261) (lf 1035922479140782124) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130488178797658132) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7674521151578461880332) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 981896874993221639) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 981884780365168694) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1130507971483648042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 1044943975133790228) (lf 3227907) (lf 3227907))) (node (node (lf 5972877321) (lf 1035913683047874588) (lf 5972877321) (lf 5972877321)) (node (lf 21475369022) (lf 1026940568519524410) (lf 21475369022) (lf 21475369022)) (node (lf 17248821465) (lf 101164465094664) (lf 17248821465) (lf 17248821465)) (node (lf 3522869) (lf 1044949473094664218) (lf 3522869) (lf 3522869))) (node (node (lf 105563720745104) (lf 14630469690) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933166964805) (lf 9150621000632472748108) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 891809487940616200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 909831590682116158) (lf 3539301) (lf 3539301)))) (node (node (node (lf 882795696851353733) (lf 15301959780) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103915460010125) (lf 1026915279752052780) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 1130500273559961622) (lf 6510223439) (lf 6510223439)) (node (lf 7986798647) (lf 909828289194442764) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 119853881704459) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1116992771199664182) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955624935450) (lf 138001461477438) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 8486484144393913319452) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248559281) (lf 8412634137495366893632) (lf 17248559281) (lf 17248559281)) (node (lf 13134604257418382426148) (lf 999880487445102600) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 7969876235535350530084) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 704584) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1035951066711900256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893035) (lf 936853181466918920) (lf 893035) (lf 893035)) (node (lf 3359091) (lf 1071965575314260038) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 112159514787892) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 4832313396) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1130512368456482842) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8412724203990356328502) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 891813891356016662) (lf 3522841) (lf 3522841))) (node (node (lf 12684861595) (lf 123156845821996) (lf 12684861595) (lf 12684861595)) (node (lf 15235342531) (lf 1117004865827602504) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 936833390257324040) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 1044943976341749798) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 15435874390) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 137999715434504) (lf 42336231399437) (lf 42336231399437)) (node (lf 909419) (lf 936859778536783880) (lf 909419) (lf 909419)) (node (lf 3416479) (lf 1044957172092092478) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 1044943978355015748) (lf 286725)) (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 138001460477960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960551) (lf 127557308121096) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155085) (lf 119856096297012) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 105558888153140) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 138004279803930) (lf 14698569923) (lf 14698569923)) (node (lf 1153058409375531192) (lf 6272631656766815633428) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161207443) (lf 8043555121041219354652) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1035927976967716918) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 1130534361507938372) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 1071957876451164182) (lf 3293467) (lf 3293467))) (node (node (lf 12684861581) (lf 12214255668) (lf 12684861581) (lf 12684861581)) (node (lf 55530505183301) (lf 136347495612488) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 792723697592205320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7969786166841337839658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 85765799510027) (lf 7969930297422576746566) (lf 1204359)) (node (lf 58827831894059) (lf 918828887084269612) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697804) (lf 1130496974353940492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 126452897726522) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 1026940568519524404) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 972878684514615316) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5838725143) (lf 85769020981276) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 1008918473160097850) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348688) (lf 1130534362850115672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 1044949472826228758) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 12214517814) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 8265123241897275113548) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 127554489204744) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1138746) (lf 1044957173836922968) (lf 2483134469)) (node (lf 59926403964965) (lf 94563771940908) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 1130507970007253012) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 828755799320117260) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 119855827861590) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 1116992771199549494) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16644833497) (lf 1130525563669954602) (lf 16644833497) (lf 16644833497)) (node (lf 3449251) (lf 1044949472692011028) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 8265060165114212745244) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 126450951569466) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 936825693675814920) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 1044928583044513828) (lf 3391803) (lf 3391803))) (node (node (lf 123158188490896) (lf 16643981370) (lf 123158188490896) (lf 123158188490896)) (node (lf 48933703852101) (lf 123152416637014) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 127555160375304) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 9150566939844758159404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 1130517865746268182) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 7674728317161321299980) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 136347495776267) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 918834386655871030) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 138003608961118) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 1026906484061798428) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1035933474257289280) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 101165136265224) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 1044949473765752868) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 16643981384) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 137999850315814) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 909834881834975240) (lf 893005) (lf 893005)) (node (lf 3375481) (lf 127557308973136) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 3473791) (lf 7969930296323065118788) (lf 286731)) (node (lf 10847144912193109417990) (lf 126458870415456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 138002668584968) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 127558247759880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 100064618528822) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 125351037042740) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 1130500274499485732) (lf 14161584277) (lf 14161584277)) (node (lf 2105595) (lf 7969732111551181389844) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 981870486713958428) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 981890277923356730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 138004280164422) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 13690830900) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 119853881704520) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012120989734) (lf 936838887815544840) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359063) (lf 7305793452179133595690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 981870486713761803) (lf 8191327255104513048646) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 7527091331768779194412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1130511268005314572) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 1044916486805815308) (lf 2056439) (lf 2056439))) (node (node (lf 253959) (lf 105562176667712) (lf 253959) (lf 253959)) (node (lf 105564995944592) (lf 1117015860944044084) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 1130517866820010022) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 7969849205141493235732) (lf 17249018049) (lf 17249018049))) (node (node (lf 819742003734659206) (lf 8412580074508629049372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 1117004865827602490) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490649) (lf 666609712007053320) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 891813891624452122) (lf 3522861) (lf 3522861))) (node (node (lf 12953313437) (lf 126456051843126) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 9150566957436944203852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 891806189405683720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 7969885249331675054128) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 13690830855) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 918828887755554860) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130517865612050452) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 126450683002891) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 1130507971886301232) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 1071984264596013076) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 9150503880653881835548) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559295) (lf 981890277923422272) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 747678904554258440) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1008926170412744794) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076604459) (lf 111063023042568) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 999906881764573252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899020805) (lf 864785695783780396) (lf 4899020805) (lf 4899020805)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1130493676758532122) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307144792) (lf 7969930265536739541004) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1204243) (lf 10469457948) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1026920777310191670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1130512370872401982) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 7969759134248457289750) (lf 3227927) (lf 3227927))) (node (node (lf 51129237069845) (lf 100067101294636) (lf 51129237069845) (lf 51129237069845)) (node (lf 6644392003) (lf 1026926275271098432) (lf 6644392003) (lf 6644392003)) (node (lf 128108474179749) (lf 936831191234035720) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 936849888703545382) (lf 3227975) (lf 3227975))) (node (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 138002668888144) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 127556502716424) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 127558248497246) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 94567060045835) (lf 8191327254005001420868) (lf 548899)) (node (lf 127005875364007) (lf 15301689444) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 16846225416) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 6051198665889813790732) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 4832313355) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 1130512369127571492) (lf 118761350267028) (lf 118761350267028)) (node (lf 2105533) (lf 7969759133148945661972) (lf 2105533) (lf 2105533))) (node (node (lf 3556941829) (lf 7527091322972686172188) (lf 3556941829) (lf 3556941829)) (node (lf 12684992669) (lf 112155286896698) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 138004280197194) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 7453376400973216923670) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 15301640244) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1117015860944044104) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 765703198936973320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539287) (lf 855785096081817648) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1071984267951456326) (lf 1597603)) (node (lf 95669055742090) (lf 9150404810258172526636) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 6493929530858903093260) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 123154362794056) (lf 1187979) (lf 1187979)) (node (lf 3557187603) (lf 100060390441014) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 85767678918684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 7114244154) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 747674506507681800) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 8191210137324945391642) (lf 3391797) (lf 3391797))) (node (node (lf 15100780689) (lf 589882) (lf 15100780689) (lf 15100780689)) (node (lf 126457663250566) (lf 1026932872340865100) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870067985174806694) (lf 127554757672968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 8191327243009885143088) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 918828889097732140) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 1130493676490096662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974935) (lf 855785093665898508) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1008906378532159542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1116978477548617756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526449) (lf 1116998268757803072) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 891794094777597960) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 999900283352629284) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 12885770304) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1035947768177016922) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535279146) (lf 15570763784) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457393) (lf 972886383511928902) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 9328607284) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 981884780365135924) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751184) (lf 138001058578458) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303956185305) (lf 7010438369321756573716) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422773267) (lf 10469687324) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 8412697182392592056374) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 999903578733396030) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 7969786155846221561878) (lf 3375385) (lf 3375385))) (node (node (lf 1279072873654419468) (lf 112161729380396) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15235326147) (lf 1026932871938015304) (lf 15235326147) (lf 15235326147)) (node (lf 1044961022799544484) (lf 101165404733448) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457353) (lf 7674728331454972461094) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565667) (lf 14630469718) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140427) (lf 137998641561608) (lf 51132727140427) (lf 51132727140427)) (node (lf 130307430383788) (lf 999907975236206600) (lf 130307430383788) (lf 130307430383788)) (node (lf 3219847) (lf 7969885257028256448574) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 7674755370644922777670) (lf 1204357)) (node (lf 1035927981531652230) (lf 16643981418) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 1130485979237498892) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522141232) (lf 828743704692031500) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 6346382602072256233604) (lf 5771837451) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 119852807929908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 1130534359360454692) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864191) (lf 7969786154746709934100) (lf 7986864191) (lf 7986864191))) (node (node (lf 1237015) (lf 85766739279900) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 126450682888250) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 1130525566220091472) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260711) (lf 1044943975268007958) (lf 3260711) (lf 3260711))) (node (node (lf 1564831) (lf 12214288438) (lf 1564831) (lf 1564831)) (node (lf 47833655337027) (lf 981896874993303628) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 891803990382395400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 127555698294832) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 12214919222) (lf 8191327260602071187536) (lf 1409359877)) (node (lf 26941055131685) (lf 94565114003500) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130494775867523092) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7969669056758351577100) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 981896874993221643) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 1008906378532044854) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 1130511270018580522) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 5972860937) (lf 85769021095964) (lf 5972860937) (lf 5972860937)) (node (lf 175926223028272) (lf 1035947767908483130) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 855760899175186440) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 1044953871141240858) (lf 3359031) (lf 3359031))) (node (node (lf 123155906789520) (lf 15033172026) (lf 123155906789520) (lf 123155906789520)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249700) (lf 909823886718533640) (lf 15638249700) (lf 15638249700)) (node (lf 3359079) (lf 936853188446388286) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 94565114232876) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 138001058545686) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 936849886958714892) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 119856096428122) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 918834385313693750) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 138001998348358) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 981870487788011548) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 8486421113790339317824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604253569890156580) (lf 127553281097736) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 7674737337554715590692) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 14630469704) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1117018059967381604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 972881979022753800) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 936859785516154954) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 9060401204) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 119852807700532) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 1130514567479771162) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410315186392) (lf 1044917586854330388) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 8486511180285328752694) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 1130512371275055172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 936849887629803542) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 125355869110316) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 119852807929928) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 972862187813158920) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 7969930279830390702118) (lf 3244363) (lf 3244363))) (node (node (lf 1026915284114751620) (lf 868438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 137999849668616) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960527) (lf 972888576092618760) (lf 7449960527) (lf 7449960527)) (node (lf 3441021) (lf 1071984267414585406) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8781541999571487998020) (lf 548869)) (node (lf 56628540137507) (lf 14630600794) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114947084) (lf 138001863180296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 1071971067906097160) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 136347495333899) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 981890277923356724) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130534358689366042) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 6493992585651732906004) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 774704904928591900) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 105557948629050) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087583) (lf 1130514570432561222) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 7305766419586253045782) (lf 3326235) (lf 3326235))) (node (node (lf 103914386137229) (lf 475188) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953832472922519257092) (lf 1008926169741606984) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65427854647335) (lf 101166075904008) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 1044931881982099498) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 85771235573788) (lf 8191291226307494019142) (lf 1335431)) (node (lf 58827831861283) (lf 94563771777068) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062962225558880396) (lf 1130500272888872972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 7114014731) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 1035947767908483124) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 999900282278887444) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5838921751) (lf 1116978477548388380) (lf 5838921751) (lf 5838921751)) (node (lf 96111964126363120197550110) (lf 1026932871938015290) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 1071978764957499486) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 1044953870872805398) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 8412697194487219961932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 792726996127137800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 7674728336952530599984) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 12885426187) (lf 1071984269159415896) (lf 4630618117)) (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1130512368053829652) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 7010528436916257636364) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 119856096297046) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 864791188845625398) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 138004279935018) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 8191327227616722354196) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 8412634117704157593628) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575609) (lf 136347495776314) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 972854491231649800) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 828759099465662500) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 12885491776) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1117015860944044118) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 104465953177608) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 909834889216999492) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 16644137080) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 1130522263792844822) (lf 5436416017) (lf 5436416017)) (node (lf 1693419988264583256) (lf 7969876222341210996748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1450129) (lf 94568469331996) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 16846225592) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 7674593214670058078230) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1035913683316555804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570617411) (lf 8412697187890150195264) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 855766396733407240) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 1044953871812329508) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 13690912844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 138000118751274) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 936856480001851400) (lf 892973) (lf 892973)) (node (lf 3408249) (lf 999917876880851032) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 3506559) (lf 8191291225207982391364) (lf 548875)) (node (lf 88859811120685952352403462) (lf 15033253984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 118755108257800) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 130857453862920) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017453136398098442) (lf 981884783653765174) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 136347495497780) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 138001058660388) (lf 14564237461) (lf 14564237461)) (node (lf 2056429) (lf 7305658332095684329492) (lf 2056429) (lf 2056429))) (node (node (lf 3556941843) (lf 1026906483658752028) (lf 3556941843) (lf 3556941843)) (node (lf 1414162721943142426) (lf 1035933474257109050) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373646) (lf 1130534361642156102) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 704564) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 1117012562409111624) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777123) (lf 972867685371379720) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 7674737340853250474026) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 1044953874094030918) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130512367516958732) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 9060401224) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 125351439925300) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130522264866586662) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 7305793440084505690132) (lf 17248821441) (lf 17248821441))) (node (node (lf 86871553228934) (lf 8486367050803601473564) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565935485086) (lf 119852807929914) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321433) (lf 675616911396012040) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801))) (node (node (lf 15100797085) (lf 12214681654) (lf 15100797085) (lf 15100797085)) (node (lf 113263053914246) (lf 8412724216084984234060) (lf 113263053914246) (lf 113263053914246)) (node (lf 8781695141208057757862) (lf 909820588183601160) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 8191246178216592326704) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1130525562193559572) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 918834384642572342) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1130512369932877872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 981870486714236956) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 1026926274868215872) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 101165002031112) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 1044931881579446308) (lf 3162431) (lf 3162431))) (node (node (lf 6644097059) (lf 123158187999296) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039078920) (lf 9150593986731289870426) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 58830516477995) (lf 114361557975048) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375473) (lf 127556503666756) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899086345) (lf 94567060389932) (lf 4899086345) (lf 4899086345)) (node (lf 3288719399) (lf 100060390408244) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751244) (lf 1130494776270176282) (lf 123159329751244) (lf 123159329751244)) (node (lf 136905775456473) (lf 5682272796012252938260) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 100062672371766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 1130514569895690302) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069837) (lf 11543199788) (lf 51129237069837) (lf 51129237069837)) (node (lf 13356277955) (lf 1035933474525855808) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 972859988789870600) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 127555698212902) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275589) (lf 126457528238156) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982089117834) (lf 138003608412254) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 909835981346619400) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 130857454469230) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352395) (lf 1044953873959813188) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 136354743648356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 138004682096648) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449747505) (lf 6124985642184786214924) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479093893) (lf 9328721978) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 1026932871938015284) (lf 4362477615) (lf 4362477615)) (node (lf 14094467220) (lf 1130514568150859812) (lf 14094467220) (lf 14094467220)) (node (lf 1941693) (lf 828759098391920660) (lf 1941693) (lf 1941693))) (node (node (lf 10537312403) (lf 8043600157037493141532) (lf 10537312403) (lf 10537312403)) (node (lf 105565801250972) (lf 119852807815226) (lf 105565801250972) (lf 105565801250972)) (node (lf 123160269275294) (lf 1130534361910591562) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 7674737329858134196246) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 15435874356) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 1117018059967332424) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777095) (lf 792724797103849480) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 891813893100847152) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 8191291228506517274698) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 94562832302124) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 828744804203675660) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 7114129419) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 918834384642457654) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 1130500274902138922) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 7969885233938512265236) (lf 3195139) (lf 3195139))) (node (node (lf 1543675913) (lf 981870486714122268) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028272) (lf 136347495612474) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 765688905285599240) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 1044942876024799258) (lf 3424565) (lf 3424565))) (node (node (lf 15101075613) (lf 13690830906) (lf 15101075613) (lf 15101075613)) (node (lf 1035941177349128326) (lf 9150611993433217990732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 101166881308680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 882809992917844030) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1130494776001740822) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 882806691430170636) (lf 974903) (lf 974903))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 1026920777310076982) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625001034) (lf 138004279984176) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 7969687076654419230742) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 8265123215508996046876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 918839882871832640) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 936830091722391560) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1117012562409242714) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355929156955920744490) (lf 130854232637448) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3482023) (lf 999907981276201030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 105562444922932) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1008906378532012084) (lf 4228243499) (lf 4228243499)) (node (lf 123159329734800) (lf 1130507970409906202) (lf 123159329734800) (lf 123159329734800)) (node (lf 141303956185273) (lf 7305586274501646270484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 8486484158687564480566) (lf 12886417590) (lf 12886417590)) (node (lf 6241755165) (lf 1130525565012131902) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 8191147084731138834454) (lf 3408153) (lf 3408153))) (node (node (lf 10537361557) (lf 11543429164) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 1035940071326974024) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 882790193923571720) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490121) (lf 7674737338654227218470) (lf 3490121) (lf 3490121))) (node (node (lf 125905692565637) (lf 15033172054) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162635) (lf 137998775795720) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 127556636950536) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 1044943977952362558) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 7969903275824812474438) (lf 1335429)) (node (lf 8486322024707295297670) (lf 819749693805723692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 1130488178260787212) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317387923504) (lf 7010429357724455305228) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 7526974222789667537028) (lf 119855827861562) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 123151745466420) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1130496976098770982) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 1044931880505704468) (lf 7986733119) (lf 7986733119))) (node (node (lf 3691175955) (lf 918820090991296540) (lf 3691175955) (lf 3691175955)) (node (lf 4362592311) (lf 7114129466) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 138004280246352) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7969903249436533407766) (lf 3309863) (lf 3309863))) (node (node (lf 1826975) (lf 105565330604086) (lf 1826975) (lf 1826975)) (node (lf 56629748359235) (lf 1035940071327055948) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 936839987327189000) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 1071957878195994672) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 12214255627) (lf 1044953874765119568) (lf 2483101701)) (node (lf 26941055131661) (lf 1116987273641410604) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130496974890811412) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 981896878281670732) (lf 1302667) (lf 1302667)) (node (lf 29140480991253) (lf 1026920777309962294) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 1130512369530224682) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 1044946174157078548) (lf 3293443) (lf 3293443))) (node (node (lf 153937533648916) (lf 1116978477548503068) (lf 153937533648916) (lf 153937533648916)) (node (lf 21475369008) (lf 119853881704506) (lf 21475369008) (lf 21475369008)) (node (lf 1153045214564909264) (lf 882782497342062600) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424567) (lf 828755800930730020) (lf 3424567) (lf 3424567))) (node (node (lf 123158188507292) (lf 15301640250) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933703852103) (lf 1026940568519524438) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093924) (lf 936845484885409800) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408231) (lf 972881985465417790) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 15436177510) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 1116987273641639980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 1130507970141470742) (lf 5436448841) (lf 5436448841)) (node (lf 16712130791) (lf 127555697999884) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 8043699250522946633782) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 138002266783818) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 7305649325995941199894) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 9150566931048665137180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 918839884214009920) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 738672804676943880) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 7969885242734605287460) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 15033172040) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1117019159479009382) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 999903577189629960) (lf 7315742797) (lf 7315742797)) (node (lf 3473779) (lf 127556906319946) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 5771788299) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 136347495383092) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1130517866014703642) (lf 1794259) (lf 1794259)) (node (lf 1153058410315186360) (lf 6125012668180596998164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1008906379203444790) (lf 16644571321) (lf 16644571321)) (node (lf 6510338139) (lf 1130517868833275972) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 972878684648833046) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 126455380754476) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 123151745466440) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 999883785980035080) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293515) (lf 1044949473899970598) (lf 3293515) (lf 3293515))) (node (node (lf 125355399856260) (lf 16643981398) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 138000118136840) (lf 59928820162629) (lf 59928820162629)) (node (lf 909415) (lf 127556905418760) (lf 909415) (lf 909415)) (node (lf 3473789) (lf 7674737355146901635140) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p38847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c606516d98ba063463a516b8c2e31fa8b4d167190606546295167831a06446345165800e0ea2004c2730d0e0a7488a872f0012018403286b518b2318439190bb04561734631516380ee01e4638516181be036c606515d851e01f48a88069015606741978333066a0b6c17380e101a2452c8ae8cb918ba332c63a8279031a01dc2158061222a036c601515d99964574647515f80fa0604888515d847a32e28adc5cd09a6281a8acc4a50251455e16d8216a2ab1f343814c9399262fec1de8c94a2a7088c30289c0a2a3077411c514f8af60eb28a6c34522830b6c195512785920cd485a511384de018c05991150dc60cd435e832b0e3633a61648208815706740554a6da24e1c5a3eac68722264454690910f040502ae53680ab182e45043ea81bb03023144674813705ba31aa8a5c179225d42d614e90b5041145263f98716815702ac8a3d131228545163fa86fea2871a44347826504d20204145913ea28302ac348868f016a02e405d832f054203841328269227f075c11c513d87e21a1c85d84150822343c6828d2106c20ee489b8d292277112c28c51398fe61da289bc42f00ca064405986df0dc61ad435e87890eda11a427e83a6a26b1bfc899c7f50dc144c60ce828506920cba055c0ab19d144be343912d80fe058a885c6390c5a019c03482ef221502ae055912b833a0d1c1975129834643da055c6b90176030484f8cc901560a1466c823d193a08fc61b8051013a0b74635818122511bbe37787cd0e3944a66288137182d449e3f986cea24b0b6c199511d87e20f6a884c8070fb5427e040911c8d5310441f5432d8106427a113c6c10e3d02ae3438979015606ac8848d28815726044b78837223a33241128227065a25f42ee8545106220d4343897901560c643ea832b065e0b241478285196a3364104871b0d7a1b8c35480b301b6305a354d10f07ae1aa42e89123901244863fd87c6a23f1c7c05986c10dcd445e3439116a23b0a2c11a4203a10634a2055c0ab190e0634635911919d107ee0fd801f0405446616e86b9868e0caa055c18b0156029c343807f02c605dc0b4817918a230dc02180890daa1ae4398818b015e029c88c832f066a0d2414e8cd8815b02bc056911b839a082288cc18b0d0e030406791190a3234a288cc687032a06446358c87222f04040b35115853a02cc39787f30dbd444e34380df053a1cbc35a86df016610b4217910ca223013c04e510f8d0e10ec21b910d9a1e42ec68b510b818a031c19951098a0625da883c0b901760cca882c069051e417e0ea821694db0cac3eac34719d10cb66958a6d065a19ec67446c78d8e1f52536c983065a12b418c8a4b8c961a94366d05f0ccd0cb6695832d14961b345364a4b8b6e292c4b95103850a424a525cd25149634841df83c51a1e3414880c06b06de0eca525cd250d1e18d45258d0f00d642141d9857721ff008401a81f894970f0c60b46cd8d0e0cb453283190bb6292c30c87cf0d9a201435490fd8a06297a525ca4b1a4a0f2c60b50fb8d4a43e640286cd0fef1fdc34550f78d0e43d603f8166865b0c6419650f3889e1462830c64b20c143c61b7868d210a0ec4227853e865b192c878432b865a032c19550f18d4a201436687e517e219a2877c0cd065d1d0625d8463217d1b2e3658740a1a30c2c3a186cd0fca19a20f0d0d10e85077e0ef81e10c8143b627a8522a1d7193433350e9829205ca873c64b0d4d433e8678742a1cb1f9c871c7fb0e691b163f486c50eba0ce2870c6590746129a86fc47f092543560d590d7065d1496345852521aa1fe286ec6610d5a0bd434050db8d9a1d6286cc6570d4d1cf6403873ca1af033c28b50d58ff61eaa869c80521a3201c39947378586076e34581db0e6d1be609382d28d931b2437c4797900e1e5a867c8070fc91cfe362873f05a51e36403878c8e171c2c866c7eb0e6d432e32e84b32193049c2544231851608c2863c289046543162f783910841430e26186ab0cf943063518619100a201c3e750bf8cce1eb629084778fd21fac3d6446f88de02f423b50bd81fa046a85dc08308920ddc1f750b98d561a1285bc11b006207fa85ac7170fe61cba3a7c7f30e9d42ce1888698a16302f406681bca15f0efc6fb50ad80d60eba3b7c76f0f9a1bba855c06b089242a61d885918b22166c32050a78186032401b50a58d161edc0edc7eb0ff907660ec81db0c81428e0358449075d42860418c13213f112c1f7509d88a6034284dc19f0a21426632f8682838b131c8419088837f071405c81bea12f14cc84ac44508e9424e073909186aa0aaa847c2870c21423629e8698a11714c434c50899816134c60950878d5e1a6283fc08306e241fa842c4430a2701ac1b783b08a1f144c066850ea107067c840c533088a145283fc40d08820f9a83ec443075d41ee2f9863720f30c5434c50778c6e41d61898698a0e713bc1ea85df20e3135c345879720df201c3fb506d851a08d2835c6430cd2156c834c7e70f6b1fec3da50678c6e41962f98698a0c713b426c50618cd21a9482fc7e520bb201c402505b8212058282cc63b0c6216c42d58291042d415e32186510cd541562408483006d414e2f382990c3d41460ee8289043d413e27684fd08f6135a826d04d15a212ec575504d896212d456a46678c86199a825c45f08c62eca824c3a30799) (ReplayFast.packedGroup 6 0x43f63078c6aa0bf0a0c82f47998c9619a23a1c19d226244a48a58031003a450c0fc407380e6328239ac8090cd71fec3cc44778b6e15ca0b1c9c302c6275418e833b21fa1d6a0b1c47702c631dc1a38c7482c711dc3a18687140e21840cc816702c603ec0db8a0f09fe13b43358523027604e45fa466b89fe1eac3d787fb0f621e6440790630c461a9a23bc743023a270c3438a0710c218e43168319064226bc17682f506aa28744cc86430c961cd40cc8163036e283c27f84ed097e148c23b866a8fd31fac3f4473593860acc32586430d221a3c639921b0cd61f9c3fd87350e8a0b0418781e9047a08841308980a3db1b9c05947438e86266288ccc77222e317a3a1c9c30d0e281c32382b30e8648641619215222e446463b8113063a23fc4ea81b723da283a90ac9c30566191c3a192190586043416081e90d221a3c31b8c530332452c60e8493242a0d5462d8269048e260290ac4ad13861a1c50389d5063a48544fe47438e8648628f6c50f23d91d0e4e182b30e66201c3a1830b063a27548df89af0e761d943f8864705ea2874325866b243713044f1521998ba485e88b8c74a42b195423d850309521a9c909c7930f62203a87ec7fb0e8a43f2908c64705660b0a87ed0fd1385483e11c8cbaa41b0d1463a50dba1b61d0a905c22f0e4e1f8c38d9209a30e481e2bd8608a40b195428086a6a4070acc160520199de10e467d51fd80fe47f28ffc1a3066547f611b82350062032c87b51ed89fe320a88bc1a1222d46fe15b83210615457e070915ea1fb0c2c1598998a1a30a4c844c4470c1d2016403880521cd20c641891be9a1b190c15990d094cb31c42e68c7c94b342245fc4831a13e0674316863905260ccc8f68a5905de445c8b19159065e0cd4343896f12f220c4307842b089a111c2298507222a037c68e8d1109a631fa283c14d0a0e320a52cc293033a0ccc8f6831905ce182c2d3859918ba47f4672862d0d1a19fc2fb86870c1e111c52c90fd14c92966672868d1a1a347c52584a5095a147c29f8a58a3fb114c30751fb888e03428acc26d04de327a665c061198a32fc665819522b147e61b28016a3ef0a4c8f78332a3eb069c16e8332a3e70a4c30751f181f644a2888c0b9017e44428e9c64723a547be066860ea3db46fc149912aa3a70acc8e951bf930217ec05547238fe61c8a645cc8b237e30928f5c687198242ec65f46bd80c609cc05986e30d7a1c6c8f54a198bf62862889c081051608d411c823b038e444a8f5c5ff230d47a62e68a06a3cf07342c2820ea3cb018c88d820d0b0a32fa8f1c0b323c3339c88d51df8fc61c6a8eecc59187e04dc5ff51d981b6035c5f94c8b848e08fc64546d18fc61b428e4c067026545fe3438c0b21763022039d119038a01cc8ec80ab0d0e315c8e481951962420c8ee407380e601dc03c8c6f193e068c8bf51d981b62ff28e4c1c518ae472405591d904e61a1c0ce912b068e02ec067832b0592454428c81c319621274657853923bb185c65651db8b9a32aa8ecc687087210f48ebccab217632a28a8c0610166454409451c981da03cc8e451d581be02ca8e9c2c103c20c2a8e8c8070e85473e07491cd8a72070a8e5c0db01ae45843548bf2a39344a463751c7819a0cca8e2c687010642ec1f58c2f082234228e1c6470582439433451c1893a2f0a8dfc23d184146f631c862d033a44ac1778332a37732ac2c28d06a3731fd436a51b78592446a8dac68718de31f42c290bb18f541be315868b20de1f6a87cd0f90d4d46ce82e87b2a36334248d28d1ca21318ac88487b2a35f03948d6c051013946ae03c8063039a461c115871923531fd43924ce799ce1c6a8d3c063230d46962279180a34702cc04591a18dbe1fcc369519f8bf62d1235ac03b0d8201c410586cf002a1ad43b483a88d5311043545165887210f468346c38ee602cc36186e88d831c5c38f86b50d821b3c3b89164a33b1af48cdc6e30165466605986df0dc61ad435e86cf0eda45968b28070a32f02cc1d486e3232b1f8c3b65193849e08d28c8c71f0f4a1dc28c7c06300ca32a28c6c2730c2e1a1c6568d09230e10f438f86c10ee20ea41b2913b1a21462e0e38238a31344646725187839a082a354c07d0d0e1aa28c2c1810375460e1b284a5075946063438518a2ff43dc145917d806208e28bdc0630412446c0e38cb722f30a2c11c517799a242ec66751578b9a0d9426983e0a22f01fc88b400980f208fc06b8008985342ec68541c5838a450c84f9157185232e2665c0ed01e644a46384c8f98f642ec63e4c29999602ac0e2915722860a3c0ce832f06660b241738c2918ba08fc13c807900d2323c0c680f300c2035c11f827900f245dc8bc80d1085602cc37186bd0dda04a430b8ce1088a110c67284a519b945e6074861719c145de04188710b9a337a647c33518ea43dc897801d006205a40fc8c8f01ae01148bac089053a1b548b9c7f50e61332e8ab8ccaa2e3020c8aec44101a1455e147912a838b0a3c034915d03aa455c0ce81c4a2db1f8c37651518dda339e3f186e2838b0a3c070915d03aa01f48a8806901560ccc06882c905ce452c8b1821922da31d46658ce704e610ac2cf8c5d00c203cc0e280db0166337437186bd0dda04a430b84a519c2111467241c58d0e30245ff916f088211140e28c0b182617342528bc2a2df)) (q (ReplayFast.packedGroup 6 0x9060049259038a4a540cc91630316033405f805f0d0e090421f8c8724da066c0cf8c6b1a5203cc88780b30dc21b8c3fa87e30dfe1db40ab84d31a2e42ec1f78d0f06be0dc425283a7077a341221fc05f033200240e29259252a09048b1818b256a4ae42e6843f01661b8c3f1876d087e1a84302819f21fb033405f805f0d0e344c85d83ef1a160d7c1b890fc887f1a1c21f92b2a56b058c95a92b9833e4ade3508cc4a56b0c144e152b3887a067c614514fa176344a120d25922c6062c0cf8c7717d233ec65d8cf70336483c62f80b301e61b843fa86ff0e4a1dec8a785cd09a60f841b5815307be00540ab836d09ee1a6c1158307048241ba8a7c18b241e02cc37187e30eda1a1c677914f21760b2467692b1894a45428b2d1651a1e10d468b52af99ee06a462f52ad8dbe02ca952c6a919dd4a5694b827119754a368b18c712513073419b4c8f8d0e10dc21d8c8ea41f1a1c21b843b19de46b685d8ceca23f447c13e827f1949447e65a827b19f530a66148d12a1fb4a246814ab98d4232ea559c58525111f562e68b3e8013066c0044337a23e082a004c009019a032c87e8009033e31a406586a1237a317a004c6390c5a0474946833700120c6417991ad0faa067c1668ab301e60b3413d80cd019602fc02f8ab9060a483c10682090af6071c309823924f9483e0c586870e3e1e9437881290a02140c56581b115e52ace6728cd506aa2b2c9568ab28fab4a3419b8009059a047431c862d06320bcc8d6805f01b64a7c3ea819f1a5201dc13d920f198a0c144ce520f8316033406580bf0d0e08e411a803504760fbc88a84391a251f5602f827b059a036c94f91ad00ee06640c580cb017e2ae435087d524da08ec11a51ad8332033406592a50d42183c6434ab98d0e2ae455d400983324acc63b928d023a18e431682f30196067c9588337256a336c00491ad253e33ea8d6c19918ee01dc907811d0316032c02f868704fa10fc8d69273252a082c38f87a50dce1dc405992b701aa33bc61584d324c62dac94ec5cd19754a56343858519da42ec67784d3139946b613e805f01b602cc37187e30e3617fc1054009833231dc03b818b0172032c05f805f035a0d5493980db04de4a7c67d843f222a08ec11a8cbb001208f461591ad19210cde08e819901964abc0cf8337237a31da19bc0cb023a4abc958928d019a18e431692b305e64a5490780f300ee062c06680cb018a017c343833719e2037421880b30dc21b8c3fa87e30d6e1bfc3bd871b041615ec3098cfb0b0a33b485d8cef09a6054c0b4929d06be0ec294ec0b9017e017c00b83db007200ec1f8809f18550cde95a82cf0596483c079805f253a082c38f87a50ee24adc677843709a60cda95bc0cd017e1a1c85d83ef19da0d7c252843b07594a7606680cb018a15ec3098cfb0b0a0ed467647058cf60bea19bcbe900ee062c02f86e70d7e1c14059815301b605a494e8337002e1d6c1b5836d0fbb1fec3ee862aa56b483c07980770316017c34392b504121c7c3d286e70de204a409d84a519e633b485d8cef086e134c05980dd0a0233c429c8af2a56b0334065929584fa4a52959c11d019646f2958d1bd19ed4abe946811d0c7218b418c82cd05e64aaa956c07704f6032c05f805f060a05246628239046a498c0e3823b186a082406a803b011248ce919871ea5570c744ce52a9839a0c14953c23b04514a960cf8c82a54714e423a4ab98a062ae293fc31f24fd4a3606580cd25464a32565c68715960c8458652a3833e32c4065811d237a1a8465252a180aa046a94fc0cd0196183a94ec0b9017e00e401d804118564a74675520f819602fc0e381cd241d4a7620d809ea53715ec30952999992495464e529784ee09b466652958c1e33ea949c0cd019610d421c8d0b1a524a462d38612a51f1734689528d8c1e32d2945c27f1991324e06680bf00be1a1c64b90bb07de32541af8371094a324c1d3514f819a032c06280bf0d0e33bc85d83ef19da00d41af84a5229e087a944c3bd07514a1e2bd8218a50b0cd41555283819a032c2cc8612a50310fc8874ce799ce083293fc687063a2aea93ec6a1199149ee3e68752a4f3032c1555277866a49d611d82a2a4e733341668c5aa3ff0a148ff5133802e02cc89986b6a27f1e943954c8d991a32dc040913ea4db49b4643525583ae4952938c2810c1d04c60338130a4df019c0d4812ea4db0c14664526780ce03e493347678fc61d9a935c1d704c949a60339267833604ba932c7570ee5498e03e824d04694986143860ea4bf4684059525d8dc202ca89ac305016644d40a8525b996e0c146665259810248a292bd22b067d4956040824b046d310e09b8c42a4a713b423d84fd09b14936073924ca4a3068c927c285065d493688b86390c5a44c491882f2a497032c91f524980f208a23ccc6430f31491e1aa9230a48b0c7419c5243850208e23a2c7fb0e8949063e68728a47f02e4155523d86aa0bb291dc35505d548e607382aa8dbb1d5c36e523780d6110c91ac36f075d48ce3d286da84af038c12b82a2a4630a0c155522f80fa038c12b91aca45b44c4639522b8fd21d728e9c31d23a548a60ee82890471489e28d850ea44b1cac00b87a50d7d488e63486a118d548861418216a43f19a490ec68b0fce1fec3fc521b872215da90ac06701f204c2894c2872111) (q (ReplayFast.packedGroup 6 0x32c06680090c1e067c0ce92592571348e08e80d501ba033412091c5033e067406591110c1e4a4c957819f023a035406e819b244a134c96b813b1a454b5e08e80dd033e3474960c0cd257f02e49514241833e06740cd811d01ba035400492590d0e4a7c12092b925820c1459f8b2f25aa173495f8256a5ab34a42528c6aa5831a1c67b8c5f19f633c461584a50d5234645e14241a53e067c0ce811d01ba035406d92a5257e095c269824119a94afe95986a1256b30d43548d1ca56730dc3548d2084af4abc68b42418012496408e80d501ba067c8ab819d254a0c140cd922501e64a7c054819922c6032c1b284d31a5230d42e68241193648bc0d68256a54b33dc6788c2b09a64a92912d2a7183a1aa46325157998a309466184d30d523302120c05f007e072c912822e823b00240cc80cd01961a1c08e824118f642ec94892c8848304740cc800924b2458c0c580cd0196017c95a819b033a067c911915701661b843fa86ff0e4a1dec96a92912566054c9608240a5671a1c96a90bb25724b3495f80f302ae0c141838be919ee33bc2e692c307be00541b5836d09ee1a6c959822aa59b31ac9668cfaa5ab318465f8ced259b03cc1828156a583054c0aa80f3060a317a95fcc5f18c60f6496152bda29a32e2947c6a1251d4ae69708cba8dd31ba405952b5823a0664004925922c6062c06680cb00be1a1c0cd819d033e444491190fd22ae0c1405986e10fea1bfc392877b253e4a1485d9293254e4ad40798150a56b2fbc957c6a11a252fbe27883050b9a134c26a83d9045a08bc1ee8bef0d3a4ad2953cc6909a6318a949cd2909a64432942cd0f0d42342a911d22304ee09e4676929119f5488e92c8cbb197e4a4494543af86be0eba8ccc7e30d75417e945905ea2af033406586870c1e4a046859293229d4436343910ca2231a1c6768cf72176134c67750fda3d6134c662411d8332002492c91630316017c94f92bf023a321c63892dd04f202ca68cc5cd19dd09060798c58823b0474120929f00124964343819d233232ec67d8d1918be129467785cd09a62f0a82fccbb04f233ea08ec241257e4a7c0cc800924b2458c0c5805f023a069c9578cbb19f609e405986e10fea1dec68c915719dd34660cc800924b2458c95f818b00be090494f8cfb197609e405980cd0196031405f8687185b0fbc960837119d5090695f929f04820664004925922c6062c06580c500be0c6494580b30dc21fd437f872525ba066c0cf8c93185a34640a892e1002203c40798229187208ec82f915f18aa090c60e4d19801249640cc926d060a4ae2649d1631926055c0799222992749b418292b6985b05a40cc800924b2458c95f818b00be4a7c94580b325ba067c0cd90fd0dc61f8c3b686e10fea1c9437f824102924b846168d19250a4444953823b0452324c0e58c54a54f033405c80bf0d0e1a3c04e80a30042014c1f78420a50b48bc888d2cd0d4230da68cc08502d64b343508c50985b031406580b9031600240cc925922c6090495f929f2516017c05992dd0336067c970927721fa1b8c3f1876d0dc21fd43928319019a02fc343868f20be346496a92a725ae324c11d9111185a4a142124c938332002492c9163045208b40e58c9d193617346494d19818a032c0048241063249640cd905f01721a44347808504ce34640d882a29a331a4406280cb0012090494f8319033249648b192bf03164a2c0cd905f0d1e021413380b9033e4b8493b90fd257a0f0c1e08d19091e33fa95ec199001249648b192bf0316017c94f928b01661b943e687530dc61f8c3b682410172032c06292d10af60eac28192bca5c34adc664505f8c7218b482f92dfa1260bb296ed2bf253e00240cc80cd0196031405f868725920fbc960837118f14b6e1f883eaa5b30fc423452a798b2307462a911103964a9a96bc0cd017202fc34383eb013e30c42698c34a5ab002492c929f25164afc120819922c6062c05c80cb018a015c0278c2524ee30b2942c37107dd43f60049259253e43f495c8cc8a1fb4a7c87e92c90332002492c9163257e062c02f928b01661b843fa8725060a4a14114823b25a94a1694f90fd25920c140cc800924b2458c95f818b00be4a2c05986e50f9a1d4c12080b9019603140e392592516085c1649285064d4b5612092d38172032c15352d1843a0a8c1648335064d49de02f80b30dca1f343a986e30fc61db437087f50e4a0ef41b083a90af6086410e81c7059208a493b8326a59f007c10c52cd98d2313c61a80f302d60542965c4a518c54b26004925903324b1e0b18a65190d4b166188c3709a64b0e2e683e0a51709dc94550fda57e4a7c0cc800924b2458c0c580cd0196031405f805f0d0e0f441f583ef081a43f46648cbd04fe4b0405950fd806a4afc94f8199001249648b1818b0196031402f8277016643f496086a11a094b0637187e30eda0d7c01a805f077a4a1c1d450fd8332002492c9163257e062c02f827701661b8c3f1876d019603140cf928721f94afe94f843d0876067c69452bd80be1a1c1d483650a1e43f295dc3ef198146660cf819d19ed335e8a68ce4848300241209199199a07149418cd6a56b074c0e892b38bda41ba1ecc277060a004c00a815707b208ba8ccc24119ae0904004928319b2067c887c6a119a9090606680cb0c1e090221fc05f2331) (ReplayFast.packedGroup 6 0xaaa0a5c02309a6345c940819100ee30c40a583b09863036c06a8cd124c630c2977ccab0d7a3342953c61719a1482e13c800919561a84677833305920f5a1d8c05f010248a411c8cab004e00d40e3827d066e15ec1d891ba87af017c88d414f8d42345a0a5c0c90186008c2698d172502064403b800900be48a411c8cab0062071c13e80b30dc61f8c38d8209059204b419992a7059a33ba011c07700be1a1c011814f0296020c85d844d25c60fbc6858cc506e2340c02083bd07ae34743548c3501aa4bac135828705223354658823f039a08a403886d10e4d0f5e03b805f01ba10bc307826b052633dc0c7811c8297053c011807700be344c0a5844725de09ac143829105260a3466a8cb119ee331406d81cd031e4bdc1eb920aa5ef111c97ac05f25b94bbe844814b829e344c03b805f1a3a0374216814b019e09ac1488293051a32c467b8cc5039a063c96e414b8296183a359c42d00be0d9435951e380be1ace1e083a88297053c6898d1d01861144685836507824bd467b814b198a1acc97791669a33446c67f86c08d670f040a78d1306ca10b402f86b31a31326e1a28ce48d67344c21680dd00ee017c3b687e30dc602cc13692ec8297002419982c91a3a037403b805f245208e465881c703ae326c01f80710d9e1fcc35980170296478a97ac14f08a2342c1e08365018610b406e807700be063c2828cc504ee02cc37187e30eda34661d48cff8af6182a282c05f245208e465881d704f6090464d414f99fe115c0a7828d05220a1c13580cf0182134c0c880770d0e346485d83eb0d5210341f7835f2512309c02f86090af64bc42828ca8a5e3017c21d919d25c9309e06d80d5184d4b9602f876d0e360ea41de9187194d4a26269819100ee017c8ab91eb197a035401d843b251134661468291050e09ac067805f1982334465580db0a0b0734304857b0a0a0cda67fc14f052609ac06780c109a61a1c67f911119de33c41f583ef07e20d7c8e04cff829e0a44143826b019e0304269819100ee1a1c68c92e521760fac1f783f106be0dc49038cfea5130ef408ec11d016533fe0c880772512334c6848cff01b610ec973c3bd087d4a260c8807700be037421891c1251232a2972c05f1a2232ac06e8431039a4b7690383369a33053c14680c709a6064468c414fa112183c0a792dd09a6064403b8009085611442268d0719de4b9c6888333254e037416480f3094a454413691f8a5bb134c0c8860f00ee030c215844d19de344466080dd245232ac88991f9a26233420a7d089029d348e0408239004e4b920a7d2eb029e09dc96e84d30322008c03b805f254e344407980dd086202cc36f86e10dc61fcc3fa87e30f121bfc392876d02a2183c688843101ba030c06480bd08a2341c1e0928723f208a20a7c4d3032201dc343814f1a46020c226802907dd4b7684492dca5cb1a443478081046a08e406881d725c94b7603380231a4609dc975860f00ee134c68880dd0322017c21880b30dc61f8c3b686e10fea1c9437f86df0fe61e240338009018602f42288d0707824a1c11491f902a203b4097528780be071c00a81cd07524a1c65551f982d21a3c11d91f9013a028c0298420a3f334442188c31010e13fc2344d2389a6064403b814f25c6346668c91ea829f34446608431010248a411c8cf3038e4b72011c14d029e008c691829323f233da691d1f919ee44ac67240238292053403b805f0046348c22b92f104d60a1c149828d254a32ec9078ccd01aa00ec11f92f3a4be022295dc02901a1348e01180770d0e1a3c95d8083089a0fac1f783f106be0dc4214808525e209ac14992a51a464442978d2eb25754b2611e8830a577008c2698cef052644ac66f402389a61a1c18292c9004e008c01480c7019208e495d52efa3ea33928f1cd1d00ee10b49778cc504ea478a977cd1d085a01dc88992eda26233528fcc077060a33140409229051a4b8c11c8cb11a26071c0eb827b193600fc8fc90891a3947e602f80dd085a0cdc059857b0dc2184c3fa84510d6e47e468552eb889a183a973ccef05264b9a974c0e101a14b9e8fa8cdea593134c0a68077060a4b2487e808124520a3411c81c725c6341c96e84430c1d4b960728268a5c702041468239006a1a1c22683eea5bb017c6838d111956114406e843104f6184c96bc57b066d4b2618284d30292053403b800900be1a1c21d8d1908ae03a422392931982455c04183eb01aa00ec06883f1011609ac92f4d198876134c03b80090d0e1a3c6798083089a0fac1f783f1006a0d7c1b884291a3203848e080d1051a330a679c05f198234440409229051a037467952bf84d6183a949c447244b0a3430751c180ee348e06e83c1226d3466135827101a208e40718cb699e708e41e08cab03ae09ec64b8241816600fc08ec6e30da201c2004c0cb019a066408e80d501ba002460f8c7f0d52183c9644009823a037406a80cd01961a1c0ce819f04824714691860f001233cc67b8d131a520c143ea4cf38012348c08e80d501ba033412091c5033a1a1c6798b3f23821a8468c51c19a461a1c67980cb019a047406e860f033631ac6908b2f093a14046928539167133ce00480cb019a047406e82410c1e348c06a91c5033a066c343830518be33ec67785cd244a47046795225833a033408e80dd00120c1495f8cf08013)))) (q (q (ReplayFast.packedGroup 6 0x17c05986e30fc61db438d88a500d21b843fa872500120a0c8ce8d1d17de478c2bd8219038e18141174bef84f200542fd822e914b34a413c8d0b0012017c31a862d196216d40e68585041e229416482cd026631a2283c023029634a434380a92176342c21e808300ee33149148cb104fa16146818bef19ee063c2834d038296331405480db22ae0a0466a45078a0e1a1c85d843f1a15141e34390bb1a160ef41e08d0320fe3472054c023029634a403b8d130a0e036c06a8cd5186a44c467b8583198a173418280a90506424c67240a981b6335406a8c350b0633140548d291962073411787270fc61c6c2ff80a900be461a66bc5b5194716145a245838502498a283c023029634a468984390b0633dc5f78cc50b9a141c64dccb119ae0712283c023029634a45f78cc500ee051464d8cd50d7a141c4e14c9b80120a1464d832e97df002402f808124520a2c84f8cb104720ccc197823b04fa071c164833504121c5c3f9872f053a4bb22c1c023029634a421c807700be063c13f80b30dc21fd437f87250ef6160c92c8cc50b9a0c145f7822f002205422c1c023029634a421c8077031e017c13f80b30dc21fd43928cb10b0633142e68305039a08ba2c1c14b1962008c694843900ee063c02f827f0166328c66a86171a3a43f405d80cf08e60fc42c1513d8b9241ba2c1c43901661b843fa877b0bf617fc1ee8015066d15f62c1857d20dd43f6040800900be08e469181c708860cdc2c28d0a9947020437087f50d6e1b7c3f986d3029601dc02f828124c608d411c8c350476071c01d8ab3a5f202241e98147828e005a0a5c023029643f45598ca3227a035406e92f7254944f687e802302962acc6518cfb04f2020c940819100ee017c34380b30dbe1fcc369913d038a333430b8cf123ea4a92888c23f222144f6011928100ee064487e814b1566328c67d827900be02cc37187e30eda1b7c3f9878900120a0c8ce930922794b962fc92db8782020c02f868725b544f6678914d19c1328e0c8807719460a0c9828ca3050644f2651d2e504ee328c89ec6a122794b6e8f183ab06be13f496cd2d907d944f6940827700be02cc37187e30eda1b7c3f987890da61a1c85d8d0f19b244f40418687256634848fac23f0882444696d92f899471a84004919d2502017c05986e30fc61db436f87f30f121a1c85d8d0f227a3482559c14b0046328c8fa8ab301b6035406e92a5050a4c0a559c023029643f465191f519f6020c34380cf07de0dc41af826b21764a040c8807700be02cc37187e30eda2acc142930b25e216140394ab3804633ec02f9111194a2acc67551f581061a1c06783ef06e20d7c13590bb2502064403b805f23ea02cc972c0d501ba1a8495951f58d421b8c3f1876d2502017c6878d05077a140c1d34ca3829647d465180db01aa037495291312605328e87e802323ea33ec13c8687029642ec940819100ee017c05986df0dc61fcc3f1878926024b94985407380e6328a972c71b0eda09e40418687227a4b9c83f844107de0d7c2ff92e4a61733ec65486bd199d4c06011928100ee064487e91f519f609e402f80b30dc61f8c38d876d0dbe1fcc3c48687029642ec004919d26024c2634390bb001244f4983cced065e0d1466e5301a5ce342297ec009238332948e0832ea5df0b24199519d81061a1c8ce52e784f2002402f8cad19e207342c283330592083a8fac023029643f40c88077060a1a848fa52bb86e24a260718428a3eb47d406a80dd256547d665a81cd04ee1a1c85d80832502017c05986df0dc21b8c3f987f50fc61b3c3c487250eda08a48fa8cd925fe08fc1b88c37082a0fb28fac6872176343c0419281001244f4690919d888203ac95d83eea27b017c1e080830d0e140c27f83a708d20d7c1f883eca1fb008c89e90fd24b24bdc65d50fd804644f467d814b01064a040c880770d0e43f48ce80cf04d60a2c14083ef2222329466683710b0a036c9738ceaa33b43f4011913d19f6052c0049157233a447c139827d065e32848e0c345194546763438083047200d41f683f107de110411a823b0c5a42ec31a85b52502064403b805f01661b7c3f986d325f24bbc04d85fb0bfe467c0a4896699f702ac67d50fda27a1a1c0a590bb00464a040c8807700be332464f8cbb04fa43f48ab919d23e943f60118cc9193e09f487e814b01061a1c06783eb07de0fc41af837123824a228fac6ed00120ccc1648ccb18b247d465c513d829644f4067826b25fa0a04980930581b60374981cc270d52334a980c0230d0e052c85d808307de0dc4940819100ee017c05986df0fe61b3c35092ff80be343c6828041077a01c297ec02324f944f60a5802322ae44f492c927ca5f7185c65b51578106002406980db01aa03748ab8239004e03442208cd324c630ca89ec0230632447c0a59281032201dc02f80b30dbe1fcc36986a122794be601d808ca5df30cc6118c2f0782482e2c2843ea27b020c03b80090d0e332411a8239047600d40eb83ed193a0fc489e803f011a30da0a5c4d300464a040c880771a2e052c9058cc125f233bc147828523f24bba97cc4d30046053a905c14b0046134c68b828b0d4233ba0a5c02309a6345c940819100ee017c0a58cc104f21a8467791f901661b8c3f1871b25ee482a8fcc0db23f14bde89881c498630b2409943b1817a) (q (ReplayFast.packedGroup 6 0x74c67d80cf001217345a28585238134060e9802308a633ec0a38279089610ac06780770012017c0a680b30dc61f8c3b6871b25fa07342c286b3041e4bbc67741478046114c0e981471a0249640e28cba9a03008c2298445028e074c67d844b089e10ac31a862d0b6a4b9c64a814d233e32be2c28617194132566128caf254d3096139827d1941051e0e9814724b24af465d414783a6008c2298cfb0896113c22286350c5a16d40a38be5184a32542c19131197532560e9913118553096347808507f210943c5cb2b0c0a2ca20a3c1d3004610ac0678077001205340a48c950f16051c2c18cbb065e0d1465c414783a6008c2298cfb089610ac6128147184532560e9802308a633ec225842b198232ac0a3c27d028d1e2e01d83f901161b543fa878b2325074e01180090d0e074c06e8c95210634028d8c2cd0b9a2b0a680c4fb2361335e222844f1a11325601181d301aa037497b807d01b64b5c948830501a6002434386350c5a0e6c680851525f6498466b92b30b6a1aa41f58cad082a14bc2c28c9516394bee034828301a13406011844b1a014bde34390831865335e34392612106344469085cd19ad4b5e343908319a54a463439083251330cc2c18cc2a50f33242c18c369a03074c06e80d501b6008c22292271a22334c619858319860c142e689c299af0e6c31a862d19ae32b264ac3c3077a34020e9c6870046002489d81d28b03020c34383ef06e200a41f5868f0506467494480d083a7008c004868703a610ac28c457d85224a420e9c57d04ee063c01180770012017c34380b30dc21fd437f87250ef6160494381d319294a1e2c0802300121a1c3e38518994f0a0c3074be380be4b5a0a5c18f00ee052a3e3c44f08a6343a2c0c02300121a1c28c857d04ee01dc0c7805f01661b843fa86ff0e4a1dec3e381d30b0201a437187e30eda0c1401180cf088a34441e09287045208ec9538be1817a033c15341d3860a09dc0c7807709aa13341ec85cd07ba08bc454822d07e217b400881cb03a6074411d869d02a205a4043906f17c22f8c02880a48b031f1c2fb839b0afa09dc03b818f00be02cc37087f50ef61c9437f83050c6a18b42da858117cb46ec8cf45818bee18b41cd86350b6a0c1413b818f00ee135426683d90b9a0f741178b45045a17b40e681d303a216045f2906e8f8f008c3e38ca71a2e4bb622992998522183a653c02300121a1c65392988f8f15f413b8077031e017c05986e30fc61c6c37087f50e4a0c1401184fb25da32ac0e6822f0452461c2f085490ba2161c3e387fb259f2024351529980d215f413b8077031e017c05986e30fc61db437087f50e4a1b7c3f98789060a008c004868725321acc8c9857b07e20f541fc92cf115208b428c823b017a114c0508c36a5e3114c93052ed8afa09dc03b818f00be02cc37087f50e4a1b7c3f98789060a008c94c80090d0e464c1ea822f0a3207342298cb4a53300243438519244f11142298d20a3271a1c1e0922708d115f601191930af947d634383d123d610bc8418cc2a3271a1c004913a8afb008c004850723ea464c13f818f004601dc004805f0d0e02cc37187e30eda15f492c8cc125324a9695292b4a5cf4bec66152b580124602952d259088a330c681c5ff0d6515f68c9802300121a1c9318d030afa32568798d068afb008c0c780770e221354266857c8e23002434390f3195115f613f805f016600243438ca7010200243438235047208ec0e381d721e61b8c3f1871b0dbe1fcc388827f00be2fac64a803f03e607c410582090bc60ac42be4d03810209fc03b818f00be02cc37187e30e3600241cd8caf195646ec105820d038e0b24166823918c6031c0994caf80ee017c05980090d0e0d945598c21194f033c28c4c2181021b843fa86b70dbe1fcc367807700be08e40e381d7191200fc00b807101e20f0c1de8c3d195e123c6534ab38102017c00486870b0a14640678239038e0cda0a3c08100ee017c059802300120a0492a8583046a08e411d81c7028e469468386e10fea1adc36f87f30da601dc02f8c95185e00fc559414780ee017c05986e10fea1adc36f87f30da6308401f8c971956308c1b28146992f017c6814c218dc21fd435b86df0fe61b4c03b805f192e30841b2803b028f051c044526384fe01dc0c7805f01661b8c3f1876d00121a1c6608c9f24c64a668798cbea4c7002434385850d66420466151938046141c004919323eb46948b25193999202049148319223e063c03b800900be1a1c05986df0fe61b3c69290f31a1d3496004868723260f0c1e08d251a4211142958514a3270204004805f0d0e01c401d803f0a3230dc64e80cf2325462637187e30e3633240409229196a0c6488f800900be4a6414081c904720824013803105920b340968c6aa2af43f46838cbf085a4a4c68450fd886a10bc66092931a2133ce138827b1941326e02f8ca9197e02041468239038e082a283c6870012141a5f7ccc1252633ca283c4530a31052e07980a9859a4542011c6870046052c05490bb1a16141c5f788a519ee326c8c49166993734a464d8279087a01dc02f81cd1a07161419b48a597de01dc0c7830511492fbe06a80dd2569229669482790d0e42ec685843d0106017c05986df0fe61b4c4528cd50c2e34743548441222230d2452c687217634a4685843d04f2) (ReplayFast.packedGroup 6 0x1c6c06780c300461a1c9058585167a0c1419086a1198a462c107520b831e01dc02f80b30dc21fd43bd87250dfe008c3438d2917e234848c48441029e0c141ec8b3f02aa055c1ed85c70b9e1a7c8c9c4f701ee03d48374257819e03240c781d300ee002402f86390c5a113422384511a2234746568d0904f602cc37187e30eda33fc8c18c6521260bac09941d383a6095c21592b484af095c65281d300121a1c28c802300ee113c229844b19da33ec677858506ca1acc9828cfd8ed630d63fa877a84af095c215842f086610b4930910c84af074c004868704ae1462617c0810502034236ec08307d50ebe02f83c10db9095e0c781d3004601dc02f844f08a6112c88f80b30dbe1b843f987f50f121dec12b8ca9195632d41b292fd2325095e03b818f00be02cc37087f50ef61c9436f87f30da6112c22780cf0186008c12b83c10f8e341c67e83df07b617340038c2e84af01dc0c7805f01661b843fa877b0e4a1b7c3f986cf0c5a114c31a844f0b6a112c0648023075e341c67e825707b50ebe03b818f00be02cc37087f50dfe008c0048687075e0c140ab8b3d01da03cc2c2812f18d50ebe03b818f00be02cc905918883a7008c03b805f0d0e074c95492af186a33dc676819100d642ec6779261223e33ec05986e10fea1dec1d79304a55f1a1c218842d185130d695481d324c2447c9428687217601dc0c7805f01661b843fa877b00464c3461a92af031e01dc01186e10fea1bfc182815701da01ac004812f25994c3603583ae986b1b843fa877b004601dc61a9188a617017c05986df0fe61b3c0388005066d4c1e07381bca553074c011807700be1a1c06180cf08564aa467b8be919da064485d845119de447c67d80b30dbe1b843f987f50da61bfc392877b260a001c009801506d60db40ab930719760c1c2e6822b07be1a6c2f6930987ea41ba983c583046a30ac11d83f901194c1696183db19760fe42c18c2aa55310ac0e9802300ee017c343818f2552447c05986e10fea1dec94290bb25b24c1461a92afa5864aba61ac6a11a2633141ed858307f230d2982c1d300be008c954842b00ee063c88f80b3250a1b843fa86ff26061b8c3f1871b01920d7c009801502ae0ecc2bd8321041d4b6637087f50e4a1bfc0c78077221a46241ec92d8a60732c4980c6a119694b6637087f50ef61bfc0c7842b017a030c0118077221a46241ed830507e20fcc1fc81551a0a30dc0b48053013d4aa60c7842b019e030c03b844d08a2341c654827b01661b7c37087f30fea1b4c37f87250ef633f41ed800707b230be65f8583046a30bc11d808c99fb09ec05e80c300ee0fc41f983f919fa30bc2c18053197e4aa4050425780be001c03841d380461a1c31a862d0736074c93085b504ae324e65292a719f5095e0e99261223e10bc0118077028a002402f8687031e02cc37087f50dfe039c12b808307de00a401980d1050204bc64942578dc61f8c3b686e10fea1dec1cd842f004601dc12b91e325b246ec2c283db25fb4b0c1fc92f7993e160c61152d980460f043439189162f0c1458b425786ca095a36ec39b074e0eac1af83651a0646ec68b41d38736008c34386350c5a074c67b8ca503221b7495eccfb256716d4953c585247717ec5ea46dd819e10bc011807700be113467783650dba1dce67f86b28dbb1dac3b687f50fc61dec37183db01660fe413a85059856160c65d41d3878210bc1cd845700ee002402f818f03a6447c22a80b30dbe1fcc3c486dd0a0a03240618687025e1dcc019851b25b1141603b818f00be02cc37087f50dfe033c0618023028a324c96a8505047212940e38c9718ad1b7637187e30eda1b843fa86ff0dbe1fcc3c4818f017a030c1e0842f004601dc004805f0d0e0e9c1af801307da054c1f8816908d2146c0de41d3831e033c06480c3085e01dc004805f0dba074c059827704f632c464f84a50472315c018812e8ee702f406486390c5a04cc91d81c28dbb11340c780cf01860f04217807700be4a9c059827704f62fbc64f83650b0608d41d38c2304761dcc1fc86dd25f14a9e02f86e10dc61fd43f186ff0eda051c1d341d3889a033c21786e10dc61fd43f186ff0eda051c67f91e2828f063c011807700260d940ab830517dd008e01181d3028e036c06e918d22624b5a8e0d1f319f5051e01186870012051c28c518d8d0e420c678514d85ce0cca885c687210644c46784d038d0e340604183ee845b442c068414783a6008c227845319f6051c66b822d1433185c667422d8012033c0e98023089e4c1c0a3c1d30046114c67d844f088a18d4316814719e208b40e28cad0b6a161450c422d8012033c0e98023088a051c678832f068a33820a3c1d30046114c67d822d028e071466fc6171999051e0118453088a08b40e98cfb028e09e41e0844b089e10ac03b805f0c6a18b42da8cdf195e02cc0a685ff233d337e004805f19a246ec8c64caf8dc61f8c3b68caf0d6508b60e98023089634041168cef229a337a116cd0303a6008c2298cfb028e09e405e80cf00ee173411685ff168908b62bd86b30ed60a9c3fa823b0e4a08b2681c0230896074c681913119dd340e215807703a6008c2298cfb028e09e402f814d01661b8c3f1876d1a0534060e98023028e112c06780091a024704677832f068a337a8e0c02308a618b422786350b6a))) (q (ReplayFast.packedGroup 6 0xccc16480c322f632820e9ccb7193e09bc0e9436b860a26ea120c44d019e030c1e0814f00ee017c58b836b0472075c6538ca5199a32441378240994f053c03b805f19e6181a58bc44d019e053c03b805f11bb4a5c303d1ad01650dae067814f00ee32dc65d8c9f04e2074e67f930a829f008c004868703a601a492c8283029e10ac1b58b170c1e329c67d84390b0203ac068860711b9329e940802300121f545f4d1a523152c5e1b5842b05060e6c21a8581233a49848b245818b0234421b5c42b085e10cc216910d0afa1604683414f86d6053c0c79131221648020a7d131029e0dac0e9828324b201a4011800919ae183c6538be9162e336a653ccf119f603ac8ce8ca701a12c5e3438b1699b72ae46644cd799ae2fc466d8cdd1a531a843ea4cdd99e2110c6764cdb97e234842218d0e97e3111c2288d08829f44c40a74bed816630d4370414f86d6074c1419259004601dc004805f029e183c82f80b30dc21fd43bd8bed248e01dc02f81d324b20a0c1b5814f0c1e417c05980690046002434392b3162f0c1445186a101a203ac690414f86d6074c92c807700be053c1d5905f01662c5c678844519ed2c5e37087f50ef60dac1d581d324b2008c03b8b17114a11142259227167234421d5c453088e34720a7c36b03a60a0c92c802300ee002402f83ab20be02cc37087f50ef6053c5f6ccbb19e233ec8ce8b3919dd053e03b805f01661b843fa877b0e4a1bfc05e836b03a60a0c03480230d0e4acc1828b3f24ee055c0aa86a10d3e3414009801101ee03d45f88d2120fe08a40a785e10b9e4af41ed43ab80ee1a1c22684471a2233c45f68cc306ca09dc18280b3167e1b842e385cf0d3e1fd437f877b02ae464c0aa436b80121a1c1d5836b226230b628c920086d744c41d581d3001230b41b5929917d233dc8d28cec994f4a746774be9a4b2008c00486870a321f563438d0b198a34a485d83050faa344a1b5c07700be0eac0e98283185a488c05986e10fea1dec92c80230d0e336c66e8be9197633ec67690bb06d633ba616c3ab03a6496401180770012017c6168ca720be02cc37087f50ef6491c65d8cfb1672160467752478dc21fd43bd81d324b2002434391898a32229601180771a5233144528b391a2530b61d581d305064964034802300ee017c3438cdb20be02cc37087f50ef6337465d8cfb167233bc0418c2c99bb0eac0e9828324b201a4011814500121a1c07380d111461a849364cdb8756329e65381d2875744c41d54cb988a2337259cc36525851d4e1d3801306ca04a4631469b979a14045e143f78d0e2ce42808b2e87570eac1fb818f2402113c67643f78756074c92c8cb920be008c03b805f0d0e02cc37087f50ef61d4c5f48cbb19da33ec85d844f19de33dc1b5c5cd260a2cfc1ef836b06da0c1c34d83f507ee41ba3a9c1d324b232e482f807700be02cc1d580230d0e4b643508753060a1f362fd8b3e8ea733142278cbe8757074c00483ab031e063466d8c5e8757074c92c8cb920be008c03b805f01660eac37087f50ef61d4c67b8cfb089633bc1b293048ea7074c92c8cb920be01dc02f80b30dca1f343a986e30fc61db437087f50e4a1bfc1d580bd050601a40118b17060a055c009801123c608a42bd823b25a12c5e92c8cc508961b8c3f1876d24b246249528cc087570f0465c81d3004601dc004805f01661b8c3f1876d162e33ec1d58cdba48e336a1d5c68718be12945e1860507552c5e03b805f01660f040118687162e4ace3509188a48f01a416f9221006204d265cc1d324b2008c03b805f0d0e114c2268451240232e46768beb197e342c683830504ee2cfc05985c70b9e1a7c37087f50dfe1c943bd815502ae0f648c9d19307b548060c7819119ed32e603b805f240202cc9238cb904ee336a65cc1d324b2491c65c5201889a4802923c0bd248e074a900c1d3050646b667f914f8dc61f8c3b686e10fea1bfc35991e3028e33ba840cbcd0c0a2f2a0e9d13103a5339e67380b284af09d488d41d380461a1c12b81d30856498490092b32359074e0e9825719e20024343914f210233da8a7c1d304ae33c40758be9194a008c03b800900be1a1c0c8914f24c2447c67d80b30dc21fd437f87250ef64acc676806b217633bc94e80d1050232ec0e685cd25862cfc11583df00260dac1b683070d3617b40a992bd89ee41ba94ec68701024a7446e52b399f63294954c6870c6a18b41cd92b2a29f074c12b8cf1194a008c34386350c5a110c22392bd19d9095e004868704ae10ac28c914ea3171a1c8418d08a29f1a1c8c592811a5210f421c914f2509462e215926084af095c0e992b500461a1c31a862d088a113c229922719ae4acc656425784ae4984981818f00ee017c0e9825724c2447c05980230d0e462c1cd90bb25524c34182928f167d4c36035800925fb1a8468e8cc501d630ba954c18f00ee017c05986e10fea1dec39286ff00461a1c6909189221a03ac18281cd07b20f6c451815504520fc404381690476028c61b518ba23e008c34386350c5a16d494292a70dc21fd439286ff031e008c03b86871a522fc48c48305039a2cfc0aa815704522cf434f80f101ee03d411d85e10afe41bc628816f22be30da12bc1d304ae447c8c592850886482e68e86a11a41462e31a862d073616d4981818f00ee017c05986e30fc6) (q (ReplayFast.packedGroup 6 0x3dc66c8225199e00e41d7c443075e47a465b43af8516348a112c1c519424aa466c40f781ea0c64001814f19a617dc22391c081eb053c07a800319a61f3422292b481eb053c666818f0006334c9498753196d000e001842f086610b49578507221901ce18282cd157500e63439176800703d400180ab0c2e01cc0a780f5000607140558a190ee601dc004805f194200e40598191234a335201cc00900be1b8437187f50fc61dec38d8039196e020414582390666071c67440398d0e42ec668802300ee17341ef845f1719000e07b861701ea000c92c905f00ee017c011807301ee1bcc0c780b30dc21fd43bd87250dfe1b7c3f986cf028a0eba001c69f00121a1c61680f501ee1bcc07b861707b2020407a911f00ee017c05986df0fe61b3c03980f7044a01ac34f910d196a000c03883c7246a3412001c07700be02cc37087f50ef61bfc0118039000e000c002803b07b6054c2be8c3707e205a411d80a487b303d488f83d901ed1a7e07b80f50d3e496482f86f3031e01dc02f80b30dc21fd43bd87250dfe1b7c3f986cf24b203d40398023028a089422787d50d420eba34fc0f701ea01cc112844f240203d407b911f0de603d406780c307b208e411a81c7047615f430b8cb48afb01dc02f80b30dc61f8c38d8023222a0824164927e87b301dc02f80b30dc21fd43bd87250dfe1b7c3f986cf01ea01cc01181450c2e0ebe8868cc924da0f64376845f07b5089630b8d0e81ef053c07a8073199a333c66c80f7256a443a07bc14f089e443a07ac073001203d4149833301ee4a6416d8cb881ef053c07b91f300120a4c19982c900ee017c22984511952342c1378191222602cc8f08cbe81ef333c22891f281eb01cc0a7802300ee017c3438225075e496494c929508a61134228920117d6341c6858ced197e02cc18286e1167e1fd42e385cf0d3e1bfc392877b07b2055c1ed80f701ea4c221d7c07300121a1c1d78c2d00e608941d780770afa3294912826f03a632ea2bec07700be01cc112827101661b843fa877b0dfe1b7c3f986cf075e008c34386090afa0c1437681570026004422f8be307b6475a2bec073075e18242bd860f051a01dc02f80b30dc61f8c38d8c9b0b2e331a1d7c07700be033c2298451240232a4676827b01661b8c3f1871b19fe32a402f9187193508960a78077199a333c0c78451244a15f465b8ca119e6074e0e692f480e7053c01186870c6a18b41cd81d300e6071405585b50c2e4a9c650407380e600243438c2d03a60ebc92c8023029e08921d7c14f03a601cc03b805f223e0ebc059818f19be33ea1d7d11f0782002434386df0dc61fcc3f186cf0eda1c6c1d785190f9a185c96a80670012017c65a92d500e2001461882088f9b33343b4d10f19b1074e03991f300e64a640048687185a01cc1e0814f00ee002402f81d3252e02cc36f86e10dc61fcc3fa87e30d9e1bfc3b6871b0dda0c14652930b223601c42bd82c9000e184c1d380c7024e04cc62f475380ee017c0a7929701661b843fa86ff0442008c004868724b6227c0ab80ed01e6336a0e9c14f03a61d4c679826f19491d4e03983c100ee017c05983d725c60a3494d914e87af01dc64f92072615074e0a78ccd196e4b8c1468ca680e7053c011807324b2074c0e283d70ea6063c37947538046053c039925903a60714112c3d720be0f0403b805f01661b7c37087f30fea1b3c37f82250dda0c14379c61719f51bb6011807700be055c001807087af1a1c92d87cd19b1089665b86171991074e03980cf0012114c0e99201229a459a0e9c44d08a601cc92c80cf0782053c011800900be1a1c0e9833305920b6c17383d70dda09b43038bc3044a2cba376c3c100ee017c05986e30fc61db4376875319ca1da4965460799aa129462d43d7873633146608c5906ca332c25286f324ca0e9a0e9c44d019e053c03b805f11ba11340399259019e053c03b805f197632dc138860680e70f040a781d30ee601cc0c78cfb0c2e333402f8ca1162e16143604073829e074c3b980cf00ee002402f80b307ae1b8c3f1871b17ca0ccc05582c923ce01ca5f2c14f03a61dcc1eb822100ee017c059839b0c5a18d42da83c1191a30946588ca5196a112c1828caf17c93236110814f0ee630949808ca4984b01dc02f80b30dc21fd437f86df0fe61b3c0118145261601c42c2800319f649b40ab4773a23e309405543d78d1e1a440a780cf0186115c0e98773046a08e40eb8269006a0e6c03b805f01661b7c3f986cf07ae323422a8c951a4932361cd868707da105430b92fe8ee74b9c66443d79942323466c81c9192d074e06783c1029e002402f845303a602bc0c89201196233541978333066a0b241208d191989090606780c3047208d40e3823b2169074e22980cf029e01dc004805f04820ccc16481d31962335413780b323c232420e9c14f03a608841eb915904ea32821ebc1d30012033c12083330592113403b805f01661b8c3f1871b0ed20f5c655476980ee017c05986e30fc61db43b941d3819e090422680c30782053c03b805f03a608e401881d71922442c1378cab191200fc03886cf0fe61da43b9510b819e03240a7800900be33446468365007e01c436787f30ed20e9c2528cdb825e316a648c0cf01860f04004832f066a074c11a823b00be02cc37187e30e36445458bc009019e) (ReplayFast.packedGroup 6 0x4a4407a92870012008c0a38581250a01ac97e45818d0e18d4316839b0b0a16d446c92fc828f0024011800301b6035406e80f501ee18d431684430b6a4a142c28687247503de34386350c5a334c6788d2125120c143508b3f1a3a17343028d11167a42ec22585810b6903d607a844724c2000c06d80090d0e008c06e80f706d6333207ac00301ba035406d80230d0e334c678836b2511000e0118003028e000c07a842b23e5000e07a842b00121a1c001920f0a3233da2bec1690375000e00183050046141e34389ba848349fc565400381ea000c00482412502141c101843d08722fa43438c2884071a1c101450781ea4a0400186871a42347421e8439231642ec688424181ea055412091eb086e141c6624241887643f48fa8cc482ab10ac91240f799a632dc1468d2281eb008c07b80f5028f02ac3438146829f42ec2da41478bf6281a096c05f048103d607b82930006002419980f5025a09b40a39089059201dc65682e7253231945f883ab01e60634958414781ea04b4136800901ee0a4c19982c9000601dc02f911b0e3e1e9437380b303220eac307412d81ea000c07b829321a2002419982c9065e0cd402f8cc3010248a484f8239195a08ec0e3826f216903de07a8003029e008c03b800900be1a1c1eb80f724b24a5405986e10fea1bfc392877b025a051c379815519e233ec67690bb19de4a742e692c307be004c00a83f102a608ac0b4823b047e30ac07280a282ab335c94a83d700ee1a1c1828b3f1146055c0aa86ed002203c40b48229047608fc11e91c50afa1a842e687d5234a341a379c147025a000c1eb807700be03d40a780f724b24a5405986e10fea1dec36f87f30da6008c34386f319e233ec59c8cef01061aa4220911118551bce0a3812d00060f5c03b805f01ea053c07b9259252a02cc37087f50ef61c9437f802300121a1c18288a302ae0554009801101e205a4114823b047e08f437686f30afa1a848c4457d98a230dc64e80550af91bce3438023060a228c03b80bd088a110445292c50d420274628805519391bb63438b3f0bf634820a3c00301ee4964011814719ae32fc66381d380d2167c1da4147828e03dc096800924b21a1c28c92b8828f03dc92c8003198632ec0968cc907ae01dc02f80f5029e4a5405986e10fea1dec22286a1114904b600183d700ee017c07a814f01ee496494a80b30dc21fd439286ff052204b40a38cf1088e184c2cc8cf8828f0a44001802300ee1a1c18288a302ae055400880f102d208a411d823f047a42246268c3319324a6402a80bd013904b614892591986111c3098599198d03de00183d701ea008c03b805f0d0e051c88f80b30dc21b8c3fa87e30dfe1c943bd871b03a603dc0968cf119da329467d90bb19de461c961857b06c64214675412d8046000c1108cd7223e0f5c03b8687060a2cfc0ab8011045208fc8e2812d0d3f476c65a412d80060f5c03b8023060a055c0768687113e002402f911b230e0b242ff812d259903de0e9800307ae01dc02f8147223e053c01180090d0e03dc6788ced19ba329465d806b2176348c67780bb076a02cc37087f50ef615ec34f833681ef074c0a380f7196a1c4437640f783a6000c1eb807700be051c88f80f500461bcc07b83d9018e033c2bd85ff076a343a379c1d3028e008c66491eb07a2498c69443d9810202cc36f87f30e5e339c19b82c9038e49fc11b823b053903de04080f701e9074e00183d700ee017c0a3911f01661b8c3f1871b0dc21fd439286ff0dbe1fcc36780f500460e6c0e983d90de60c146528cfb0b0a461a379c62d0c6a16d401180770d0e2cfc451815702aa2cf400880f102d218141148c5125fe08ec11f8057186e15f6072809c87b318b40a38635073616d401186871926008c001814703a60f5c03b805f223e02cc1ec8cb5193e15f495a86ed8d4232c22bec0cf088230841b28caa87b3008c0a78003028e074c3168635073616d41eb807700be447c05986e30fc61c6c00483d90dda348c05d862d0c6a0e6c2da80230d0e4a9c011800303a60e6c03b805f01661b843fa877b0dbe1fcc367868725fe41fc68b83650af91bb61cd8687199247942c2832116790f660118003028e074c1eb807700be447c05986e10fea1dec07a80c3019e11141ec80f7847203dc11a43d999922ae445241d38c5a18d41cd85b50d0e32b49538d20828f000c1eb814f00ee051c5f883d9252e1bcc37681d319491bb603b805f01661b843fa87250dfe000c5f880f500461a1c18288a302ae05540088169045208ec11f823d25ea1bb2379c00307ae01dc0a783d9252e051c5f881d319590f6600183d7028e2fc41ec922519750f661ec800307ae051c5f880f504e248948f58c9f00ee017c05986e10fea1dec0018bf10046183c30480bb17c61a7e239801522390f5e0c7918d2401051e0a383d7029e4a5c07a802300ee017c34380b30dc21fd437f87250d3e329418288a302ae05540088169045208ec11f823d0ddb308c8d78c888d3f1b8c3f1871b088e017c90443d78006008c343836b19e1051e011807700be1a1c1ec844725264afc65d818f01660f5c37083bd0fea32f437f877b20fe051c3078bef017615f61ed83f108e50f6607a8003195a330c678827b01020a3411c8235031e03de0e3823b0af903d6001814f004600243438cd301ea))))) (q (q (q (ReplayFast.packedGroup 6 0x243a9868702ce009407d860f051a00cc679836b0d860edc1d781cd00f22f8c21b88a28fab33cc00180090d0e31f463785190006489463881cd00f631cc06d80f71906323c97a422581ea4a6407a8225222e1dec0a387530d0e01fc004816701f6183c1468581075d1dee00180090d0e146407b47538012452c613458186ca10d403d8cf30d0e01fc004816701f6445c02f80b30dc21b8c3fa87e30d6e1c6c1d585810de7315c09b8c3c8b031a1c03f800902ce03ec076911700be073400b803d18720b3488d422581ea000c63e9299028e000c63980090d0e14640018c6f0c1e0a3463881cd086a01ec13880db00be03dc96e40f5828e002434380c308a2089488b816701f61b0c0a380cf01861a1c004822502ce00c411c869f01f6445c001845301ee111c06480f5043215ec2cc85808d3f4a5c94a8cb68b031dec68f40f581861a1c0048147044a059c07d9117088e0fac07a83ae87d71bcc63240f58856051c679800308a603dc2238581019e03d2112c00308a603dc223858108a210ac0678c7318fa31fc63d827101e9051e00180090d0e051c63b911900fe1d4a0a3c22500121a1c34781470faa4964141869f11ba115422b808307d60fbc95d92fa8fab051c00180090d0e1f5446c808321760fbc63d803302cd23663ea8225223e051c00488d90d3e0a04565c68700fe00240b380fb222e29941d78ab98d0e01fc004816701f6445c00181630b9a0daa532c68700fe00240b380fb222e229246cc00302c6002402f8c7b190e31bc63e845500f610e492a8583234a31b460f80f7039203542fc83368fab051c00486870a3208940a3800300121a1c46c808307de00cc87b87d491b308941cd911f028e000c0b1800922ca1f6434f828125c201e494787118d0e01fc004816701da445c00180f718d64b5465a82cd22a2035446c469f8d0e1c4222ac003258d051e0a38455019e0324112925911ba445c34380c30012059c01886390c5a1a7a50cc07922a123760018163001231fc643919d14c9115600181470f8e033c061822500121a1c22a88dd222e059c01880fb0472286485d919d1a11237663f844318f51f1e06780c30006058c0048687088a489c2258c7f1a22059c2e680310472330a22ac225028e033c0048455233a482a22ac00301ee089488f80cf018600243438455222e059c01880fb0d6b08e450c44558856033c061800302c6321c6378c7d14ca01ec2c18239183e071c06a8c96828f033c06480c3044a000c00486870d6a051c07b87c724b24a2c46e911702ce00c407d821915724964001845702c611542cf8cc71a56173468a47c780061ad40a380f7044a447c5654147819e030c001816300121f1c8d2844b028e17346834acb819e030c004868711ba445c0b3803101f608e450c8ab9a1761b0e3618c609433000c0b191dd114a17341d748dd81ba10ac06780c30006058c02f868718f6321c85d8a6518fa49542c1823500f631b460f823b016600fc1fc91a101191ad631c862d044a1ad488b808f01921a1c061800902ce00c434fc0cf25be4882047c0cf01861a1c0048167006208e407d91170006058c047844b0d3e064c6358c630b9a316234fd28b0006058c3bd889f0d3e1614452cc6b026e31423bdc0dd0856008c1d7c3af18c5023e88b862d073618d42da80cf01861a1c0048167006208e494580fb01da00cc89781690782037422b842b0006058c02f80f708aa0fb41f888a30ef64ae403c80b30dbe1fcc369878908d2146c1fb8223011e22942fc88d9a29630da452c6870a022f02451cc69026e313a3bdd28b07820374001816300be1dec44f807901661b7c37187f30fc61e243b6846925ca13f463580a91969227e6648585193d1dee94580dd00be49f403c877a8d6b000c0b18c870d6a496444f46b58006321c13f83c101ba10ac0b18c6f0b0a1ad444fca6508961f3235ac00300be160c35a8c1e8fb3000c3eacc870f9b1a84641477b81661b7c37187f30fc61e243b692da86d70dac62c4225844a000c3b9d11918ee1a1c03f80090ea7059c07d813718891c4603f8167004a1bb607380d0844b0a1c8948581044a183a2c0c0030012035406e8c33229631fa112c00308a603dc228844d0856030c112827722520a1c00486870dda160463f911702ce319407d86f3826e3132376c00300121a1c373cc7b222e059c63080fb0d8704dc62345818006002434380f518fa445c0b38c6301f60ebe09b8c48844b44a41129259000631c41d5d11718b21a1c03f800902ce03ec1b5c137187d08b689c86ce844b49841d582870006030c226845308a208b40a3822501ee09ec1b543ab81aa0374944436b80f610ac143800300be02cc37187e30eda03d463f83ab19fe445c8c18c64828f000c004868718f6051c65f422d800600243438c6f028e327a112c00300121a1c63e8cc1028f45f40b340f78326065c6349117190503d667f802380be01ec36186b28007002434380230006034c06d80dd01ea03dc6138cd300fa1aa48fc8147015608941d78cce828f0a4c223912b045903de89880f5828e0024011800301b6035406e80f501ee1a1c1b58c2b19f61aa48f48cee8a0b1f643b28763067d0dae343802306d6051e00180db01ba03d40a392d70f99051e00180d501ba03d494392910a0a051c92c92b6828f000c06a92f701ba) (q (ReplayFast.packedGroup 6 0x2b4179830501ea32ac6318d1723760b3456040f5815e01cc96386390c5a02b4058c2f3060a000c5fe8bf72362305a057c073258e18e431680ad05e61a1c65d8cc1193e316466482cd015e43cc95b40af99922f9c34386350c5a32fc2da889f15822bdc582830309aa133434e85c90b8a41ba039c00317f202b404792f10c7218b417980030d0e2ff45fb8c0514b201ca056c08f015a4b1c00186870c6a18b45fe8c051816305c18285cd167e29648d285b519463022056c0e7050e019c31c862d02664244175408f80062ffa01cc0d1005604ba004c2870555000e01c91310012000c1128038801300e4001800924b2023c1f5914b228602b44188743191502b6001803907d60714004808f00fe0a3c034912f065e0ccc0d980d108a60b9c07a8c5b032a3352047c03900060024147833305ce496407a916925da1152001c03900121a1c05680830006445c0b3803307de033c8de4003815a020c04780f5014e02bc01c800300121a1c6378c73016231c4145832f066608e419a82c9006a04b41f740b1811e000c6378687015a42ec63d83d101ea02c405380af0072058c02f86350c5a051c05585b5236a454c4bf918722861b0435483c118fd051e01c829325d502b601c80090d0e02b403f8167006245e434380ad00fe00240b3801d0062023c01c800302c6051c2c0914b228620c40fc8c8a828f00e488b8293237902b604780f5014e02bc01c80030012017c6378c73015a020484f828b047208ec1978333038e449a056c00318fa03d401c800908aa31c41498333059202b438f860f0c161e9422384510af61dc463f86b318f503d601c80f50406051c1f58225875e0712101c039044a44c43a9414781ea020c00486870406059c01983ef019e051a101c0f5011e1a1c85d80390006017c31a862d18de31ec639826f040602ac2da843d0b0a4a3442e911281eb00e407a83ab23e200e4004828f06660b6c621803900120a3c19982db000648621f5d13100710eae01c80f500120a3c19982db000631d207ac0390c7218b407a8225222e1d4c92891ff068a0bba112c0db0072000c91640f5807203d41358225222e46f2112c039001209ac197800318de09bc9068c7281eb03d401c800302c608942fe80aa844b03d421591f3007103d607a8039028e0a2c112807900f63302112c00302c6023c01c80f5028e0a2c149858101560eac2e686bd1955051e88b91bd007103d604780390632000c6398c7d18de03d42158439238103d60018c7d00f600e4004805f0166444c371845518e21f8c149871b236e0cca047c0390006002431c862d050a0cbc1998345242e0bba01cc0030ee6051c00180090d0e03d4047806924b21a7c1d782250d0e42ec04183d1000600241f5910d007231ec0b3803307de110430b8d0887d71a1c04180090d6a181c0b3803301f60fbc220844b0ed2229430b83ea8c0f000c004805f0d0e31cc6299163190e036c21e80b30dc61f8c3b686071a060d7c1b88c79077a0e9c252851919051ad600491170c0e340c019812e8c0f000c6438c73088245aa1d7c44d2531023e34380f5000600240478225a27603da047c68701ea42ec041800300121b9c0a380f519e6080c3438083001208940b3803307de023c220844b24150896679820307a2000c02f8c8718e631bc8da843d01b60894681837118f20ef498586c1001a082a112c44b0fb1080e34390bb0006002402f844d25c6340c019837121ee31e46398c7b18de31c402083bd01b601c436787f30e2e482207ac0f50406496422a868700fe00240b380fb222e0ebc07a820324b21154343807f0012059c07d8033222e0894001816324b2181c2e691dc8c0f01a46878d2b0b3e0eca101c22501ea051c00180090d0e447c30391170406064c07b90f318c1080e0a380f5044a447c303868700fe00240b380fb222e0ebc07a911f028e089430391170c7218b417986b50d8610dc21c842d04063482361d1fd0d0e01fc004816701f61d4c88b88a50d861bcc03d805f01661b8c3f1871b0dbe1fcc369823b0006058c88a85f924fe0cdc10683d5000a0724166808d18aa093c60e46c398b604dc62046b595722992303c0030012321c22a8c7318fa31ec637807b0872181c8d280f68c0f036c001816300be02cc36f87f30e5e181c62982cd0bf2339a303c0db0102000c0048607006203e411b8239187608ec05d829d027a185c19a8c81239a31fa303c00900d604ba112c0f5044a496456584548b03334465b85cd19b1089607a81470006447c112858101ee1dec04787c68b03051c07a911f044a1a1c03f800902ce03ec01891170d6a146407a911f028e089403f91170d0e00240b380fb0de603d40a3911f044a445c388868700fe00240b380ed0ea60e6c8b285810c0e47f411d86c28e2318b41cd86350b6a01ec68b8c631a2646ec25288cc8d870e6c31686350b6a017c38891150b0a467c18d8ce68c0f33449398c5b0c0e01ec8a84581844a1d4c1cd916500be16049708a6500f207348dd83368d6b033c35a4225873645940018687190e11546398c7d18de089407b908322d5089603d800318e6036c55987cc81eb03d494c80f50ef603d400486870a3208921b5c971063a25ba112c14701ea08943ea807f00121a1c0b3802500660dac65483b70b2e32ca1b5c14701ea08943ea807f222e) (ReplayFast.packedGroup 6 0x200e03d8b38829709ec0a5480180ca479a3ffc43723051ff603590f08ff7015485b47f5885e478a3f9c07525f11fae13a91aa8fc7000c52c47e180aa07e23ebc3cb215d1f2e34390a080e3017c038455d8c8a15722afc6450abd054603b81508413018c104408d80ea0232115c0790455054e03b815282af01dc0ab43a980ca0ea2044c07501110f7603d83dc874f01941d343ad80ca0eb2107c063041d082e031820a841b018c106412980c204a21edc07b07b50f7e03d83de811701d404542c58c8e0b12161c64705850b1e32382c68583191c160422f80f208ba1f0c07b07c119a632186688cdb190c33645618c8a15822acc6450ab1156e322855a8f831fac3e047918fd61e423dbc7eb0f6d1ec63fd87e08e131fec38446bb8fc61aea38ac7e30e291de63f992ac8ecb1fcc3bc47638eca1d8a3a6c7650e991cee3b2873a8e5b1d94396470f8eca1c3a37dc7650df51ebe3d887ae8f3f1ec43cf47938f621e4a3c3c7b10f0d1dde3d887768e1b1ec438647c58fae1f2a3e1c7d70f851e163eb87848eeb1f5c3ba47b98fae1ee235fc8070d7d1ef640387c48f4f201c3de47578eae1e9a35bc7f50d6d1c4e3fa87128d17200c34547f990021a2a3f0c7f90d151f7e3ff868a8fb71ff4345462b8fc218aa3d1c7df0c551afe3ed862a89f31e8c27c40178d7e005a35dc6bb002d1ade35b801695830c140c78277064d095e031825683a7110c0e94ab980d24882559c6472405299604090c68463020411848dd80aa42f246cc06b20f92336074909687cf020c1f340a580fa0292050c07d0141085e034821687d3020c1f443ed81060fb210fc069043d086e034821a843301a410c421d80d2087211cc081047108ce0408232846b020411a4237810208da272c68709c9139e34384e689d31a1c27444e38d0e138a09ac0670269027e03e809e813b01f404e40a380fa028a097c067025d229603f905a82c301fc0b0415f80fe057a0b2c07f02c913ae34384ea876701ac1d943b580d60ed2451c3d10451227e04092428fb3000c8bf47d586ee428a3e6c06920a11f1e0018c128f4b000c6084781800630323bdc00318111dce0018c068edb000c5fe476980062fea3aac00317ed1d4e0018bf48ea3000c5f94743852647ea395c5ef0d311c9620d84728e3f1074846471b86b21a642f781fc8e23038403e809f013a06ec38885f30622098238bc19b23911c46070807d013e02740de81bb0be6096c84346db8be609822bec22b0e4a1cac3fa87a50e621b6c14e8089066a15f2381d1730e491bfe35786fd86224192379c0bb0c211b9e2f984208dcb15b41cc46e3833e14bc0de46e18a5e06fa1dbc06b076d1b7e0cf85188dab19ec26246c38a5e1af60cf85168d6b42c428b469da4821c0a303c0e908e517263d287548b8b1c6c3f1875088ab17fc5ea42418eae1e02114c12d220601ca0b3c345247e0cba07ac7f30df902ce03a80d7048e0114044407381ea01cc0018c0b180a01ec0cc912f02ee05a48a5911700061a1c6008bf723b22fcc5fa827100c2064c021816701121b543fa86e1045202cc60684372106304a0b3c003047608fc8fe8bfe81eb03d40348073222e01fc34386390c5a06640b3803124420bb41aa924c81eb01cc03f86870332059c018924300e6445c31c862d05e6000c6028199229605140b1911701ea04b60018c0281eb0d5412080030d1e2ff46058bf717fe0b341ea85cd01ea305c894842481eb03d4564407380e6496409692c70522182c2cc8c84825b02b42e483050b8a01cc343812d1376000c9768a58825b000c6008687182e115409645c980e6496404745c580e6039c14185810555160e0cd80d08b03000c1aa8c028a0f02e405e8518899b000c60543ab80063052099c08120d901ce0588073015903d618e83aa80e701cc07a84cd02650f661ec83ee899b0c0c1f7868708ab420c1ecc00322dd055622785b4825b000c0964133826603d60aa80f5051a47ba0aac68f0d2201cc07a8081051a08d411c81d704d203840138cf3031e01dc0aa80d1088e114c228918f07de0a340018bfd14b2458467f83d881eb000c60580f5011e1a1c841800314b20c1428343ef800630021f5c6e5016503d603980f4845310b48ea40f599e6063c03b800317fa30345ff8c0100c6037c2168305039a02cc37087f50dfe1c94114823b047e08f45f98bfb00fa01448af80e117ea0274078816902a101ce0018c0500e6067c07a43ab8d0e2b0c55d83d5156d0cce00182cd17ed0c0e0018c1681eb01cc0669261026501ce03980b180062fe2039c073015b000c602407380ee02b40398081050208e401382350476160c92a818f01ea0c0c00180b118150c0e075844301a102c60018c1708722ff403180b081eb063c03b80f4828f11ec83940f5815a45948c7807301020a0411c8027046a08ec2c19255028e03d4112c0eb040711140684147815a04ce0018c17025b1a8460940ad80062fe4039927108a2000c6028077015a44a40398081050208d411d858324aa08848c7915701e903de00b91990dad03d60018c0b0163000c5fe8c0d17f62fcc13d804507f20364057d25f011902b60568c7725e203da056d2f1240101ce00180ad00e64b1c05780f5180a1a1c0588d170d4243cc68940b18c7218b405840f58006301431680730c6a16d405792c70c72))) (q (ReplayFast.packedGroup 6 0x231e3dc873891270ac408982c2911f0ac4161488b80fa01fc0c448858c860c848304881848608f472741db83b62aca439c0c3017e020c03f851709cd21663f390e31565215671f823f1e91208641082fc908b1944411c643243d2086356882106260d1c0db88231076020c189834700e606dc356807d00fe311c34c8189021a1764158864705861cec42a868b09da2162420c5450ab520ae1ea84d69047222c43988930c8e0acc41182c30e76020c0398c470d32223c2ec90bc904701f403f810d03112086410881f022620ea410c02b0036046c85a808100fe2104411882710420adc16187330e7a20ac15b88849083211405a80bf037a2104015801b0236330c44048858cba049c44282d2910342d4060802d042e0adc040807f11020b0c39990c7110a049c16688c7029239fa442ce71060a39ba440c07f110a22040a481271cdd431e15b873d23a20c2c0a488c70df3197437c4c47810601fc62350bd89da1a2a85bc01b005a07e285ac0bf005604d22c7c58f0c8142be3ef90ab8d8e1862854c7c50e91428e3ef87b90ab1428613280c1016a0aaa84ec01b005a07fa438c5db0bce21c284bc651212d1cfe39f880aa0df1cec837509785a6199c36587f0a12311d42125087818202d4153507d8c863222837c7f10cd141b614481dd0431416e1418f34a0a3014c05050378bc2088c3fb91d10611408634681e383c607943204fa180f209b48f64f3583aa0862785c43506ca0eb467e83e09db3039c151c35505453b4621c83650b0a0eb2694c27b032e466a692c1c903e1348632986a49a3f039c68ec19d01a1346620986989a2f0d541524d1581ce344e0cf80d09a233f2c1e38fe09a1f11441da4d0d888611ca685c355068e3e821d2c0f3031a018492e919b22a21adc8ef83a5041d335e2f18cd6900b20143f24d098ac2341e83486688abf15142af4d058c3633fe36387ec99f738a409d8e108e6b1cd426c4cf985ee1a0267bc0e901c2389a679c4d307b533c61e583c71e2133be3d787f899db020414580d099d70a3c10b4ce980b215b40ff4ce780b200da672c55119bf198c320470384da0a74381924899bb15dc2f785f10149336e13681cb047a08aa65fc1a1020204d23cec449197d0ca60d1828b06510ab63cf880f0f3a1f142fd85d10c421a8a152c2ad01760a923aed0cd0eb9336682e86a299af150c2ad4cd58f4e1eca669c7af101d33463568698999f03ec0af4ccd8bf61a92665c63b0ae1332633587ab0a45331e3e285d4998b11fc2484cc38986437a660c4530c2132fe1bb83b6997b156465dc7b70f9132e627f84ed0a4532de3f38798991f177464744dd8a0613722eac5db0ba932d623f8496861b0c741864cb38f321fa43218cb18bca1f6a657c637092d32b623f8cab8722125a654c6af0a7d329e27d86a2994b13ec27245d58bf61752651c7ab0a4132862a78036993f13fc26d4c9d8a9e153401b4c9b88fe138a64cc47f09c9325e915833a992b06d40d780d099271f143ef4c9185660c3a642c07b00ea3212647c07b00f2320a646c7e90f91322690e8666990b11842034c838a8a175a640c0630ee24654113919b001a082a63fc07d25d131e600e81f88f47162c3e187a298ef014c04f4c758dba34041b8842898e701540ff4c6d98e606346364c7398e63b440ca8f3498e7064c0c781971db131b60c8818f1e1508b61d4822d00e1080e0cf80e904051dbe03084a50ffe1dbc0944c6b81ae0fec02380ae98d331a47d683c91f4931a61de83c31f5131960d0810102bd318e2f9842698c302f405d860e98bf03ec0cc817702bd316e15380cf08e509660738259230931660cd83490385315e29d869898ab069c0974c5381d60a9a628c4c70a21313e2228516989b3134218843b2039313681b842f204131262638518988f11fc2744259a2be09641a94c45a4f206ea1bdc37b06f21902621c07904ee44d2536ca6d041531060298498987f42340df435386b60d4c34c4c3d88860eda61dc19d230930e68ef8208986f29b41044c3381d60aaa618c067034e0342616c031023530ae1a7869898530b248e44c27850e0a9a2c1c0670b05309606581ba98470a1491c4c1781ce11ca0a8c305031e0542112c285035608925f3c1ab182d07ce0e5822b17ce07ca3a1c1a700ce1d0a610c12f183f00cc8564bf388a62fca60ec4c72105305e149909c982b113c1da4c1386de304622790ac981b0acc1844c0b85920ca2604c2c121c61d6c19c4c0781c206ea388c0e10e21301633d85c2980713a428c4c01817602e41974bff8af617025fec36f21592fee16482f897f300d41cc4bf78ef21ba4367926500e2001c1d34bf5894a04a25f9c2930c2115f606d826d00f208fc01d857c97e31a642f781fa97df07641004beb8ec61a2a131c19d0375097e131869704bd1e262f187b088d31e24234479380a2038412d8185013918ae3c9862a86eb069c8e4437386ea0dcc3204be980a2097420f80a097cf1c543934be58ff22f8e3d7852097ab09bc59ec0d7008a091c5654b398f0e1fe2597c0f9025d1c7e33d85c08e2311d438f847285e3013c0c0871085d30ba431982f0962f46441d44b058e5249ec1934af780ee44da565c07522e902be03a80ae866f018c19b4ac980c6339a561c6511a19296603590a8804710d401146c180ca1b02403c3772155) (q (ReplayFast.packedGroup 6 0x424c1cc8dbb07e2346420f85f301be09bc6f78d41085a0114926c2471b63491c05743a1a11622348c080c700d2019c02e80290032009c6d88d6f1b42380470583b91bd247f46c781c90a6a490434c856921260e646e083f1083e17cc06f826f1a8e011412383a1248f04944374db1a11622348c08067077e0eec6b68e051bce127c29a8db0a48720143cc4db1818e00a400c802724821a642b49093073236fc20f85f310de36c46a25241804a006491dc1830235422e0358dcb1ba20efc6e74731819202dc84584728e271c4c398508b859e0b2c763888d211648ea91fc26f0392091c1d051eb816e00648f543a1815e02341d086d723be082a91dc0c9018a124423f8518a1170b2c1678ec7111a103420c908b2303032406291809b2b01a4137826d1b2944e60638027047608cc91a8d33047a34da845d139211548d611f82471b0546b6456829910dd44e6062913901921234601488d8192031c05b806b004e38246e98df5235a0efc1dd8e031c1a37ac8fe888d0d261a543578c33115a11cc6e1841b053209a4437488d80d637d470483bb1bd60efc70191ad00d2368c3e380c9018a02dc26088cf111a06ec0c1922d8d3248a620c84729d8f0b3c29c8ec6a43f011c11f80ae9d8f3b1c165921f2452380c1dc848f1bd548a629782cea44f4b240474dab885e01749138dab00f209d43bc86d30b86032405b8029003217bc2f8856b01420fa46c48d3f1bca090c1fc808ca44f031c01382330be2170a911c0c7016e0a9a910c0c90052340c114521f9d8e01ac167852f1be93b1e167806b1d8e0f1c1de85390a5e409a90cc0c9016e103c2394ec785963b1c1674e7f9cfe484290bc473235f17bc2e14ec7891e01ac76383c10a5e400a763c5390a5e403a75cc0c5016e01ac0de81c302d2060419a8bd51cd5356e31282c290af1f9c871888e907b01ac0348f79235e3dda293cf5f07963d721b4d029079640ba165c2cb059f149c42b42cb859601ac6aa82cf1d6a0f2c75b852f1d710b3e03582cb1aaa3ae40338e7722fe14ac09d8eb68597149c42b82cb07860f0416783690a5e3b021b4c0c9018a14ac1b3d0df0a310b3e76385391d850b2e6ad9217107a22bc2628d588027161413e919b232a0eb4009836906ce454416782cb0cce1afc3f252178a5e14cc907cd59077e355a906c4751aad149e28d8526a3cb0c4c08d4527907a479441e84630a4e032405b8475098a3802905c5450bba156a904c54b0ae51dde3bb87eea3ff170c2e0854b0aed3dd606380b70b8617c4153411f84de01748f68227023e0822732c0c5016e01a47ba8ddf037a0d540c0833502d23e9c5ea8e648a4f149c8fdc83d0989149e23191fb078647fc33687ef0f5e149a903cc350e31480e2a18558a3ff20f443251fd8ada31ca8fdc83d23ca118c06480b700d611d481251f988ea3b122d9d0e3058d16be2d9862f0b5d47d68bf91f19fa647be1de8fc8a3d7061c04e51858ada46128f4c5690d31479e32586a2a3cb12ec25788cea3c717643d851e18be6026c21451dd868e070a873c31d21cd476e062802521e947663f391d7a1c60b0284ed09d0cd9205e03a807b102e34ec20a8dcca3ab46dc6e5489188c622428e6c015000a08b28e2c0671ae5470603583a31bed46f61e38f0ca37701ac8dd83c1078e3aba8ddc06b1aaa0ee46a951b189da43e241ed1b11079047e091811f226546de1e083c71f8946c68d88856a207198417a9102a31701ac033918b1e3946d61e08e0ca363118c4244c09856230228d7c06b00d20efc1e58d9c916b231c16048af916a232425e88ae916b12cc25b88b4a35b01ac0338e091ae2127c6fa4ddf818a02dc0e1488d85ea22341a38dde907b03240628517107946ae10786ef0251460e09b8efc907b031405b80672306070c17a917f107a3c8a8d2c0c5016e3c060e183130379377e0338d71059a377a753cdd31e0204dc7534cd999b21ea28d0c60f0b6546762ff86a2a323464434c51998672464e3b18810a323006401385ef231b17cc100518b85ea20f28c4c0c7016e0aaa41ec853024e20f28c3c54b0b61461600c802703fd460e7f1917f819202dc23a517d84de0cda360c6c1041545ee0d0812ea2f307248bbc27d041545d60108029005e00d482a8494870f10b41f983db070e1d9e3b3877ca2e711441db516f819a02f40e146f3817a1bca8b5c41522d30dc41f344df89be43d28b3c1df042d36c611d823f046636c28b2c4d302ad458e0c680f302514566030819523d9455e07081790139454e1bf8640a29f03f400f811aa29b02dc05a837100ae00da8a5c275041d44ee1cb80550aed44e60bf8ccea26f1ef4399403980ce00e289ac069043200b4068512f8fce1ed42ac51278bda100a88cc5e9223142ce35790b2a23b19842de867ca23715142ac5119870a156288bc47f0a6614e42728c5f21bd102e2f680870fbe1e142054cbd8bc617ec2a28cbd0ba1157e2fd855f0a8a1ecc3de85d0a22717e42a485d0a2230c542f9809b04c9443e02980a483b7191c0ed510d8f6e1f4a885c65f22071ab433f42c5821a0b12536ca6d00e143f626186809c8b091c72250f188be1862863c2750ef142f66778522a16b4174352509d8fce438c9084f49858639fe39d87f10ccd39c627b84f1117d39be2f886989c9f01f4040826504be17c484e4e3f8ab6) (ReplayFast.packedGroup 6 0x42aa372c2cf03fa123c28482cb00ce352c25288b9019202dc239845f1aad07f6167848f059e1b943ab81fd0a723b120fec2cb0a120b3c1cf86e50eae1ddc2528381095a19ec0fe83cf0eea1fb4103c66d119d07f6167839f0cf60b2c28486e50eae1ddc2528195087601a43a981fd18d2106c20a8e911d363af403d8365040d31a629c8e2683fb10ec1f88777032a19ec3a9853903fa3a6a3a9c75318551dde03385391cf11d5e37285090596019c3ab84a522fe39e23abc6e50ea60b2c284843b073e0b3c03480670eae1ddc8bf8e791d2206546348e27082a107c75e836511923a6c03d820784de036c02e919b00da465408f83ad0022081c8a84c698ea645fc33d83f103fa3a6c615cf751193462441ec357185507f606a803b00d23a4402e8019004e09bc91f80af1d1608ec2b681fc8eef032405b91f88eaf032405b920c8dcb0e4428483c1073e357460282ce8a130e7c16782cb00d6149c3bb8eb508c601ac6aa8ebb119219ec0338e77032a10c406e80691d1e0174284883d2336477c2e1856d1d12072410482c9059a0bec1a38eaa8a13131c0358d551d76232433d80671cee065421880dd0ef613ec06280b700ba31a48cd86e923be1d5c28484c5091214ec27184e50dca3464645c35102f606ea372c06b1d76019c73b80691d1e00a400c86e5024e3a24635c1c9041131a605b806b003201d403d80771c463acc7408179082a027a464c06900d63a3c137827b1d323aac1a29188907b0324035807500f6388c8b58eb28eef123c16747318bfe1622388c7770799139e27384d311890e7e1cf8527859e147e06480b725450e7e167806b091e0d3e6a78ea107823a8a167c2cb09f601a40338027059e1c44398834f073e147c21d85310a4e37047008d6f1b42037c13783b9094a37a440c91fd22b2363c11381c904120b241668ddd107a491c29f483d818a02dc8ee45278a3e14c427d849b0a4e22ba28fc06b09f6019c6f88df31ad637dc28f849d1192149e29f86770982233a1cfc06b00ce0e7c29383cb245a3c5a293c06b06d220f427d8067004e40947d68f19078e0374218826f032a40048fe8527007e3ae406280b700d6017429f86af037605a40c08e6b00ea091c979439f80d2019c013843b07420ef41e183c1201a3df47908fb323fa065425280db1ec6206403681c922fa0e7c08f471180ce348c001917f0e220ef41e18c691cf63c44446923a98d30b2c8f2871185960b3c691920f22fe032405b806b00d2019c3888f791d1e3b941e4849d24823dcc6358f7a8e23348c8bf800300d6019c3888f191cee0f249208e6d1e191c4616582cf1a46483c8bf80c9016e01ac3888e9918d23eb4920849d1f6231ae64584728e230b2c0ca8d2322fe000c06480c7016e01ac02e802704de04ec75b9241211a22348008711243211cc6318e6b203e10dc1198c6b047e3e4292dc66921ca0b0a923c0c7018a1abc198520f9a4601ac1658067241e3f548f28efea41f01ac1658067078648b477d4d2380d6483c691812d1b9637441dd8dc9111a45fc91dc025003248ec8464d23a2fe483c16782cb0192031c05b806b00ce00640139241248e1e946e08df31ade1294239925b0be610748d6886f0466348c6a3525b8f4a4232923d2470595494606480c70052340c926d12b00e5491e0358067244235ac916c49d10a5488624d88529a471c6c91a4c8b88ae032406380c5004e22348fe841b04d221bc91086991a46322c1f752218cee1abc46788ad20a633fc3cc520f859601ac0338d5523ca352a845c6af06a21a621a7c06b069e422c75b83cb1d69422e1e183c11d810d3e035920f1aa90b3e167908b0e620d3c8c451e5894a214a845c69724423b1e063835318650b3e91080c9016e01ac16787311d8e372c6e883bb1b9239b423a4ec78e62488406480b700d6019c23a8ec71faa04ec77d4ec78e620ef41e18fcb1cdb2234846473180d6422c39883c3182f0f047f047319faa14f61e58fd28a630e8470583bf1c090b3e16582cf06ae4622167c4fb059d0e861e183c1207d0b3e91086990192031c06280b706aa070c29f8c170be60aa2165c0c705960b3c76383a10a7a0f041e18e6d0a62424c7f04531877a0f0c2988003018e02dc01280190e62223434c91a723ca0aa2398c0c9018e02dc7e58c330e6211ca736c2cb059e3b1c1d0853d248239b2914c1cd066d469e0128019062a046a8c0c5eb03da0b1c46385609cdb14c473683c3077a000c34c888d0a664052736c3c3077a0f04001806900ce01740148019004e40fc7be900d1e423ecc34c91fd01b615a47b18399007e0fc42f9841f1cda091c923923e8a7b0b2c1678ec7074214c403580670a7a46041e5813b1e2d460641e806b06d2000c063806700ba00a400c80271faa3c6481283c701ba40048fe8f5f248200fc34c856921260e647d683f11a3217cc20f826f203e39ac216924c9bdf09d48d3453d87420b3c1658ec70a6614f2446c0c9016e48a2398c34f20ca0a9a29ec5310006032405b806b205a0f241e59003204e490491645318a620f041e185350a7a40f2298c53100d604ec398453180d6019c78c8f1b079614c478b47318a6a40b21d0cec7059e0b2c035888d23021cc484583a11be620f46f88df7078a378c29a806b004e47f46c580671ad637c4063805d0052006492086990ad2)))) (q (q (ReplayFast.packedGroup 6 0x22c0ca866d0da61fc43bc876304de09ec19e4c4d803200a400981371baa15b41cc8027231a04b46258019004e42cc1004c4b80d2004c09b8d99025a019c8d28c4b0d312fa60348013026e366409680c5016e019c5f4404b80d2004c09b8d99025a031405b80670086012c0248d3b1b92361c5f4c7930e4a2fa434c8dcf0a76070c625c34d05d2371c16688908e4b032405b8724915f223476341fd881a11ca078c1fd0026019c03580f10e2b04dc77d40f181e2004c0fe81370e291d4e86f907e8e2b01ac033813d1e3103c63a9801303fa1adc01e806b0ef6019c28f88af0cf6461409b806f1e2e3bc476f8c4b1e0e1c5471c8d0b18d205e40788ed28e2b019c0358069026e3b9401e80b700ba01d41238bfb02d2044c3718d251e361c542188d2897f707241378b3d189a0cd436b91df17f60822634c06700d601a4772826f0ef6147c78b805d1a1605e46348ed322aa01dc0c7845907d5342e06280b7003206ec0de809d013e107c8594c6980ce01ac0348ee504de1dec06480c700ba009c0b481791da601dc0c7815102a63bac263916b04663c5411d8253085a445419a860c9897019c03580691dca1dec8c28edf039209bc33d80c5016e00a400c8347189606ec164816904121c648dc8c4d1c7218342b48c57883e0e62626c2470111312e1a382fa915f04dc03580671e391d4e0fe80130ea604dc4574bff85320cfa457c06b00ce46f478b4753821a147c24c46d5a00a0f1c81446b786aa4622306c0c5016e377c0dd853b0547061434c41fd80d6004c6e581fd05450aa603c81cd0d6d0a8e03582a31be6019c6b580ef0c1a0aa48bf8df08553377c03580671ad60d1c6ec819300d236741aa8dbb04de0b3415480df08b245440a580751af205e46a0460d80d60a8c6f980671ad6130c07782a9036e0bfa154c06900d636740338d6b018a02dc37181bb037a37d41aa83470a7206546dd8dd91be209bc06f82cd086220648a842a380d6019c09c8d6a83fb004c03580671ad607f46f9849d1bea043406480c506cd07f603586d51be207f40338d6b1b961dec0148019024e049429d852f1bea130c3a98699054617cc2f883990b860bc2151c43100d201ac6ce80c7016e0a8c306826f04f636ec68582a88c1b2ffc034806b1b3a031c02e80272336477c457860c97ff031c035802700f21832151c0c7016e01ac06f82a31b7522be0e68275041e15ec2e091c08fc7431c36947778d321d4e1a882fe8dcb18c424946d583fa01ac0338d6b0a6614e46fa849d1be50b2e2b882518c76125a0fec06b1b9601ac06280b7115e37cc262867b2316070a009c0c9016e094423a81fd002601ac1658dcb1b920ee46e742cb802607f416582f180d637dc167cded07723812165c2cf04a21b5212ccd45077234fa128c1fd00260b3c16580c7018a01ac033805d004e09443bb82f10ef6378c6b58d550a721d4c0ca8df104b210c46a0804701b210048498dbb04de02bc11d823f0c1b08cc6d642f1818a019c30682f11aa635a40ca85390ea6379c12c84c31bda34fc06c8dab008a36242b585c285e314e41b083b90c1a10ec06480c7018a01743728757032a12943a982591a8a424c6df82f124ca0eb42bd85850c22381a178c07504de035c374425984b2457c12982f08eef07f400982cf00d6372c6e483b90a72373a284c26f0a111d5e0338d69077235b2372d1bb1aad183627d80c9018a019c01480250d0e1d5468190f7094a1f8c46245278cda33fc30c450984ea369a128c1fd00260b3c165806b00d2019c3b68d9d1b3235846a68d9b094a0ee46cf8da50a6e19ec1288697234e149c8f5922310de44e46cb425180d21db430641fd859e01ac03481fd0a120f1c1288f6b1eee3dec29c86d48c1b183434c4251859e094429c917f04a3094428483c703fa000c00982cf00d63f4c75a90290a4e1b923a9d24118ad1b9633d91fe8a4f19ec01382ff0fc242cc26242518a120f1c0fe82cf00d6009c37287770a4e07340e482510eae3e3c3a98f5c84a3031c03580271f263d8412882328eef01ac75a8ebb0eaf19ec30646e58a120f1c00982cf00d6147c8f845278a120f1c0fe82cf00d6149c28f90288a4f0b3c28483c703fa0b2c27d80c900d6019c014867b1eea183478b8fab032a036c29388130b8615ec8be85ef086e0fa4626460d819202dc90b457d848e0232293c0c9018e031405b806b0052006401385b90bde17c423983e90c1a08cc050901d20563e3c2be8e688a1307f40018013059e0b2c03580671f8a3abc78681950a4e3ffc06e8431200a19ec28492410a761a643ab806b00d23dcc7ba8fa504de1b945ff820a8eaf01ac0348f73004e07340e48f8d1eae1d4e12887e08dcb01ac0348f7304de01748ef822723363e8403a8f8d1cc6094c8af457d8b9a15f2284c06b0daa40121cfc54b0ae107f61e083bd0596004c03381fd23ca3c3a0fec1fd0a720b3a0fec1fd07820ef400180130a120e7c06280b722fe39947ac924103860d648c8450980d647d21cfd17f1d6107f600983bd0782032405b806703fa11cc78741fda3ca0b2a009c2cf019202dc28481fd091e004c1cf83c11d8a14e4238439f891e3572009c2cf073e19ec0fe848f0596142421d84ad019202dc034806700ba1b941e084731cf23a446258195094a22e440c88cf0cda01bc2f287ed0026) (q (ReplayFast.packedGroup 6 0x48846b8401380ce009c3aa804b01e2031405b80690052006400981230192358428f88ad1bbe06f4063833506aa05a48e28d63230a357c34c8bd50ad2315c69740c980ce1d5406480b7005200641e0820708e2031c7928399115a47a2103c0c9016e11d410380670eaa031c20f88c8840f032405b84750782019c3aa80c5016e01a40638ee71e4a38ec8c28ddf037a19ec6158ee1066a05a45ea8ef282474694009c539004e004c02591c50cf612b443288530c9e199c3f786c90281004e0788027018e019c0258013007a0f04792867b00ce01a477380290032461429d8ee103921adc77980db04de048c2b483990b720fc420f857b1c76082c919857c8247036c03380691dce1d5406280b70d320d440dd860d02d22fec71d40c780ce1d5c1de83c11e1d009e0098137004e0cf4009804b01e2043409180c724a2125c23f85390a5e0aa41dc8deb094a081c46283b9019202dc014801911720f9c6f283f909a609646bb82cf82f2027a154c52f0192031401480251c06379c25288c5040e22e41f38dfb09a60fec6bd825902f20582103c2f1235e14ec34c842906a21832091c4c5018f19ec28f82ce804f004c09b804b24a2031c19e851f0cf6009c1c084ad01e20f3c3ba87ed024614bc70184a5040d048e28f91851b1a01a46cf867b018a02dc0148019115a46946ef81bd0d3230ac19a81690ad236fc5ea8399083e3512063c027067a004c09b80c6823f139468040c78a3e381202ec5e30c31010e36686a2804f03c421783c1067a012c0138043016e00a400c92511bbe4694456805d07321a642b485f10142352202ec34706aa49440348699083e104c2f78d351a9234e469e8d430cf616e406f826f03260b3403d857b1591010e01380f107820cf4025801324a214ec021805d1a92342c20f81b70c19017633d918500ba15a42e1405d8cf6494421780c5016e01a434c886f06a206ec306831502f634d46998d3905f644e469880490392037c13782c9102a0e92021c33d0a5e14ec02580f10782004c01480190732130c02e8d49230a010c0248d3280bb494405b80191a1602840db85f10c19010e19e8029003212241cc804b24a203c421783c100d246142b4887d0d32138c437835123b618346988d431a6a34cc69c8077031a0d940e480df023d009e078833d002603bc02580431052048c26180290032494429d852f004e0e6402e85690eed01761e08dff236a0fe425288b8804f14bc06c808500ea10bc1e08457018e01a402e802707e210942f982330a1236946ff8db5236a0d9413a82a9032a4972284c075018e01a402e9185212615bc6cb8dc31b7a369c284819506ca1d4a2b7c05d1b2a48d46d841238052006401392511bbe469445683550d3215bc1cc83f10be61c6c60280d9078201a402e8da51b8a048c6c9456f81b20f04034805d0ad215bc6d28dff1b8a364c1fc81229053012c06480291a0620a444891a511931a64456c3591bbd2246064802908260fa2414c01301e2012c19e80d900860f0407780c90052130c448852f236a129441483e891230cf400980f10096130c01480c91a06122406c8043078203bc034805d230a14ec297887d07e2104c414886f094a370c6d181231b2121f601480c91a06031405b801907320f9c2b484e519161a62437c83d05fd048e0e4826f0afa48fc36b8123187120a601480c91a060fc406280b70a7614bc68c8351037605a40bd808b05f61b5c164916d22c604a40ca8d7e903333bc29448178a5631423f1c5370d311d4e154925c8a6b492489f8fa0867b004c09b80130272004c19e84e7821a126219ec01300d2368402580f1021a031405b833d1c02139c0e183471bba0b34034806709262244298c6310c7e0bca273c0f100260434025833d01920314273835906ce14fa273c0f100260434025833d1c0210bc29880691b42031c06280b700ba00a400c81bb02d2139c29a8693212615a46e08493073209bc06f907b07e2107c8d68d47024a01d402191a28a6b03c4700842f0a62303c0348da10f4a004c077804b0d32232433b85351b82382413780df032a129440c88cf0c2e4544166906089cf05a421780691b4203bc06380c500ba009c0c2817b062a351c6be823300ea010c06c818d1b6609d40e68c43074a302c6ee433d8f4a031405b8753111a37f48bf8533211a382484584a5037605ec2738d7c8097004c025833d026e04e46e8433d809603c40338d6507863bfa025c01301e2019c0258d650782147c8c1404b802603c409b833d009612946e9852f23f50cf60788dc90772147c6e7404b8096004c09b812d01e2031405b851f1b9e10bc6ea833d1b0e20a46ef81bb0a7614bc6e9819510de0fc440b87e30d3215a426185c28fc705a40348d99018e01740138185062a34ec11980d901161f8c6d4486f8a5e14ec09680c9018e00a400c8027073212242b488b90d3206140bd83151a761394437823307f20f9c1218dae905301a400981371b32147c6e7833d1b0e07246ea804b0052006441488ad073215a46254829802606dc414811310f922b6009813707e2205c07780f1018a02dc02e81bd02d2312c20f84131a76373406c808b06ca03da19ec013026e2fa469d8075009601a46cc84ad01e2031405b805d005200642178dd501b215b41cc83f1189a377c0dd852f098605a46e988ad119e) (ReplayFast.packedGroup 6 0x3c362f38a329e0f17fc8604d2988f218a46944efb8c62122433e4ef3a3321a92775c44708e93b9e28191e69dcb34143cc4ee18bfe186276fc5b10b5a3b4e22890ac8087140425880429a5334a424b4af395e613bc5704ec783d2470a75cc1d903f13ace25d8890991319446444eaf8eb60cfa755c113058d3a6e28090ec9d330e8c3984e9183da3a263258e888f3713d4279894a8f1f438c3c747918f361e448654e8f86e20fb252ac5e50bce2952745c7910f3529ae2f385e314d53a263cc906b0fce189c8eb4e81809e027273cc10d095a31343364e77896212ec5c14e6d83da25ea734c6630aa61902732c1ed1305398e28184ff178d2f3e7318bcf09e2258a731c4ed09ea257a71fca9509de2a8a71cc63b0c6238e271dc1ed12f138e610985b49c0f41a43334dfd870a341a6fdc3711bcb015c1cc4ddf8a923622556ce3f058d244655684f51221370e6e1894d09e6258a6e1c4f709ea2eca6dec4f711f136c654b84f7121d36be23f8dad80b236ae02a84969a43181488991231a411b1636286688f5b1eb43364d078bba341c88d4da98bd61ec24b8c1ed12e1354e6a986669b47429488d4da1842e16d26cec73b1b39367e30286530d45367631282c09b37038404e4d97856203c41604d958a021a8a6c4c3a3096a36243334d918f4e1f926c4c7ed0f8616226bfc5430c9a41aa607c5490c0a303a650c5790ae60e5465048c7918e0b1a6adcd5b20ad35f632686689af70ac41604d7986fa454a528c5dd14a135de22680d09ae335c42f585e914a935c653585ed176929462f085df14a135b622685b49ad3115c29f4c898c8e32226b1c501217935861bb844907d1357e2a285dd214a156a6adc2b123b1355620684410922120423f8d009aa71f9c335904e9a9b110423a4d4b8cbe16d26a4d21105860ac455f4939829224e26a3d0e50cd9351666985209a87340422084288ea7020c01b811b0ea5350625f84c1172134fe1888cd09a7b03ec08d4ab18c8619145584bc5897612d45e24bd5863e2f5269ad1ff0af12236327888c9a6300c40198239019e3402651c66b194534be0a28c909a5304341614d258d561a62691d2570ccd320e2ee8c829a3f195c18f86a49a230dfc6804d0b863a1e648678c0c99df48448728798996f11341468cb683cb07940eb8572996f08e401a8d008afb19342be87ca993f31a4557caaf1015292e2ff8a4a992703a423a4c8b8f5e14a2643d1d90cd932163d887db0fce43346ad866898fb16dc2a58c56873f16dc1cf4c7ba24231c63e8861898df118c30c4c698ca6467262cc4ad21b9315e32f85aa989b16cc3f34c4b9a223742621c7970f5130ee01081fe9857032c0e141e1992207845594805900a199a607c3a30b11302e2fd8042980b42b42da4bfb87463ada5f4c5fb1495215e42b905697ab325c82b4b99872a2b2e0fb8576955f1fa43cc4a658bfe3482467c19901a123263d88cb6918b192c41148b985020aaa45bcc8d0ba922be05d80b9047200c40af48ad8bc62f72448d21d0cd922362588c889103178c2ed8aae881713dc205487d81ae2b2a398c6530e61157e2ee855e870f0d8c1c3485591022152437c0631a511dbe0ca876e8047037401141c181ce0702238c45708e121960738c5890bb06448b242ad8bb60ab2429c0eb1a1920d61428d1e89bb11ec26e483389da327a414c5e5190920560708c3a900710d4401480184f220023ffc0650ffd1fce32190608247069409147d7820245ea3e5c5db22251e0e06a87f28813000c3e541a380ee1a1c03d8c7d217631ec03c8c7124b231bc9718c870c6a18b420441658d0e0594019912d019a34040d18072879f06941e7477789da13cc45e47578dba0fa423f875386e2125a38dc5850a291b5603b80791921136e229828d01a110262c285b510b9092641c82490da9101e230852084931c6c27d82490c8e176403b807b00ea1f7c3fb87850f2e321420484db11c20e0446d840719891b5641c82490c8e176403d80750ea61f7c36a871b11c21a4c22b84070a7d1d4e2ec8249190a1e1432385d90fbd101e256871b04921764261807b00ea22dc472845f080e19b43f487828e5b0434163471b80f601e438d85d48e4b075410b471b8bb2191c64946d58f0a101a124c6470bb201ec03c82490bde230c64985d48493092432385d911c6324c03d80790ba9092612488350be6213a124c5d900f201d40f682490e5a191c34546cd892218c434046c18bf6186235bc28304391836018801d03fd07061aa81c08c17075410d46098bc615622becc8d0ccd15be31e85b08a77187c67f866c8a3f036c28ad1cd0d8114260e6914a89bf176c2f285e31769051e281814688e30f0436a44058bfe17ec5cc43a18cc6152c2d5436986d238143eb8e0a86d30e841b443cf8212137a1d2c1a5199d0cf606c8433015d0bee27890e885e319041b982a98aa600da021c64b008509662cb9172840f077453241238896138428a40f191ce23ec0f688e881931824067860a818f0a0c10c40c580a60272025c5e90ab100a63268543225e19a2013c4f3080900662c291768027019c0788027002600641e183c11e4245fc009802701e2012c00c83c300ce0f0479083bd1e2222343aa908b1e4e22bc77a87251c7a031405b908d230a3b8c12381bb062a20ca00cc0671ade0efc6b6917f0a66))) (q (ReplayFast.packedGroup 6 0x415424851998862065c8cc52c58f862032961c45f1dc11c463888666a493178c2fd928c960b13c43d848c98c8613dc46441d1860207445829248a57f037c2189114a51b15143dc87c5251a156a448c64309ee224263dcc7b0ba14aee02c8e488a3f09bc28f52b98bb617944f8515d833201fc074915ca56f06640af52b582f206640af802518fd4ace2f982a4823b017c08e52b183be086a41bc08100fa097c41b52af8b3e144a956c081051203421a6c43506ca0e9a1a1c34d06861a625fac19517e94a5694a875aa557036c03852a9821a32d239fc6550e7e4812953d1931f4d4a9627987b0a53b10f40e48b16a52f04342628492a52b1d1494952538292494a949c2b306154a4615986bea51f438c1598d290d7d4a366bc81e904420982945c66324da4a2631e82f2a50f17c41288576a50b026c63151b58bba46d26bcc5dd1af12e662f98b98a237177488d521b8bde486a414c4f3105120561a38814a03317c480c4ab18c8e2ac258bc585162e00626d4c6451b514a062908cd30d4d1c2e27787da85f70bec3859210992f325c3344f4982263d2293fc2871a291d763ae8fa69dff176c2f28bbc9d4b3a946e881371dfd49f61348267053e08e293dc4ff21b149e618e8ef2a4ef01f404184269efb18c4319810a9c7f3df471f52738a9a0e3c2b852718c7a18bc17648b18972130445845a58b4a1902936c6630b61498e279888ca4af11fc24190f4a26f0fb403950198a9e07d42b941e583ca08e27f8c0bb18553e160cc90f497cb14045f24f8389e626327c0c99107aa26327bdcf7b14d13d0e89b85d290630fbc41887509e830acc9314f3f872210a2651c4ed194539461c78481092d303611e8c0c9803067460081c29c8f40647f84e459f02391479f485590aa3e0c72382471e81392604192569c8339047c28e5104863d32720ce41047a091c7244e419c8208fc7a15263863a0c2a930c3ef00e6489c3b45019a02a1a8480c51cd82ba473292fc281046920c684f8831047e023a63cc03118f1495e1b88036a4a30fb42a683710aed491e1458238a44f427c91352418b9a08aa91fcd0300e548ee24b86310c7e120c82a81d518ab0bbc62a82ea9f5711fc7c644d18e8a1f74268830a82b305640cd810a9f4f0c7419d4dbf9b7e3e9c1de8faaa46b3efc7f386a11fd548ce243815d23f648b686784e8a3f7138c27283e902ba429a0adc15b09c93ab68fd8eaca3e3198c90e8640959b47c456651eba3d626224cfc31d1569212642492ab133d3dde25f8f76a4470bbc910c1050c81487615c82bb006d26ce6b984a51bed212618f83211365004e0098848962713cc90e4acd96260c84566521d88ba14a290cc4fb09c5485e23d850321c1483e82a8037022e124a906c09b084947f631f82eaa3f747ec784504988be41228fdc1371bb947e628084ff13e947d615e8372a3e30c7c18e8ac4a3d72acc4d951e581fa03fc32051a58c9646928eec2bb05d5476e0ce832ea1a721643cc4d1fa1a6347a8ecc31d14c9473624384e4950b2a14543505785fe415a604c31b18114716231846116e5470e2fd90c0955b07b4556507b863e41ea522c4b9098229125c6cb7909de2e328e0c5c31fd146f62818f0e950b140c54245d78442175a8ddcf9b1fc2185c7f551b989020e2c24845d787a2175a8dac5450ba1432628190c8a35f198c2d651ad8bf6341433650c988f64322638c7b518e135a627d8d68a297452c3fb51a785323bca8d2c6550cae2bc2352d1930d491cd632a850308f61cd435151a388da11ac068488d8c862232523c4c1148d0aa62a882a8a33b0e2c24b4aaf955e3c3a402c64b1009466613880df2229357e2fd8d5ea323037c381518d8eca1b4a6afc5eb0c8a1ec43fb8d5f0fa21ef430d823d1af114d61368534a31706cc06850b5873616aa3c7d0b50f9d12a6161878f0951461632a847b0a061cd4353518393d613bc50046238c46418a8bfc4611031336632a85fb19b2148a869d0d31af535e62a285d294d717ec2e948b58bb629aa420c1ed116a2102282c5050c3d1d7e14c905306731d7c19c475d8eba0b0a37bd0e30ded35c62268d791a0129465288d708f2311ec27e879124a5100e22f8402a2f70a448b350618c9e41823afc6c70ebd413e08281309d173a2c8275177853227328b5c44b0db945962fd8ee4a2a70f441c08420a2971e5c26c51398a0231a2897d08b225b014c0c450cb88f613f48654fa19f4213a2891c2990c351e9e3d387cea1db25ec14c89cea1d317ec32b86a2a1cb1ec496750cf88960fa2863cee119fe43aa855c291042d429615887368e4f072c35d8727249142462a58574a117062407080a099bf152c66f43958bde008404b83951a8517162e28326a0f717ec3f9506980fa020c05a80c3212141862a485f91b11415e09782e8a03f11842318a88a03b045c24b4fb38a9217e42e94fa18896145a7c9c50109fe2a727c8c4bf09722a7a7c7c64311213e3626284909efb13cc2768a929ef712cc52f4f1f824e3c7a7bcc0b5017e070a7bbc4b909822dfa203c4f3080d1cde32387369eeb062407081c29ee713cc2768ade9a87350c2134f6181ca11d27acc46109e62f927abc3911e370dc41f44ca389fa328c8274f178a0219542fd86a29e2b12f440c4be38ff214042578be29e1f17ec8f346838b6e1a0a52ac5db14a9) (q (ReplayFast.packedGroup 6 0x389c46c8e228e5301dc13f80ed0e5246a48aa925d02ae10f421c84c71c4642ec71245a5a6ae16922d4c5a30b5219029ccc14b23914dd601882188b4b00c410b427fa74e09ac0188217274e1694717827f273116969d3826b00624dd22d0c5a10b494ea628c8e2aa74f385c13a8e1904d64e96018823885bb065c0c582dd1c3d4da60ca819126d14e8e0978e10a74300d41d9539f857238e4734516384fa12942c29162a72b10cc13f919aa6cf387c9a6c1931c22063c9b3530f829604ba629c28118a51fae70b857b1c3a424c68b8281047638643f5930f0b9a3884975d2eb1c49308e9a681971c3e4d84611534d8782037421e806504f201e43bc86cf269a4e542c28e1720b6385401f8070a72b01e413c843d01ba0f0421f534d81ba0f042bd843ea48309e4920508f8af6423c70b82830d6e0aac1538311269a17c42dd82f51c39423e2bd85851c5e114c847538b844e1422941c7d51c45052e6968e2d0296388c9c58e2f0b2e387438f939481bb0374696414ba7424e7c713842f2506385c0cc819f033a34b47098e2b1c3e0374252814aa73f4e7c69653a1833638429cfc0cd01724a8c9ca4c538496314a9cec1e304714e6e06d8d2ca7330b6c70f53978b3e0862941d2831c5e4e2c6965375a6ea0862941d2831c594e2e9c59395833633ea9c9c6a11c554e465fe90ad271f0de424b538ba71638729c6c43d08724d44711538b819a02e406590931c36185c9518e26a7134b5c03c8e18a70f092c15353858592085a9c1c0dd023946ae0738582841f083c71382911c5e033c06586a11c5614cc28b420f8506386c148935e8023064c03082cd0016466c8a891df0022083a005c00b001a46aa9c0c26b05060a1470b8e1f039a0b348b1c20f0dde458a9bfc25f047a25ca9bece1105cf0b9c70f5221820648829bdc1cb04ea082a9bccbf31c5d4dde25281348f9b0b6c3e693758b3238b29b9c3c10786389c2958e28a6e301e413b919aa6df33dc217842d0866388c7128e2f26a61e72673c37319cd4db60c9936b9c3a0b7c70853699c224d9e3eb8e12a69f06540c8934f1c214d9630b8e1aa6c733dc6969359007e4d6a9b0c3451c3904d609a8e10a6bf185c717535d8c2e389a9adc0dd00e14d661e08d2ca6af0b7c70e42db85b63872914c07924514d5606f827d07821c6a536c001001a29b29a9c5971c594d463ea8e24a69f32fc709418b831647222cac58506c210f41d6458f8b2a163a76ec5f123fd38d671a8de90782403271ac3b9077a3802718ce31048608f471a4e319c6208fc76e4ebda69e3af41fd8e26a69f10041f98e24a69b41b482d8266a6970c849405349820e057a4cfc31f133d25c64c4897113a145fe1e083b91bd92356279917e90ab0c7442a48c18bde0e4493b48bf91aa230427688be91ab13bc27988d4a68f01f404086930d2a099a743c243047e3a1a9a2c5f320f13cbe0a48f2e90fb18cc31e85aa807700ec43e475d85661d729a1c0c3017e311c2618510a68317c48594d398bde41a269bc07d010234ce69b93411a6608f469c5341847e090c6c2533f818603043078c7c90ab01f40408854a1f3183c2d7456f8c6615ba6d3c32121f1360e06180bf0a2d34de69b8d83048e369a892c0c1017e449299ec2ab04bd32862f78ca0989b31343cc533b806a00cc15e53398bde15c2128c39104a2486a99bc5df09ee1ec299ac033090a4cce27492e109c5381e703911a8a1710a4212838107a232f21f1c3e30a16138a565c5f1072e2b2a998c54f03ea486a352c31d0d4a3e9a088c2b502220b0a94ac4f50f61475e94a8fa68c4f178c30d455d8f6a475c313855ca65f17a4744506f8ca241bc6bd4e6d9cda282a684c5e31a114cb631382c0a657178c74452f98822039497c5109a2121562994c41b18ed368e2ee8da2992f194464b45c584f60b342e2820c861f0acc111830ea51b0a549464d47821a351a911c2eb05de069c911812e9a8f48442568d469ebb13a41d284e285c719042da81df05c536366c683c31eb92fe600f8bf885c70a3c1718216a64f013c01b811701494c962a593238bde0e442b853218be215ca93fc391092135ae229927e8e27017c03080651ad507c606d826d039600fc11e829d0e2607c298fc6870d311d9e32784fd217d0e261b183dd0ece0e2298ed23f06e201ca98dc05709214c6619082b7061120ae23d882aa62f17bc2bc531581f603fc27251fd8c6247f238dc43d0e354c4e14682388f2f110c1da462389fe41743cb86230d454c46074853ea61f0eec1b081cd087a2c5a986ca171cca266a10ec21d04320b840ef530b805e0e62984c23904bd4c168f2811aa607076463953018a0e034297fc1e3046545a62259168a5fb3b2c2528ebaa5d710349754161898e058297cc44108e54bde16c82e125eb164c32052f3873200cc08d52f182ca02c2976c0b9019a11ca975c4411e354ba61e884e2a5cf057c96cc01d25b14b9615b830aa5c306940af52df8352472296ec9ef010e25fa96dc059006e0e3c9654703839608f438152d980660e628fac035006647d223bc54b08ed4b5e0ee8289042d4b560cd8f74801f003c00a833686ff0dfc27484e50aea4b461b890cea59f0a4410e52cd852a187a965c05904014b2632686050d450dfe31d84e509d20dfc8674e918bce3a42025c45f070a1864886804aa58f) (ReplayFast.packedGroup 6 0x31c2178cf6818f054470f80151c360b6c0a592ef00ee031c70b81011c22063400a8e1b27360cb42bd827f1591054600a8e1b018e385c0808e11059a054200ac0151c5e0094015814b050e4d5c3768433802a38bc0808e11031a01dc1f58e2300c209fc215844d08a6111c3748e251c56389c93286e0865b005471781011c22063403b83eb1c46018413f8e1b273610cc3749265065a113422984471c4a38ac71386e186ca12949ac83a6865b052c00a8e2f1c360b6c0158025065910ce70d82db002a38bc012802b029610ac196c6f301a10c1e5f98e2a82a30b6c9cd8031060e0544394430787d6388c012802b029610ac2178cf701a10b6e9cd80151c5e031c70b81011c2206341f58e2304fe03b40a580cf05260a3470f8e19059a0c14183815102ae10ec26393a8802b031c70b81011c2206341f58e2304fe161421e801505b6386c9cd832d059a307c70f42db802a033c1f58e23018e385c2c281011c220634076814b05020a1470c8e1f039a4e0418282cd22c6127c400832d1c5638a438c80dd228a389c40b8156802b0fac71180c71c2e16140808e1102960b6c00a939b043e386c198c2cd1c3e00661988e1c802b0fac711843d018e385c2c281011c22063403b806104fe47b4374822724ca0cb400c8015024e0eb2196c3eb1c4610f40808e11031a09fc03b80c71c2e161456442db87d6388c21e80c71c2e16140808e11031a01dc13f82c91592087e1f58e230202384407680250056052c06980dd01a2389c22284411c561dbc71240c780620b6c10f939b018e386a10fc14505b6087c018843305120a3c70c8e1f065a0542219c2db26e9087e1f58e23020200940158031029610ac21e843b1c5e38ac148821f01a20aec08584870a0d0b6e0188433051e0b6c10b4433820205147be8031086603749cd8e271c362ae41418c33057648f2219ce1f1c5a1664717843307d6388c21e81510b93496470c415187d6388c0808e1100ee0634076827f22a2127c71484a51c5601848f685c924ba45140a88ac102d20cd4370443387d6388c717843d020238440c6807700c209fc07680330062052c16484331c364e6c10b92d724ba033c70c9145060a055c2638d011c4a21749d44743820e04242d443eb8202384401983eb032a304471543eb820238443a18bc11c2e38741668e1f14b21fac2bd82c904fe052c60f83eb1c360cc61a2833087d700cc7698e2f0066185c1f54c1f850a0a2c70d8e19273648a25e0c7eb0b3e38b252cc033085642b23face1f19da3862112c1011c220094015814b044a03ac70f92fb059a385a3f5c03307651d0e01983b3183e113c71581011c2210ac0ca84431c4e037413f84491c4a01ec03091ed044e15ec716859f041a385a38ed2af1c59171e2e380708ddf4aac2e3c00504111696377850888670a0c0189384865b0b2410d43078e02477c0e682cd0411040601984331c5e16948b98307086638bc1488e1702020a3470c825705924e62080c307086638bc1488e1700c6040470982931c3e0a3470c8305050e386c9cd832d019e01dc13f80ed00661c648ef91452756466a2d2c4331c5e04140818c1b275910ce19683070202384c03b8105020609fc60d84331c360a0c2d285c71c3a38b438e85911c451c7670b8063029610f492e80dd1c4e0d543f591cf1c51171e2d28719060e10cc70d82831c2e0a0470c81cd0b8e006471145c7860e033c01983b68b4b040470983070866386c1428e1f0502386418282831c2e073419680cf04fe03b401991a9228a08bc0ab85cd274d10ce2198e171c3a0b7c9cc45878b3a4bd2219c03308664e6c19681011c2601dc13f8307019e00cc0a590ad1c4616146148ac8865b0c1c06780bb0202384c082810304fe00cc012802b014e06440c78e2b1c3e2f9c41a828f1c5e34b470d8e17065a388c38d935526e611d4713432d983629647164307805600940a5830701a233dc1968e2f23564d921f5c8d91c4d0f86712857b0f390d362638d00865b0c1c71681050206306c2c78610860f4e9470c81011c2604141838e23089e11242288e2b09d638948ad8e2e860f0cb471385a51c2e1fd49d28e19039a10ac03181011c2601dc13f80ed18321c747178453089a38ac712819109a64d641b283eb23361ba419b9155232a09042bf858710ba054c1a683e107b60c1c25085c725791c760e6842b0202384c13f80190b0a1c84914926503221c74715836508963892196c7f5274a386421580bd065a387c2d28e170202384c13f802b08861d0c2228e231c5e38ac2c2819124511fd61968e1f0b4a385c0808e13020a052c06e93571c4e38bc22184450882388c71584eb1c4a16142698d2d01b6386c1a491cf1c52126c3f58bc08e3b1fd4696432d8202384c0768031065a1c748aa939308a611347158e2510ba0c143945393865a04140818c1b27264eb62c78e2ca757055c21a93a7898e340471253938c220cb28b9d1731c451c7619681011c26063c03b827f0b4a385c031935707d610ac38e80310c2215ec6f78728a6af0094015814b01a6037406884471c4d0cb6012802b029638bc19680d301ba0344713844527251ca611c8e18865b38bc0808e13031e169470b806300ee09fc0768033006208e470c81cd060a1ca411785cd1c4a4d5c1f5915502ae131c1969392a6af00cc219c433087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c67118e27085e34b406e822500be002c0a5808325f6385c118827f1c320aac00482851c5e387c9b3937123be2004145c2c9059a04d213fc14b231230ba12bc42f1a5a037402f8e1d068a387c9b382cd26e2477c284423186aa3872112c0cf2126387210fcc1b107a3872107c3c126b508361a48e1e8033083470b857b0032002471785851c461e741078e2710a6421463182a4841f006445c8e2d00320024717820d1c2e1614711857b0f3a38946968e19041e4404710420f8b9a115c21c8041078e3af41c485550b7900661068e170af638b400c8c27054e38bc06785851c46144c71085bd0f3a083c71388530bde109a107cd2d078e101200cc20d1c2e0a7c2bd80191c4616140648e2e803315ec0a5820f089e00642288e2e803338ac9b08018841f01ac068802f076d08362bd8e2d0506416c836820d1c4e30cc153831104ce17c42de420d8af638b48368e19019238bc1068e231a5a308c8478e2a841b0a0c080420383be08620eed36b26ed071e140938682cf388c70b826f00ca0374215800b0296185c717844d08a63894715807b06ca4d649b491ed0ef2466c11386cf232a0e9c9bb82c906590546717844d1c4a114c715935906ca01ec0e3806501ba10ac005814b183208140ea81dd1c2a3864136823d025247b48cd8535227e465466d83a70752173c9bb84a3094212943d18e1106020b9a094d34f021306540cb937c820338b49d0939680e300fc139939b0e3601c470b86cf00d21c8c0a5827319b61c6c70c92ad1c2d031e14885992269029e05480a71c5102a607484472545029e696800b029612b40978cfa804b38740758c33107a17cc15340198d42387a00ac00b261d004687a8e1280170fac71180151c26002c21d8435085e38ac7128e2709c2420a005c0250056052c0058e2b0022029c717845301a233dc1f58e230212385c9ac802b004a029c717800b1c5635ac70d8d2d0a3e15ec0808e1104fe01840638011003205445fb819317e6387a053c011001638ac0538e1b018e040470881091c2e006413f83eb1c4616140b340a787d6388c0848e17001638ac00880250056080c69693551c4d004606381091c2e0fac71181011c2209fc05480a7041a38bc2c280111c3e0a141458e1b1c32185c6f78e270e42499476885951c4a41fc71040a7819e031c0848e17001638ac1f58e230202384407680a701ba4e6c7138e1b044a0a1c14081291c5e386437885852715083606381091c2e0404708827f01da0a4c1468e1f1c32064c1668a188153031c0848e17001638ac00a8e130202384413f80ed09c2389403d820d041e38bc1498e1f032602a2107c20d002a384c0058e2b09c2389426380c70212385c1f58e230202384413f858500223c2c70f85cd05163862106c0cf018e002c71581011c2203b405380dd2736389c70d8225050e0a040948e2f1c321bac61a820e818f042470b800b1c560fac71181011c22052c24f8e29018e03749cd80191c4e386c067852b044a0a1c14085111c5e38642c28509240e083a063c3eb1c460404708849f1c52042470b800b1c560094015820d0326387c29780c71a5a38bc10f82031c4e4d5470d8d15069245ba10fc0cf0d8508360848e1707d6388c1988e1f041a0a1414582931c3638647178079039a16148be420d843e042470b820d05920cc470f83eb1c46002c71582570212385c00a8e1302023844030827f006248a419b8e19039208c41948e1524aa08ec19a91151c35095e2bd858526f108360058e2b041a095c717815108a64a6c16d433187d6388c0808e110212385c030827f059a08340a8919b0da2477c16d83a3065b171c69642db84fe04245648e1684af08340848e1707d6388c13f85851592087e0058e2b002a384c012802b029601ec712844b09c24c02106c00b1c560054709814b019e083403d8e2509c21462106c1091c2e0404708806104fe466c8ef820d1c5e0a3412b8e18841b0fac711827f0b0a0832084c00b1c5604241448e19052238bc03c827f0506386c9cd81011c2201841478e1f03261ba4120820f019e052c28c420f802a384c1f58e23098e13844018e2482130054709810900660074012802b0062306c10b821923e2164c71640c788a61b0a00cc0250056052c06980dd01a21114713400b8062002c70b8019051e4e140058e1700320a3c0808e11032a0fac71184a504fe03b4063915100f21722063c031041d00660058e170062387c00c80c72736386c141820f843e15ec10c40c79c3e0fac71180ed0202384400c8bf522da002c70b8195094a018413f915126e2386414481508033002c70b82c90062083c10b400b8202384400582cd0032387a005c0c71c360fac71182db1c5e161419681011c220654252827f01da087c00591508033031c70d83eb1c460b6c7178585065a052c1648018865b0fac71181011c2203b414082851c32387c16685a517e9059e0088e1f02ce387216dc0c71c360404708819507d6388c252827f01da052c143935702a24544164833082a300c403c8728818f031c696400f8b0a003a063d39b020238440ca83eb1c46129413f8031001e16147178e2d018e01e49898e18818f0404708827f032a38741f58e23094a03b48a88cfb05920b3470f83470e09003e640800f0759005601580151c360b6c012814b273610cc06883eb1c46) (q (ReplayFast.packedGroup 6 0x34b402f80151c22387c0c9800b2336477c3bc86cf017a009471080011c2e0b3456486ef002215ec036820f0009000600080151c22387c0c98d2d00be0024069800b0ef21b3c0128e2101761c940078e14804b0024696802f19ed002e00080151c22387c0058e17059a20fa005d3890003387c000800b1c2d003e00480bd001d002e004800b0033039c70d400b801601e470c800919ee38b4012906c8017005470881930012034c696805f0ef21b3c008800b005e3882008ccf70011002e00a8e11032634b402f800901a61de436780bd016e02d40058c1b1c3a0b64170800d1c2a003e9b1871d1c4500360ea8ce6800b144c7114001859200547088e1f0326002406980bd1a5a33dc0738e1b001e38845fe8e2307820014000800d186e4aaa007c041005e0f1c08e86cf001a4524104400980320044713800f1c4601ac00480151c22064c0c681951c3e384c715807f17ce4d7a00cc0111c4e00fc0078e230012006470b826f1a5a4e6c0338e2100820f1c08e8a6d00f60f82033c00f1c460dbc0078e23215a0044713800f1c460024228935e805f01041e3935a8023029c0078e23018e019c7128e2f001e388c221814b00d601c40178ced1c32173400c8e17039a00fc004826f001637bc38c91a9186a08bc23983f107be131c0a6801080e3019c712807b001e388c221803f00d6002400c8e1704de4e6c0a580dd245201c43fa40dd801e388c063c57b0f2d01c601f80090032385c137939b0016052c1458ac8805f387c0cb802e80cf003c941403fa71a38bc0078e2326a6343a011c44103f9003e0118e27001e002c0a5812f1c220654017c8cd1c55003e005814b025e008c713800f014e38ba007cd2d0012006470b8e110046389c137939b0e3610f400783c3094a38a4715852b2129008e1cd80090032385c1378d2d2736052c9aa8167078210bc71785150af6008c70c8081051a03440338e11005e204c002c05f233604745fb91df000a049c104402f832600fc70f40238032385c696800904de10bc9cd83c10a2a15ec9aa8e2f0736059c00580231c3e0a4c017803f1c2230c403f8e13032249bc715403f832a0c1a017c0191c2e073403c842f1a5a0f04004826f2736017c005814b23362fdc8ef8209024e4e8a011c0191c2e073403c842f1a5a0024137939b00be002c0a5934d2336477c14582088033002400c82911c5e4d74716802303a6388a011c02f25d600641448e19052238bc2e6802f019e0024696803f1c2a008c038403f83aa33a2017cd2d1c420ef40178019051238640048295007e182c9bf8e14807f34b471083bd008200641488e2f087a0a2470c8079051e387c1358009273634b49b6811c805f00641488e2f087a0a240678009273634b42bd8211005e38940fe8e2100820d841de822c805f38bc70c82951a5a17344f183bd1c4233a470a825f047a260200cc0690296006471391711c4a00bc01f8e22805f006471380690296110c068802f1c5a167c61e403f8032389c034814b007e38ac22292ad01a23864053818a807f006471380091a5a002c0a5803f0786029c7148e2f018e09cc1b2843500f64e6c696805f0016052c8cd919501ba1ffc0ee83ac81bb09cc9cd807b1a5a017c37482410a7217e423783f107b900fe21a807b0032389c004939b1a5a029c7178273025210fc08e857b007e3cd470a40c78212065409a40199c5a002400c80258b324d7a00cc0251c46002414a814b26ca08640a891348013386c71680090032385c14180258b3e040200cc0251c4e037470d800900d600640a58e1d038e30bc063842b089e11242288e151c56389471781c900f645e413e8227043e0cda0e3ce1d004a389c06e8e1b001201ac00c8e2d1a5a017c0a58e1900f209d46f791df044e08340e380d10856113c8f68e2b043f0b748ac8e10838f3864041885f038e3892106ce1900f20374696805f050e0a147178e1f26ce4e520e3c597031738bc2e68860818f071c70d40259c36052c71680090886031c70b802500d630bc70c81cd08ea029c717885300320a94959823b03161c648d4924126a1062e1528c1b26f6142470a82c904aa387469282f8818f0a0c2cf9134804b00242218c1b0316029c717814b00d630bc70c827910a60fc400c81cd054e0a1410f8e1f081e10647128e21087217341b183dd0efa1dfc8ef913f0a120c8411740098032306c71182250012029c71780c708e6083401283f1087a34b41408e19043e103c20c8e251c4217341de83dd19fa0ea2106c36506c238940fe8e20831711cc37f8474818f0b6c00482251c4634b40c58e2503fa38841de8e23044a00240c58e2503fa38841b080a7018e38ba0c5ce230012029c717843d044a00641b2802307521dac8d482ab054a0a0411d8e19039a4902063c43d162e4a740e68e1518a63862011cd2d078611d429c8e288013089471180190296389c1188e25001238640408c2f25f6385c13f80671c2234b4063802304f60832063c1930419002671180191a5a389c1188e250d661dc41138009018e385c13a850904ae008c164818b1c21031e71180191a5a389c1188e250d661dac61a82251c5a052c06392fb1c5e01fc13c85cd1006384c011814d115100261188e251c46389c00482dba462385a004c0191a5a1acc3b591a9039a09d401180091c5e4d9c920828524e9) (ReplayFast.packedGroup 6 0x11fc452487d8c7a18cc31c863f0b6245ec43e447188e245fc6fb4ac188c6118458a42cb8bde0e4416545fd8bfa116430c43ff87fe1862554c5e521e107562a781d50ae52a8e65d91b4953f39b44c948cf80fe233a2e8cf930ba22a8a06bc0d71cba037c72640d781ae03647cc4a6d838a01ca535d017205e0ee481f482f8bf620ba52cc95f0a06255251fc1492309286682a8496893b127c24e8fae9367019421e9196890f3bf44d98eee890b121c24249b38c2e3c12242c485006d24767f586171f351c7631d871c918f1a3c92c8264915f260c14c89d690c33e7430b8fee90bf30cc067881690bb067c29f45d38cd21f9c89083e1047a174a42cc4f31b7908ae0e68275045510fe05e843e8e3726cc70644db8102136a06ac0d50e35214e56a8afd07462baa420c0b9019a11d22e8c503153d0ffe1ff83f30ba120fe42c8666906343ac64680d290573a1c000481781d611d2409cf7709662e52402cf77170a12f45e343cf879e0e9424948038c6618f42d64801832a1d5a3ffd2a924211fd62a191188fd70a242da47df862a24023e6d27f0c76486a3d4c14523ad1e2632287888c5319146d141ab8d2e06aa185c7450cd60c2c31490628f47194492d478f8c8632123bec01b26151de618e876a8ee3044c48e476f9aa204ec73a476b867648ac3cc47418bb62662394c02b023509fe0cd872081b7036c13f4723831e06347844721a62206ea38ec10b05511c667de8f950c2e3f0a057c0d7015d1c1e1db866c8e0b0c4417f4703915e097a37dc3150d222b2c98244a788f6140c25346f786424812378c32121b11bbe27687408ddb118c22f8ba48dd7179c89143618ca60d82374c6551b290f961f293348dc3176c53546d989de20aa305c0310c151b4622786c28d9f450c41842558302095235ac62d0c6a03242d884510d0e42ec8f980728d670394994469d862249f2324c64f1b11188e32f8c048c17007491946018caa43222e7c5e11081172615c8e688b8f0dbc9c745a596fa14045c344258faa48dc212459581c231da2c6c6430c8e2aa2167c0e1059d156e08d805719890d2e0298371082a0e621a0c34106961a62094c1291c6a0f0c1df83bb1bcd04a6094855b07920f146f8455b9ffe0f2c6f1412982524002291d1d51fa5147e26186ab0a7d1456317863d0c6a08c2289c119022e0aa214bc2970c02186a288c46f1a351386280928089b30f4423f921889af4b940a28c98894714046d34437824e10da250d095088a10fe05c85168873067c35a443786420adc39f420d8bca083221ac21303cd087e2f2821e8867195418e924523261a9a208c4c309250fae261812f01f2041424943e789e205248a543e19a0a19a21efc54b24350f7637d8794876f48ac7d34129825240921d6c5b722050ea698884730a7d0e9e2ed91ac805300a41c08d7d0fce4a3c3f2423f9f16398411f8f9e871317ec2ff8bde86c31524302858a868b150c63492c50e610ce62f185fb18e2446a19bc78f0c3104762ff811c8663060c1a881be810b02147188e328387039c0e1432da6760dea194c12704810c1e27a90bc8603231c66b428f85da0bbc147820285f315a42de42e789f63262170c4c321710b761908a3e854f191c3ef868b0f721cec15342db8bd607b43da90e3054f4cb42ad414180c2017c0a0429390b219b2146c31d24090a2e2cc92ce810b02147188edb048e3ba2144c37b21590a1e05d8c248507038405142818bf635e213fc3050e0509ce22083e684db10dc679426b80aa01440c442578ba642a4184425581c2090e027809e8483044c09f86f7111d08c61bd83b2845f148c62184d6845b13b427f8cc909b1089627684ff0c461ea4291421f88be14120adc50d02b5083e64e8574841b118430c42098bca23220feca070a8a280a0eec393092d074e27b8cb0838f0ce430d41ab885210941b88d00832b00cc010811a80d3020c03482911aed062e22084110db9059e041844b1a2500160028e531c8608f472541538d261a5c1ae41519dfa3a8c09b8dce829b3a940a68e73027a35920a6c13b0272353a0a5c6310c7e0bb209ac3a30b1904a671a83c71be504762f185430c3244342ac400d80d20032084c2752451040623f864b21be125c25683811c0d03761588f4881a7176c7d940c78bf2186205bc5f10aed01c61c78f8c8083197c324863100822cc454f84c509263ddc0868e7e8083197c31880711f1a2d0c03884b90082192409386630cbe18c41c080b71a0e2d0205bc391164a131458c849308de485422f8f2080e301c402040a7a63246fc115869d02a5022e1c083d1250901c619082b7024e12e484b406b84464c62033cca510090106331804115f6019c5178e9114ed019e324866300822bec56a80670be62bfc6fe8ae080cf198c826831500822bec3cc87ed15fe178c8d68295249101063cc87ed0d8e198c32f863115aa00fc57085e508be18642fd8afe807f131493f402f8356145a012c03720aa467200cc0e5013900562f9920c802318f431782ea801f10c40cb877880170a4c68e4009882a3a3a003c43101b20fe426981530e0e455412086d907b6001c0454005800a3e1c1218f4e800b091c11f8f448003000400480e71c3609c470f826d1c3209cc717826f0f9a385a000c00926de000470e8347001202ec0a5832e8003002400c800901a6))) (q (ReplayFast.packedGroup 6 0x1d9e2588766994338646504c1f8aa6307a75ec5e32405231e34888c68c1700cc3054e198a9a3862759c48123393a96348868f113f09a444f82669d0f191c9474e7d8c8a1f6a117c4ed045d31ee2ed8c7a99db190c75940dd8ca20372025c5e90095171603e8cec84ef064c2e241d184ee074232cc659181d175e2f185db1605151e58d85d725090e0e1c185470ab139de22f90529ceb044c48d4e7389e22a4a736c6310fd539a63ea84209cc3008404c80571a8525864b0894a9bcf35e41f480cd199e379a2d7d3130b5d396e22384729baf03346eb4e57891a190272ac8bf1f1d025e04b805a9ca7246c2788af49c9b0a649224e4b863a2fa2724c96112ba13bc4a5496189e213dc5d5479b8f36258427b8bb09c8717dc85a4e3b8642333271acf83132538c64c684ef13212e9e09892150906124a1f3c47b0a060f9a4a3c94709ee2e9a606c5ef181938be7178e3111e538ce27689449c6313bc47b4e2f89ee13c44f44e2d91f613dc4f64e2b95c613dc48d4e2989e24292713c0fb0ab5001e7de8fbb1f823ca40038e549c4b18ec80e8c9c9a5b12648288d2c9233246427a84f715c1216642c89eb09ea23ca518ce25146217745194e258bc217ac5814b3189722cc248cc91509e624624b0c79b12c1388e4f884f711fd388647e84f713dd387e17e812c9c3b077c76f4e1b9e1e13642ea4ccb89ee13c456f494792b213bc4a34ba789e22e9a2b3c567199538661c693389c2b152c8c3836f1dbd083e08b8119041d37be1c78e148c5f179c2f28a52851f1abc83a41a789f64ba207cc62f0c7a18d431d828f01f204bc06581a71bdd385e05d8c769c2b152c1cb8b7e9c2708543074e1198c23baa6fec4f109ee2ea264bcc9700e537be2a782190021332e2448640981b0e44665927e852719b43f887630fce1d1418e8293181a49126f3cc99089635e26f1ce771725375e65a92e7193135e623f8f5c9aef38ec4c84cb98d0e11fc3204c9784521b3a5cbcac3006d2dfe6428cf2834b145c0d284e895af18ec289849295874c6c2494a8b8c9613b427f90be94f70f4464d4a6f88860a2251fc50321cd267e2788a3e927b17943854939842649b246ac5e511a924a649484f71691244e6bc8d77126d1dc65bc84f712791dae1588ec68e7f02541cc473d88c22dda2d2c2fd1fd108362fd820c86170c8493d84ff02920c2c40444d78b4a13fc2818b7e814f029c4f242d1864241748e882d121b10b4e093873e85a313ec26b427589fe46c2053c27505a20b4c39e8321248613ec3cc87e70e8a4b940a28c9921c60adc32185e3014e2314582816d05862a2a39ec2d114de244c18dc11319dd0b4e56b8a8d06422b0c921814505ce24e2168cab514f61944158877124b509d60b48275136a0c6c4d080a786420adc3288799110a490c3f387e50c0613ec3a2905d0e7a4c648df82d305a205140c880f3039a029a18dcad7151a0c843cc8ac324861fbc0a284fb0f5e32640db8b89172e32e45c8427582d2267c18d87990fce1f943a2905d0e7a325c3b58651056e4b9418482d305a2051413a818d01e6073492184fb014f326492192e50ca2178c66688c509962a2c74880a6992f267c55a8c97160d2b26564809b1a5930be0b68cee95b7178c4624ac78bf630ba49cc93917111dae56d876b158d267e4cf8ac7133e0c8458348019002433a6dec8f11342262c6ca89da9b4f078c11b4da3a5b2004a014c5430c9a190c0144d9589660ca26c4cc8509252e5e5cb84bf172135f698a855a9af313c427b8b729aef13bc4994d6b8216077401b4d51817a03340dd4d2da1be124c2418d1c88030acc2e743fb8c2e375a1f9c3fb08020fe41f98e5688033f1c2008e5a87f739747ee83fb1f9134767c281889a2b34544c54ac9a1be124c24c848309023e145644b7189722dc268dd1f5073134560f68972895319742544ac995920e62689c4f313b11d9e276876698630a545a14b1b862a30c218dcb1b172e2d3c18d8ad69a0b1f5c96a4cffa6760a223f5c63b0c7e1faa67ec64f1045286607180a28027004c50c44db8026136a467c013119d121600984848e3b004c38e45138026144a107c013041d059e00981668553004c1544cfb80264aea005c01300150096009802499ef004c8c54cf3802647c264ec013193933b6009932699cf004c96d4cdb80264b1a66bc01322b933560098e489993004c91d4cbb8026483a658c01323453296009921c992b004c64a4ca1802632823a9c0130ea50bc600982f0991b004c68a4835802620d263fc01318fd2f9e0098be681a3004c0684037802600da642c01320a93206009905898e31f542da4c538bda498a1c3c3870c31310e0f4920a986f4bf473e431b8636325a61ac5f31a7d30c62f9809b04cd30be36385e3251a186a614d01b2016134c79b4c27872e44ec24b4c25814a443c027849690270a644b948059026201222dc45b2705308e0cc8177037522e607388b8983f084c8d74c1b8cce33fc5544c1981d64bea5fbd221025d035613e80d497eb0ac4086925a97e717a43854bdf8bb63e3a254c127056212a25e0cd331c8204ec0424b87a186130c3724b8580f601dc76a4b7d8be241e23d1c2b10f452d0e18a809b0be609a25a0c3150be2349258cc4a51de92c5e32f868095f7150c1d1860919aa1cc2063c5db018d2b2602b912c914b) (q (ReplayFast.packedGroup 6 0xdd406bcf351d51029606e866d0fce1fa43a286431f1e2a445678cb50ad2388c33687ed0d8e037433287e717060bf40698f5f0bfa11fc2a587e520ba448461385770e2e02947b98e1b0362035c9a4859d1971035e23f857b025a0cd40d88343222e4d2406b85910b1e3664243871902120c9413b4a91920a402c7be82231521034e33687ed0d8e1f9c8908f8f1c4638841fa80d313b12b3e0ca8de69523245c98c900a949b25844228a4d096a2b3a526c84515b924de3218a4d126e21143d8880915222b4c8de8ad09523117c548493789ee13bc49b4a918c8617ec8574a4d9522211456c84b514992a4627b8ffe949b21145774961928212d44894937926e12d44a7451d8a3a18624adc9991296224c572493b8c861ec2069c5f901a6377c30d8a91149a2b7411e8d5a879b13dc1e6877112570fd449d43cd9836117c2fd83cd12ce0e8c4a949038cce1fa483e89131206258449590611281240e32184f7127a306c4ad85f912b903762f285e7144a240c06e8a2c9f7b4d247d04ca9888e114c654433d9f723ef41e08dc684fb09f419e440b88be102a70bc69d1c2e08e23c5cb0914721e2c3754ee796b23b9c5ab48ef89ee23ba852c5c10ae9423e357931e9e1b176c786508b8c961e6441187e7211636a42f489749d3712cc74d508b92fa17b44f64f7b8bce179451c426b92aa2cdc1858af081e709ac68e805101e528562ed8a14948f020403e80b501824cf2051ca471ef5027605280a3003a0272166c2cd1bc109ae135908a8c5719743154bada11e460a598c5e50bc62d6a4afcb3112be13bc4a64b3189ee13c45d644bf897e2cc238ec63d0e3932b608680e48c5718ac86540e5995a0392523c4bf148d423e27684f313d1416614c896e9edb03340af4a578bce179452b4edb9a3a423c8974dbf9b7e3db482c48ad8bb622b2688cfd91db63f3a636cc6d25b24cca283c5070a7d027605c815e8033350c0278019013a108405e8d10a14324147c74e8590563a12283c5071df1425e2a1858aa12b186422b900081eb03d40ab508f80a603ca794cb9b16f60f545c745afa4b216ba699c085026e34ca77cc85d0375375e1d184b71fa935366a6842698db3a3c9688dd70ead03ce8478d1c800f31b477c8f2901e6001a847c0a1017243d2825d16f0d8529ae535904b20220efc802504b878a0eec8144b95a0962e525dbc5e50bc62eda842c6ab0d0141ee27a8ba4a0a7297c5348a350cba13827d0cfa109c91e6e3cd83a71b85405e9ce825e9fdf170c1d5481797c2205a56acad5159d3c4e2028fee888b11142394dff89a637fa6f8cf131ae510ee21d84311be13db61e383c11f49382e7058f6d07920f147024f6d9bda0f2c8084f6b88c6117c4f54cf19e4233c46b740f98a9603e2705d017207e0f1c7054b9596f611845ca44db83ce136c2da4f5f93b2279446488f09e273c941e38f12982f13dc6d442cd9ae60b346d2453d8a7a305a56ac46115a936667af8d989717148c0534805971620127b1c4911182321258bc6ad162d2e2e7bb905297032e042818b8a982f3f5460b8dd09ebf3dac1e08f6c9b1f363c7b183c11ebd416e3cb905b11b141b605d80cb0379418e1bd90a70511416e2cd837a95472a8c90550599b720ee46dd46cf8d9e0d7262dc0eb18b541563c0877307721dea812cfe51baa0f1c7e745238a4640948f78dcea0a712f425b8bc68a7b14f46e783bf1b9514f61e1853ca05f37547f283c11fb12b8622f846315c140968db83b91b91407606791c6a037084c9114e73a162324a712c6871cdd37f646083911c4936466c88668925f244c325892f1256303c4a0cb9d09e22502072c0e504a124be27784f7129e303c4ad492b9bfa2522494c9291ce613dc4958c0f125d3ebe27984ef09ee255a739cb571692303c5ae40e591820e442f78e511a8601440099331013a02f40728d012189301e42e8c068c0b15243028d9f09361622527cfaf09ee39ca482ca4f09ee13bc4824a4f920613c4527500ba01613dc2778920a0172c8c278891e964f2c9c27b8922a0031ed4890911b22a646d27b9c47f128b2f541b884e88ecb13c4277894489f313e43b283da834f1a2488981a71b3d377e3278dde99f72d0c88891e1002a075c67d91cd1a61332e2f28ae4922f332c48a84ef122d2aee5598aba9c6738cc9434af39ee62bca571c5dd0bbe2b8a7ffc4ef12b93f0e1908a649cfb19a43f48e7c9f83020403e90a09f7709441c893311c6707dc0094c838a8a341c719920a8e4f13cc4114279991e46d464182790e4d22fe62388be9f6719942e048918bbe22427d7c90b09de24327cfc5c120313e562fd8aa89f1715148844f878bb61ec27c2c5ef23fe4c5a7aec32117d12f5623f922d19312e0e5ea84c109723d745c14f838bba23127aecbd51eba12e42608ad09ebb41ec5ea84c109722d2a5eacf5d17aa26ba7bec9f10e16281a50ac5e314292f565ea8f5d13a92b1e2f98ac69ebb21245f44f4f83d204341284f498ada478245ccb4311722c6a7a2c39123c13cde26290de9e6b04dc7814f0b8232045c64e4f05a3c2335400a4eeb89ea3e3a774d1990c311f2e23180c687eb1f2c1fa80c69db70ef46ea4ed5850e31fa719c1e90702151a0acc4f31089040e09891c9020605624a1ce3312853b4e1bc84909da3191c99b4ec78c8e4a42253c655094d) (ReplayFast.packedGroup 6 0x1cc409a886f039e30e21bfc37500b619b43f887630bb62d7c7d3834286eb192c33687e722421fb436387750bca3e3c27b83cd07fa431c30c85fb12cd0d265e28de286831fc43b18fa716510bae5948a3f17510ae65bc82a197722eac90b8ba0841f12d4107429fa3b228e2149ca5316522a641498b5c841f2d945ab92c30bca2d5a099c0cf21dd034e10982f2813b18ec785849680b7016c107813301a60a8433285f11a6a31dc188809d008108d62ed9164826704cc02d820f836e3dda099c0410cca034c2f8831104c209a41a092090a9608d476e40e385061242069c05b148a0c3c2f688c907c101c623f8fbd1971016e069831300b60104332813300e217c469a8397071e027403e824d01c600c41a440e386ea00dc990820f0b8102762f8829f04ce0bac2e081e480e31994069813300b601042378313210e2f8403886dd013a038c82880a1003e0ae204ed2d3210e0d5404e90f5006200740198349898a32ea04ed2d317c2421c92f8313031206cc1a482290232045c97d8c9d23fa0dfc7c6407197c206b404e847f00e10dfe1bf820f1bdd04ce0db80d380b60104069854b02660a8405b8c7705d717c418882670102152c05b866315960e3c65292591972494411482ea82670104069854b00b6497c1078355052a421c62d8a551f1e04b43368def0fda1f9411f86c70f1a244c30f852308be0e6c4a084a713d1034e02d866501a617c418882a1053e34d42e08c77203208e413340d394aa016c14a866501a61e6c7c740d38082034c3258a5500b619948438be10692039c0d892fb00220ba48528c651ee6240a069c35500b5027628b83e91935016e020809d0a96198c02d831301a617c41308269016e393c04a838f24b2329465c8e8f026604b4911413386b20d1c0398b7c81a7016c020809d036e1994189854b01a60a0c69a868f0266083c0d982b9898a34b408c8cda81a729540694283872e0e3c331854b194a32e474792611bde04cc107405b808202742a5805b0be20c441308269016e08d663b838f24b2198c05e8c611809034e6238e5480b7034c020809d0a96199411a8d350d1e04cc107805a847f2b3c65a405b94aa016a11ac09d046a1abc887823f0d221b3a11fd10f0082152c099820f1bde311c06080c30c1e29547c789051ce220bc11f4235813a2954020854b046a1a3c09982b9041e016e02d810d159e3e3c527909d2015016e1418a55196a125c02d8c851f1e39c440f42b98082152c107868f221e15a46f78005188e428211ac3510d5e1a64847925124c1083e15c84348267198c10382350266369c06787ea813b199404e8313041e17c41308269012a02042c7838f0be20c4c2e090190ae632ec35784c4841f027433281b708de2954321866d0b821f9c3d888bf041e0dfe2e080c9071e13141d9904706d21012107d0a50c76083c24b409d8cca02741a0c5f106220d04130409d8c96199c3f687c30fd2295438c86650b82192c33387ed0d8e1dd43f3912114aa2b3c23f837f092e02741c092b7006208dc0028823079a25d22b9c5730c6a1a6238cc64b0c86208c4978f7c8d6f1704990453ba3ba49bc17443418b8234d480c8e1685d70d0441e82ea87c3130425c8934861f13045b840a5a54a2632020cb83061e1994020832504ee0f840208665014a2e0c1898277061e0c942f8871910e6163c7b986b70f3205143f390e30e8a4844648810d0442437c13084ad052a14ec5708ad4864b17c470f90b2861f010413b8325061e0f86579904d1f1d0c3e020832507c211fc13b8665209a3e343368f8f1ee61f9c0a28745061e2adc2798abc861f1c9c2798ae5061e28b2393caff061e28ba38cca710c961c9c53b46b7956e2af455a84f319d91a7627988c487c329c450f8a7718a629ca020c3250082194432186690fce2eb495c87b080831a74052860b17060c547129347064a0dd405b8acb071e00dc02093208687176c1a1404188fe194418a8e250cd21f9c2f886650c86170495c87b1008212b41f08f9080830c5402084f313e23d744db469d864a1a743288a55175a208a34ec32514aa194433488230fce438c34e8cb5021a223c71a469d8ca219a43f686c70fce1d147b98145237e270c4db820d137917f64c4896b1c9a261a2cecb09160e2c2c8248b0e8b1f02dc785928687c32fd486f40418ca201048108261052a0f845928f5d17610f862f2853b07c2117c2fd8b92890f118c54543758be2153c64e80950d390d0e2f28b2a864b02940db8b8284ef176c66541098bb617944a540dd97be2662052c277064a029406e84bb0cda0d0c3f781091345037642c89d90bca03721a1c277014a216495c8c88864b029447c89a913d6194433487e71da2283a13bc0a51f22264c4c5898d0cda1fbc084c7af162503767c788452099034e52a88591f1d029633282fd17061abc0528311025a39ba052c0a5095a034c06acacf21bd034e52a8937149902965c180a5062217c4859908f24a218d403980b7220e31dc26688a304d1029633282fd014a2f8450c8c5b01ba0a5433687ed0d8e186c0698b8301aa42445fe902f1ebd035614a866505fa03540968acf196a15a41a940d581ba14ec33687e721c63e3c489845f074e256a069c5c10d6e397c7b783b51fb2375481780d4814b037433282fd1706034c0528fe9212248246ea848f02a6)))) (q (q (ReplayFast.packedGroup 6 0x178c46284f105ce223c0b6816320c90b9e98f8af885a30b9c19a8555116a1e643f2905d0fce192c46284f106ea0b442a28d0707020ff471d8e87143d0ff63cc87e70f6a482c2a287ed0d8e448451085fb22ca1b840f591910c310b4651e8a6305a228ca1bac7990fce1ed474889990a8a482c32585fb06e90b9e3cc87e70f6a1554078920b13323a4448342098ca21dac0424101820202140f4932a8203178c0808a710ca202140f48159a0d615144cc41018bd20562042c101000e0824042804d16b61e641db8b26810b001c04242098202001c1048cb309ee0b9c3cc4209809a001c080820912590b9e3f2905d0fce1d14487895112463d0451f90e7028a0b9c4ac410187fa013400384df00b723143cc87f10ec61f9c3f2864b00b613c41ff8fa716560404591405b9296242c02d891e87ff2a0c18d8b0887fb0ff41ff84f70ef2402c4928101959e04021ffc5e911890ff602688ef0bd20ff47c78381095a2624273878e87fb190c73e862121450fd62a18e9887c317fc32443cd89262b0c979849087373ebc4a1438787223d8a1bfc4ed0ec90dd62f085d2868317947ac43279d6635aa176c44b10010bae32a84a285730c5456442978caa1382141cd7d21bd08fe397874f064d016e2a28d0707023a1a026c04d00b608ec19a8007047e137c14b82b90d3a0a0a15cc7990fce438c3f4864313d626f4908893d141e04340808a00852f137c3cc87e520ba1fb4363864b052e1a745da85fb1e1e147441142978f321fb43638baf17b23e545c8423f836e016c11d8335000e137c11f829702b20a0a14bc947118908fe23f8acf18da08fa141c7990fca41743f686c70c9627c4427884d199a459455785fb1dd105663cc87ed0d8e1f9c890864b118a388c2a280e31a0d021632584df1045013604280070f321f9c3f687b522421b1c0ac89991102446c905804d042a2a5455785fb09fe31bc1c391b4842b1e643f387b5223644842a287ed0d8e038a0acc085036e1e643f686c70fce1ed40038643133222042a2911b070205644858b05047e2a4a0acd12101c717ec1ff4085800e1e643f686c7152e02140db8aab041a266205bc3d5099902160038a970412243a02dc08500b6001c0718e9112ea3a443cc87e70f6a192c33289730fea0e1488c84c1016e25fa071c085000e016c4c687990fce1ed4325866513161fd41c291190982265c05bc5410cc6170c22f8c1b1c861c42042c007016e06dc04240b78c9629447168822814b17fc554405b80b6001c321808514a21e643f380a512f625d40ac896c80b7001c0db805a814b3a440528992810b282c4f684f32115016e52887990fce438c02d808505b6263460b88e8810b239c4b5889312d9016e3cc87e721c623147158db11126365a020c313263d001e332804100b6035c003854b016e291c565838f194a198c2a582ff025a406c6f74039862a3892003c0d700b60a94020866505fe001c25688b101c618dc31f8038800f035c020866500b60bfc52a854b0cda1f9c87182971f1e001c2bb868f007218fc1578497021a0b0c71840398cc6152c66f9223090608548ed926905d9001e06b80410cca016c17f8a55052e3e3c15282831d1e01fc040807d016a02fc06080c31ce211cc01c832f0c1e14640039235091e0a8469b8e45010a04dc41542a190d60c74436429780b6035c33687f10ec61f9c87180410cc6152c3438c4708fe32e42e482af1bde125c08682c30bf90a4e7ca8a22841f1a1c623847f198a17246f741a78d0e311c23f8cf282b719644cc4135871e0e5c6238ca50c16327465c40d781ae04d402d86650d62056c06b8665098a0a5a0adc5f1062a17042b940d781ae069c02d8665026a291c2c78397071e056c2568f9f1975056e32586690fca41743f686c7026a0c542f8805b02b63c3c1d385fb052a0984110883117022aa477382eb173d056e33487e50f1a1fb436387e90c860ae42f2815b1045069e02d8665026a035c523858f072e182c64e86b681af04d402d851b02d2295432586690fda1f943e186c720ba083c06b81a70c96208c33487e50f1a1fb436387c30fce44843f4864302b6302c2fd861908620a841498f9517010a861fa85490afa16241b2829f899213e20d3c64b14aa208c33487e520ba1fb436387e7224211fc65a810d06820a7c0d38f9516a2392c58e429f933233bc5888b1f1cee28f20adcb8d05422aa449e845481af016c32586690fda1f0c36387e520ba083c1c0829f00b6199414b848f091204d4305815b025e170417f80d71ba90a5e02d864b0cd21fb43e186c70fca417414b820f8c961304522820f080a1baa14bc66500b60a5a1a0c78b0526069c8ec8b5e853f192c33487f10ec61f9482e87ed0d8e1dd43f483410b3a348c5ff829f146d0d06321870706820a4c2ff8ee6868324f45a68b6320922da214fca3b0b3a3dec1a0861715520a7a1a0c61f218e167414c8a3a841f083c5a58b530c0a2d4214bc5c105fe3fa209ac135052e192c2568341104603544b043418c9619a43f686c70fce44843218341266e208c7ca892a868323143b884f7096a254a14bc5e50bb62e8425a8b78826b0dd4020864b00b619b43f391210fca41743f686c70f860b241bf8f8f120604d4494834125921364889413596be230c5dc8ba10ee23b841d18a4b18d217fc14b846708b2) (q (ReplayFast.packedGroup 6 0xa46263850e843704646424217825a086c0108033006a085c14880c90d6a47dc2cb80730ef633543b99055077602a43d24291842e086c23b86870c6a18b40108033006a0f4485d8cd50fb216d43b983bb07561c7c3d24217843600843438033006a496455c8ceb042e023c1f7869f015a01cc06580cf0522472c1e890bb19aa43dc36e83030fb241543b980b107e2019421e92f9031e487c3a8421b8d0e0d7c019803507560ccc92c821b05162ae467582170b3e023c82f857b06060fbc53680cb0ef601e430b91cb21ee1e044d980b121064802199c033006a1db426b91f726264a7c056808f21ee02c4182813106662ad226bc12d0c6a18b418184050b6a0ddc23bc6b900e50e7e321839e8897197c341439f8d163674411436ba43607a486942d386420b4a19dc54b0b6e197c76f8725019e0a448568c7c85734a9c14642a183d2013210fc11305f5079e2f082231e8648420ebc0cf17f906d63b289d081a7363c6c683cb077e362a060c0c108fe18c40da81bf050e354435584c30d0212640eb8607210632c41c9827f033a321417b863f0c62034a0ebc4c30d5611fc28341b5873e0cec241847f036a126426192690cf645bc3df909b0a46135c75341b5854212240da82b9054906d6244833b05420304240863f043e32141cc81d7036a1efc0d78cb108d608440f341b58542120c23f81b522de0daa0ebc1d7222207ea1b5c1ab1a3906d619d863f0c7618dc31886ab035e06d428f8681268a0bdc0fd821309b50cee240863f0c6e18c453790ad089e147c8b7421f8542122402c8393070211fc15c8477043e0dac4b8833a86d729444e88645089615843db836b22ee24f44e4436b94821c2c521433b9b0a3d2c1e18f4c843f087c5ff836b0675087e528875b0f6a087c32285611aee1ec4277897503da263210fc765043e27b223bca5108ee29245a78b7517122a345ff84ef0c8e2faa23bc6451a2a15843dd87b70ec611dc5a4893d169911de409833e873f18c4861916f090218fc31d86371dbe0a2494c85aa85430304241847f0c6216dc86182a1091206fc1cf86971a390a8624086310c7616dc76f84830c7e18dc33e84990d26003423b40c18c7e18dc31880c301820a2499f40c18186030405f80b500360204016847f0c6e18c436f8f790d560fac261853f09321a0430392390832183c34c8e6d224a06ec0ff831517820a8409c48efa2d241fc29f48c98bbe444a458cb55171e2a3c49f8b210292474a451c1f703ea00da440c2f70cc20bfa16ec2dd146921ce24d8fac90db0c8414b486b84de31aa42cd0df092612642418eda909f144c24b414f9ae2053a426cdcd1ba6134c6ba44b18962354a233c46718d12116357872a907b33fc856483197f233a2417c5971a1d20ae90d8006893b3ed424dc49d1dee126c7784611a2de1bcc6158610900314bc95b84e48feb120c83147eba09e124a3eece951b6604dc776476f92ee0a644e541e7806a154c0f392250c450ec606783b082733ab43b7813d0272359a3e9d24b03851f2e4d4812713ed1efe8b78c928f37354430342319c1604a433882308f1f1984842478b9aea3cc41e08f2c8eeb396469d83c11cb91dc65fe8fd4812f046404b476b87224c5a06bc25101ad129e31884a682ab114c0aa4765853225f23a7c3a3010e39aa397cc7f04d11c9e80c803703ee328238cc5f103ee0e5c69a454f8be2153c0fa85768e2318ec5658c848087223402184b10c2a1eb2383c6871869163e1c8858e860f12cc18346f79cd236fa370cc150f3a0ecc1bc84e28d9f484c63446b78f3a1e5c88084208b3b19842ce46b18caa367c9628c0e80a301446cd466788fe199a34ec3911f09199e3438daf1d71194628086048c93145488085708c0b14846698c688bfb158c04e420184024b2c6d545e98c8e265221ac4350ed1174e983835c8ba320147b3459d8d5643f22c4c5450bf6012a045c339011631ea2becd4d08dd15ce4cc81ed13010006000882b048e3a4a28bc1950b8d139e5978d0489c3044c48444bf832a3aca25ac805098a40f2253c63b0c7e488a251d1b919760e4c08c849888e71efc3e090010fa6115c063445588aa1f2a1a2c501068910963ea8425084d119e8d98ebc88ab1e9c32c439b97460e8c5dd437f9f5e0dfa04bc393012d0dfe1cd837f20f5112e2aa897087fb17ec4cc43758f5e3a6a1a4c21318a90afe2f185fb212904065c180a3820219942aa8159014617cc22587990fce0d241c087b5223604040ac80a30be6026c189864b057e06240a2816306a62d0c0f48d08857f043415f434982020564051928506ea478215fd0e3133248444e140a3820206dc05183810f321f9c3da911b0fca41741a440a3820206dc33287990fca41743f3833507fa125c79b84790c961ed432280a30692151490587dd057e174455743fd820204340db87990fca41743f3833501450dd62208c928147155445a80a306920dd41fe8f5d19de287a225cfef051d10d691383ee8693266416d8a67147a297437b8a328147199425f8349014610047c843ff8c5a1a620acc04d03d24cac02681e90bc6192c0ac42e7806a30ea168c1fb009908ae7fb85851ee104060808b8282db44fc11541018f3205b416883110fda2b1c080416d91fe05b42f188c509ea283a0b6c99911fe0b4418881010be61e643f390e30d5e) (ReplayFast.packedGroup 6 0x1d744da43b7876e262c47882150986277c4ed81131d361eac871921113690ede10a90dd1342262c47888930e661cec82e83b713be23c44c58647042a278c87485db09f61a2c2bb84f113b90ede10a90dd1b7908564f283b713b2278c2ef821511e2021427b81e9073e262a10ac98b042a07a41db89d913c6177c4f2858f10960e7c99784ef13c22774258860b071e08d44518440842b0edc4ec89e30bbe2794003821513c1163e4c589e5076e01340f490d313690ede2c789e5076e184c1888015000623c442289df0b9a18e2309c61312e518e627a888d13b5184e4c589e51d2227844da898b19de3d3c86943b793ca1e644e383b71369163e2c789e08b9b176c4f145bf8bba320a2c7c9e50f321f9c3f686c713163a444b985f3057e278a19dc5b7067643fc2f892728b17000c37e457787ee32622abc2ad0db1149e09b8f248a3b150c2f185ff1012202c40687b50f821b1c75e87310772186218fc65b0bfe0c7c8d340938642024a266c6470bce1fe2258ccc51cf232d2234c5390f7d110640989c6887b3a8c33d8ec0887736dc33d8dc4881317fc77243f79986130c71343f582f23b521edcf5719690f662fd84da87af3a2c86543af8226258a1d2c31310b10e3623f84e5196a36bc69e437d8b6e112c2a5867d09221a343568397071e33cc17b43658252331487943618ca21a24783435f8bc617fc1fa87a70c31002e2db800a869f0154075402d805a006c72781f8866f1784462430f96f62a2458a830f0c9e20fa184c54d0aed0c166a88612850b1dd43c5816b069d09f62b6826d85fe148a133c3910b7d096650d89ff0746279212bcd9f258a0d82127c98512da07b44d5424da3722e5a045c5fb0be6022a081d215209e040a125c5ff0095088e259850119b10756991839111820272049c223012640da0e6c64f0ece12c422b83d1218905f62ed85fb0a4d013e02780fb02fa046a040c3150136020458d41c58c9a36442c541b5965e04bc082849483570a940fd81c5036a07340ea8e91035608a614c898883ab07140da85e3039a3a244b541cd92e2073414c8229095a07544bb4229838a25c40e68299036a092c3f387b504520e0488d8572845325c40e68299038a06d466289771aee12e4114424b8cd2193c4bb41d5836a07141148d770c9e25c40e6829912d611fc0ea8497021a39fc4b74229838a193c33687e512e2073414c896b036a11ec2e182ff03aa3f3c2ab8ec712dd07561c08e070ae506d60da81cd854a0bfc2e18f9c838b0a940fd88af261a06ae17f8f46834b1ba44cc41a38bb6179c53341919efe410c2c29028831f46341ed416d834a143a0b2c4c720fd03fe0bb83a481d7046c07f849081a3457c3738254815f0754855408b8a8a026c2858457011502ae32d831f0bfe3bca049c5fb0d120c2412b874d0c422044666408f8d1217ec28e8f0e810306241108d2e808f0c7419b40458cf63eb2007c1e91861002e32f867c801335440d5400387561a1c00a83f10be208ec0019259001207d4125856d049e491c9898c630852447c1e890bb08ae1f648c7877325e20fbc3a88303087a011c1eb80ae8013000c92c801502ca068c34886870c7218d4316863707e217c411d86b5071a4bc43b4876d00c600241348751045201142068cb708121e04181819104f9002692c876d00c6020434383f10012024c20d824d00e613343c083ef085a037c1378617060609645f3877b0f8e0d94136819117d9000e31a8b990d221a1c00a85f10006099c66e86db001208a2001c6910d0e18d431680150be215b493b8003001609946318429225242ec22080eb06061dec0688c1925e2023c142876d0b6a02b42c28305233d002e2b68687002a0fc411d922f00161aa484180730ee64bc404784cd0f8e43440e2836304da02ac3b6877f0b9a05b2005c093002a48bc2f8856d24ee08ec210800f06be1a1c85d918f07a24bc404783ef0f021f648b0876d060610bc0e6844d001602b4182818f0a69003e00a800e86bf0ebc181400fa45e0f62001c0cd000600cc0ce923e800717c42b69277002a228c1be922f06be05940d180030d0e0fc40ce819f033601cc34f837703160fdc0df851b07de02b43e3871320aa1e0421d9161001e11a21fbc19f033a01cc1e8869f03621f64978808f07de02b43e390550f0245841828af707ed0df606586910be20994849812c83cb118c6514015802a079401a803300420e3478292850a720df424841e5802a026c18a85f11e8a11ac8469147247d00560f2916f002a1d8c70c858e802b0054074871e8b1f34e439381e522de163c680476383ca324c7a488b88e4f079445188b88b1f07948b786bd239907960f2858f0ada4a148f08441036e324a2c7c7270b1d079639381e50b1d1c9e04180b5018606dc38f41e58be2079488883ab06a507960d681b31c321c9c0db81f7203217c40f280cf0e3e3404242815d1f411c7e23a80148caf48447a78ab284eb195c19082748dd3191c3d846b98bb6470a011c40d20fe008c2378bf925b2453466146b58aee1a3c32046838bb617945bc4561896e4382021c5010085136e2808d450dd1042e31d863d0215135e164812709b619ec26b8529a2020ecc3cb8033026233c226dc4d722020ecc3cb8033026237c226bc7171e3a19ec78c447789ea14a2000cd3300023a12199c01f1859))) (q (ReplayFast.packedGroup 6 0x33141c887fa80fb1a5434b869120f20c441438d51037e0c1c03e8c4719321434646852f18fe097c86f82390062156a03ec6950d2e1a4483c83111aa20a1c18381bf00fa026410f8009010a0c1426187df013e0c2c142802104d90a1607381bb017e06fc2618d51050a004c0ca826c850b00c401a811b215a0bfc142430b837e130c6a8828704be08e401a826da15a09b2182c21f013201f434a86970d2241e41888287037e3be407580e7003e4c2210fc09900fa1a5434b869120f20c4414381bf0a7214cc0758721003e08e4182409980fa1a5434b869120f20c4414381bf013214e429987210336067434a86970d2241e4188821f24b20c16925825e843f30cc12f8239003e00c408d8493043e18c42988cf884cf2204861421f85fe05320a5cf811331029e32285e881330c4434a86970d2241e403e8d51050e0c1c0df8c75001202145fe8099014e1c1204fca8f1642087c5c740998d2e1a5434890790622002405387df013e0262053c4c30a0d027e29e84c3091e0a143ef40999e522c847978b8e80fb1a5434b869120f20c441438d51037e01f40708c7f0b0606740cf830b0e0a027c25f8099215a340419d83910d6614fc24480a724e233cc1338305205e3c4a053cb83014e2b3419e409f81c201f41218c77013e126424b8441004214e40a590ad17150cee18886950d2e1a4483c842108d203aa185c3110d2a1a5c3489079037e130c28f86b3093203ac7308254860f233c95a80e70e050ae610b923e8447130425c89da834b48444de4019897e00620a4c79107ae13543154109847617d2038c50100e2042425983408213146c08481690871042603883f108c2146c280851080e305240388109008622b411188091e2e2f740d28bd6829301c408484f50a0219540a485db0bf63c5c87288090c8a191c335925315490526038810909ea140415c85e317a20524929830b230a1cd433585d7063a18543d58b6d18b2148215cc5011332191c18341a58c8a0f9a038c4f500e21e243d58e9a80e30424021807117ba0dd478b4071821201c427a850113c2118c25783d90a420a5c3d5831d16da1c1c45a81a48447010c27a866b0f12494c5e9410980e213d4280810908c612bc1ec85210f56438c0b48999195a4842084c109063a0c8402185010caa088c40486a31e2e2d4c56c8b9b075a1012111c07121c6195c27a8223133104261ba920480e3042415c8070821313d419d82b902110cee0b483b709ea140423184af0a421eac3c489ec82132d6c5a48b310c8a118c5f1407186fa13d40b480711692118c25783d916bd01c61b2854b0cbe16dc28d83ad067604242ba8f73033201c21bec04309ea088c5de404389ea010a1b2c36506fa2ddc89c837586ea203a1bec36509ea118c1b084af07b22ee21b2c94906c224ca084c5010a36143c1bf8365122a0c8437888090212252c3d885fb1a4e47dc67a436586ca146c1bf814906161cd42fd8ae486cb140428d837f15be2c8c378880f0f5e2dcc8e284af0a410d86257836084b717ec5ed418784b6061c740428b851605e46a8434f8ca6118c78386890c0909ce1c880e5069e1f32075c0eb093108de2f98d3f0e0e18d41d587690b7a0b9c118823700e648fc85d80cf089a1c946a54237a3ee4074882862284630bd40964121a4e632ea07bc7cd000d02de02b8195023637942b191e4811302241b288f711e6130c3558637092223fc47780b6811323a41b288f71036207447982150986117c11883cd11f623d43188481090612dc86185bd01122fe46f2839900a603dc28f8e011d8249bc09b8f2081ef18ec31884c3246e030430390dd019e32a46d04089896e0e142618499201a37a4086825524ce1fec139806f00da46047338f111eb64024044812103d60f4c07b423186ca23dc10a84c30d560df424884990c6218ec31f80eb04aa23d48618681003e2b2c02a84b70b6e239c118823718b639021bec37d170e16dc201437d903e130c246837d080723f42b088f486fb197c1be436591e6085406984c308fe33141c088e907ee191c27483d10806179459c40d389861aac2ef8e311c5e17b4305865f0d0208544f381b7096e0bdc26187a50d56197c86185b713ce27b410a868110a22b5c4f486550a06184c28f885d06ca1b7c5fc883102aa113c16c80d31cae19040f680c1190a02544ba461388ae1ae44f8460b8bbe17b44f789e9042a279c2b0c47b0a061b3c2b045ed8bbe13bc71789f5140e17ec32a84ef036e273435289ba8bbf130c23f8cc5128a0fdc66184c3198a11fc0bb89448b1f17cc15f42a78bd60a9a1b0c4630caa14041b043f58c8a163a145c19907e902be14580ae888b03a422245dd8aa624e22e6c8c11f7511261bb84491a06201a071c5db01c5163e2ee8f8a8a9f18dc73644038bca100a220c54f1c650b4e08984f502e508564ed85cd13be12cc4c589b50566191c22082150bbe271c356831305a6268417a812d19a2163c2ec89731ac64194689458f931611042ef89c7062608544ed89b5056617344ef82d313420bd409686ad0bda27644f184010b1d17b64ed85cd13be12cc4c5864709e617b46b145df8b9a277c4da82b913b517364da89db1316110410a8655036e271c18e875d1f4e04343ac905d19861a9c28189dc8b1f1cac4f045778d0e085c89b4441876e23c44e3898b0226) (q (ReplayFast.packedGroup 6 0x48540ca8089021e031c31b8e6f07da029c06d8329134e268c0a389ae81b726140a58f1e818f010404386ad06220224087810d002e026486e80c701b626a44c289a7134613f4323834081b7036c6ca888f14021ccc3c6860081b7049c4c8899321960f7409f40c78f4a1ab40438311011200ec08d40898f4a4192020d0dd0fd6437c0438311002e00ec04c86ad0082049c73d8c67022641944c8808902d638f42ca84988113049c76b87910332264c4528410808343740208099002e261408980871cf6049486f89a704760cd410a8d59068e0d5403782fb02723a74138823f0539021e00b80990d5a437404487eb010e26140898237001626b410a811d17f5021e86e8041013200ec00b80890fd61ab409380c71cf6044c1aa83511dea021c71e8c411b35021e6338087048e26345f88ee2818f049c4b5811301b5022600b80990112049c063824112d5031e86e80410132485401d83330fc202240938ee306aa457c71e82471de9022686e8985021a00ec3568099002e485419981950fc2022412782c70e721ee44d5920b135d0226086800b0f9a08541d985c50112268c4b6874f1359022609380c725ba38f200bc03b01321ab486e88eb024e005c0869215066602243f08ee301e2002c47e80c70429022601d808911f2026486e88eb024e005c90a8c67021a23a4356831120ca043c47b847b09fa12a2087c03b159d022604c90dd007623ac0938017242a319c08788f705060fdc23f8cc509d202243fd8ee301e230d4176408987220222087c017021a00ec47490dd11d6026423d85030951005e020803b11d2191c86e88eb05620264093865d21be23dc23d81e7022a043c00b88f9174e12645c38c6707020d44668856911f60fd447f4017824e197440e881b219605241eb879506da1b2c37c82d504f6073c00b8227041615ec2bf84d70429079e475812701b72e9c73d403b813200ec01ec4b7042900ee04c86ad21ba00f401d800b020608543d2907516fa0e9408680db024e26b44d78455036e26a206dcd6f0a523c641de80db0ad23c4206dcf27242a3b2201dc041014e00f404c86ad21ba0cd41a383550e2e06cc0db830503ce08ec0b48c671e123bd413880db1dc635bc129803b1c79094e12e82a281b709c46338169167a38f40c081790546094c6b78ed701b61f72182c71702d207ec1828ee31e123bd41388b3d1c7a06048288498860b029c0f3c1270f9623544d1403d8626010404c86ad21ba0cd408181e70f4a4d14668834706aa06dc01e8127130a26ac4d7899d080225b201ec1fb02d23b8c7848ef5153e09c459e8e3d030205e420e841f082e35bc11b8ed719e23c845c2803d0e46116a11bc1fb1cf63a34093824e83cf0c4c35687a50e550266020830521ba0c4c4c789a505621ab404c89fd03ce27e42e78977046e026c2f981e906aa09a20f3c72b0c6e49fa04cc215060a0c4c4c786ad01320c1c4fc800b1cde27ec1d2897713fa17e42a4810d03ce26e2183c9fd0b12279a182c30504e61ab4182800b13f6263c86e89a511ea044c4478739042a1b1c05289e6860b263c86e89a511ea044c44787390f7227e4182911b13f90c162f1898f21ba26940898381198a38a44fa4285897a118c23b411d876644048ba40d588c61cf204fc3692202382a04cc04121ba0d1c2bb40418132010486e89848133437458b8099013e010410a898f018f049c1d184b70a523c6490a8eb680831ab458b80d52202010404f8099111e1ce439986c720ba29947e18319018e115c29e8214818f17fc30c861d018e179c14a835d062228f2020c0d50702027c3568041050a119c6b4811c850b2c5c06a9101013e43744d082851bae2bb2142d0dd0d5a1a0406a8041134206dc1c086470d0a18b4318856924fe42cc47589a3081625b2020c0d5013e437402089a106c226a2020c6ad0702027c34290dd13b62bac25e8463069e047427d84ff15da2ba42b48041050509f620c846e82df1bcc72d40d58d5a1b3204fc6ad0d0218c424880d5162e28343568685162e16f417c82150d5a05bc04f86470d0218b43188b1713f6118c2578501068209f45f2927f0c5d09f627a907524fe25220b7c6ad06221a043168e6f0d5a1a1458b85bc81ab1ab4340862d0c6206dc06a831120ca046e9a083cc81ab027c35686810c62124420881b700ae046c07d80d501322c5c86e816e84db0be41a9416f91fa25fc4fd89ad0bce0ac409387371d9e457c0b78e36843f0fa499940d5a1ba2e9a04fcb17132d02663568681021a1b9203ecd6f1c1212946f9400d8a2e42b2004c6950d2e1a4483c83111aa206fc03e800d0a5e002423f8daf1002326464d803101f60f6c0ff400986221a5434b869120f206fc00684c300fa14e43c98d51001231d404c90ad0e0a087c06a902f1226276c3418cfd013e1f7a06ac31103d215b413e80d4843f0c440df8d510a721e4c0048705215a07a42e1902f09be244c4ed8cfd116103561f9830f13b5026634b807d0d2a1a4483c81951ca20b9a006c07d0d2a1a5c3489079062206fc04c80d50932124c318863f0906141c18881bf0d2a1a442998721017e066c0ce800d05e60bdc0a640d580fa1a5434b869120f20c440df80d50a661c843fd827325d9035634a86910d2e41e41888d51013206fc29f885d0a31026603e86950d2e1a4483c80d521be) (ReplayFast.packedGroup 6 0x75217dcf6b04290bb61d7899285c313142378b95100a3f82162cec50583149c70242a7a07641142698f3c803317bc1ef882b01ae0e4400c4297949e356c48b4293832a3942133c4470c0d090655f8893124508ae2f2839e84531d046ad8f0c841f19942d241e788fe43fc63c81e71eda2f520e7c22b1ff907362578296838b265c55989c0829f099c17040e39a0e151407140df8bfe150c2f182c90f32071464f84091afe1fcc3f6886b0f861b1c8ef87311dc210bc06f8328826b07b415340f3871e0c2206ec00112d625b447389771b2a25ea048d29f17ed01460019340805b01442a586630f321f9c871882b03d200b404882c1058e0abc0868cb901ca1e643f390e303d22acc7bd80dc812301443cc87e721c6152c41581e9156600b404888c1115222644138223112102462a5882b03ea00b40f480510f321f9c8718711026a1a1c00187990fce438c559900b06860e7a016c091062a00542a5882b03ea01443cc87e721c607a455986630fda1b1c1a1802d0e2204d407983150be2152c0a7914304ca231c03992e318e1053e00a83ab0ada095422041358a96198c6f781cd0c8103ce3cc87ed0d8e199414a861f060a06dc17f83b12496493c12092fb23ba415a016c897113200b422f92cc812303cc46080510f321f9c871854b105607a4331866501e60e4487f866718f207341ca80370e5a084c1c885ef0cc6199c87f8d430122152c99184970c6e053c862905b1c72111c23a828f067d03ce11180510f321f9c871854b105607a45598663026a03cc643862520b2348a09accb9026a0732079c7990fce438c028854b105607a45598f7b0fd2073c3968c7901e5073e321831316121c2c58641cd8c7e0abc162849681bb402c1cf40518a9620ac3cc87ed0d8e014406e81cf072207344b541cf9182152c56581f5002a000c2e6819516fd07362f7823b0bce08a417682a50c3e2a0422b86f681bb014406e82ed131103764cc80dd0a9620ac33187990fca41743f686c70fce4484787823509f60a540e681f506821a1c623847f1c3613946f784410442013c37d826481bb01442a5882b0f321f9482e87ed0d8e15ac2f8822313320bec06e81cd8526289206ecf0f074e13ec14c8c9b150901460e686af00a217c418893410b16088c4cc908f17d20c640db81cf00e50146028822301b901462a5882b21fe083c0e680510bde06dc5274051836e293c02883911a85083e3318666839b152c41586630f321fbc3d789931f22073480f820f0cce3e4c71f8520841f264c0e6901f1f22152c41587990fde1ebc33281f5041e101c290887b1c7e1c443438def1f19083e4c986651f26131410741cd8a9620ac33181cd002a173400191e5254107364c9854b1056198c3cc87e70c86199c0e685e70f6213b44c841cd944e07343338a2886832644281898e867f42dc1c880e505fe0e54664433d8bde3cfa013c02722650cee01392be8653009c437430f804e47b2186c0270d750c2e0139150860f009c88a402f88a600ba182cac113790bee6b083a1089a43fc1f442ed853208d44cc42d58cc649b470985aa85a718d498e8d6d00e50ab61c98c84853b04cc039428397fa033409742719af232d2129c72b0b7901160228fb0849f37cc33d8df6849335ec55d42438cd21f9c87182c7195a19a43f390e31566248459f8ed11645090605d80bd192908fe2f29262846f45dc4bc421f88763702105c463067e14143b08689191507fe00383951bfa20aa0fccda51bee161470741e7a1fe31e410f41e58bf625a20f0c3811f55073e1f68035006600842408752834f043404041a5a36a13643514187868e06fa02ac187066601540ca856505fe0bf40fc85c1034e4d0400183ed192e06e41214187866601541d582ff268207e203dc537091614ac2f7846d08d604b43f181870bde0e44213807b034a0e346a141a582fe047a03dc4bf00f32df487f4027804e01e4334864b004d01e603c807b00f2266203dc7e70e8a1b544534079804e01ec03c88b70f31063e86d924480ef35e42e64027804e211c03b807910860c343a2875b1f4d05ae24b8cb509020fb2013c027031e01d62618016804f05ac0d2802711be01dc03d883309fe239403d82ac804f009c03a84ed049201ec03b883300ee1e84387874d05a61b5444e807b07ae22243568825046241d203ac017095a01ec43f81e510f1009e44186ad00ee01e445988a10daa07843a387490e9607a486687850f8a1c3490882d3021a20b4013825111b6323c46b402780f601d445e877708ba009c1248381195e41d20d2c16b11a6232c03b807b132626f436a874b0f3e13720b5c18f02d626f444e88950caa140423186b9114d05ae0b5883900ee01ec03c86d503c21d1c3a490cd0f0a1f149088829021a17540f488c30e0e09442b988e282d701ec03c899302d623820c7c07b00f2221c47288ab02d71b5466387488297155433281aa8293140432586ee828f3a444c987990fca41743f686c71332023c6af41399d2e3bbc09b8db68037006c394406d80da0852092c1a5132504761b78de481b303641fc818f0119046e8e185fb0c4231ea087d26b04d1036e6d681fe818f409410a40999ef200da044c73705662712043c4e1145501063d28755093e1dea01dc7d511b2108a00bc099007a00ec04c86ad21ba005c04383110082))))) (q (q (q (ReplayFast.packedGroup 6 0x23e0718391097619b47c787ed0fca13b4363905d003212c4047899881c708a425d81a280cf0104025c00707be3ecc3b540439b5a2fba020cb83042a130402580670032028c02180410cda1f9c3f290e30e8a1e340718d7b024a180452d80f516650496025804300ce028c33687e701c61f943c680190c862c14092860112a104960db804a81c7028c3218a310f6206dc7294067814601040338d410cda1f9c87180e32422215c55f40e388fe04342498665098a019e05180410f321f9c8718d49014601043cc87e721c606dc1208067064239d2033c1b70f321f9c051821509820104071814500cd038e871874525260902033c47f00cd010e021804b814619946a085c3098a083a021c1b70082010c1b4804100860c4402585f3211e006427885d71189012e051808503d241bc5818e2b15c60e7a021c0a31236259415887990fce1f9482e82090e8a192c18886430be6423c4918019110a1bc419093190b961342020c0a313290086330867e803301044e680190042038c081804b07e20854287804314ea264c54e8f93024e1174092404381c628044fa804b0086085422e84f3039a0c6432383f10d5a008400c857720ea17645f1412588de3c8a071c0750085012e02180170986012a045c5230429012e025808a81431474634404b8086006401080a1002e012c61a812d0cf60eaa025c02101c635dc09282490c8a012a071c0e31791012e0258a74824b008439c87330f7241749058af9167e1a6c37840e380422cec57a8437177d028635683130e5617bc1c88637092e085c0c08d428117008456f8b23174a10dc5ce4021842a010c00c808b06261ab488182f5046204942bd80e30e5606dc237907516fa15a429183b30f3a0ed401080bd01420fcc4f441258032010c045823122061ab400b84ad0626038c39585b717522a9c32388d5036e2f2a071ca030086022c071837d0086022c3228017095a00640db89e911aa2802071c1fb1aee010c04582f5003206dc28783651ea9024e1d991011da5022e4e6804180822642025ca29133229f415b809280830104025823b066a08dc16d8eae80bb12f410a404b92f2017410a80410032281c0fe85fb0116012c4f440818702119a02ec555008302044bc8043140601743558019168218dc26184110922002c93387fd0192010418185fb1785017604080e300ba280400c8015042a47144f485e509e6191c78a405d842a298419a823700b9038e5e480e3024a176c5e841258c8e1fdc82e8bd11e2e2efa071cbc90d122efc5e885fb1e2e085440686c718dd02060408a03042a04fc09283190ebe038c99286ec824b04fc14c823b066a0a940928fa2827f010c2db821501c6049618e89ba81c7179c14c875f038e118c84040818086280c04085b7140a194c2ff833f137502060218335029d010e09f81411406282432580430f321fb436387e72242020409280e3152504960218998810328243258043027e1e643f391210f6a00642df8998808728243cc87e70c86010c5038125141202045868689046a0a6c501813f0032282411a82950c961e643f2905d199a1fb436386c108ae3c3c27d8cfb032e10c411d87e722423a240f580e3050222ec29a40819412192c0928019027e1e643f686c70fce44843a290e3156648443bc81e9021a2d9c5b5808101c62d6209fc125035604fc50487990fce438c0b18ab3167e08d40928236827f282409f801882c728240928a87133228a414c823482af0c740f98d0a828328243cc87e721c6006400a800703d2264455989ba824b2824092814112f23a444c841419412049400c8a070f321f9c3da920b01160a82092ca03137600640db8a0900320494869813f83d207fa092c99914121e643f2905d0fda1b1c0928a0112f2023c19b4125803206dc50487990fda1b1c00c8015024a2e945d585db238a1b02092ca090f321fb4363812506da2f32092ca090f321fb436384f308c2083434d82230f5903d61229318811b117c10a406f8282050c09f806f024a0c341c1868902ea05cc046818d01ea1b4a092c6d70e021e0c0b8818d02ad006647b89910032044c3ae89ba803300644e640f781ee351c128405d897a082a021c7891f0e2f4200cc99100860064501899100860a145048d772655010e021828514121e643f4858d00ba0144092890d03a62a4a092c2851412010c028808503d2192c121405d80ba0a145048aa516760c6c4ac405d80860a1450487990fda1b1c3f387b50f1208f42f982bf216626644ae8b3f185e058a021c3750476010c1428a090f321fb436387e721c61fa42c6833512ae23440e98ba506fe065c35089bd024a0c8c08685cd1792017419d862686ff1e643f2905d0c9633345e64375940e0a145578a0880330a14504864b048607a400c808480870a1450487990fce16341ba92950086176c5e14375850a28243cc87e520ba253c78b895c850b23dc10a837500ea0a14500437d846230d2142c113050a1eac871921113750dd603a890d14fa264c0388a9c86db3e5410a436982261e8a1b2d1f9140108f60428c431c9107ce32587f319de434c3628603009208f40f943618c8e266a1a7c3c50429039e0738c44868717ec5a343418bfe194c3ed90fb0f1242bc87287c10fa2065c84b861b04f60cea19fc29924f10ca695391d88613407c4c942ff8b82) (q (ReplayFast.packedGroup 6 0x5060038ac48243001c4984111800e249a080c007138903de00389f281bf001c52f40d7800e27fa051c00713050216003899a80c3001c4eb405b800e26c2025c00712a901060038efe807f0f1c10a403988fe00fa01ac007143900b68e68018805311fc00c4007805a085401a8029000e26fc3cc87e721c64844086851b0cca27e479b81490031001e01a80070f321f9c871804b03d20b1c086805b11da1fa432180e503a626da003c035005a146c051800703d23ddc33687e721c62acc4db84f3045500d6016851b0cca00d40308039002a17bc1c881d5042a01047c88d350b82198c24386670031018601688e9042a12ec3a08eea80732634016823f131d00d60148994805b00e401a87990fce438c33280d7021a021401682c700c207a434e402d807201043cc802d0fda1f0c4c7899702b6085206bc039008200b401a87990fd2199432185c10596035c47481d31319035e01c80410f321f9c871802d01ae07a433285c1059600d4559806111d902160a588e880c300d404281e90f321f9c8718eaa807300d4014899511f60c6c4df4035805200d401c89d10ef226fa01cc1b700c100d603081b7006a005400381e90f321fa401486430072006406f893d0bb626344e48157136d00e601a831500c217c47e08041005a005400381f503ee121401c85f10cca170407b91fb0a5a048207bc6650b8249ca01ac041005a028c00381e90f321f9c87181c5006a47aa06fc7990fce438c3f48643003224ec3858e31156626da051c0410cca058a030c0291416264c3cc87e721c626f402dcab303d203dc00340358f321f9482e87ed0d8e47642ff86eb12dd00a632180350f321fa4014847f17e60062014c029021a1e643f390e30f6a00d4030805b1331018601a92111386016e0ce911a805300a43cc87e70f6a125c1c0911b13aa1de44e1404da05e0852014c02902b100d601a87990fce1ed4014804d03d2482c4f840358bc600a402d85e300521e6403088c50a361f9c89087b502d2088c01a911b0bf605f460591b508620d8c14f40618fca41743f391210052088c03085fb181646d427d83d119363e0c264801880c301845af406f996a0062032c84f0c8101865d08bb1051a2caa01acb2b0ef22d7a014c21501be1e643f2878d0fce448487187b5014608ec01a8adb0d120e0c74481e903de00a42a2911b0702151c0378cb504e234a4111810d07a20b0c31282b504f2018403284ab113501be01487990fce037c3da911b070200d487187fe805304043cc87e721c6037c0379211021a028c3da874515b61a240a080350d0e1f9482e8029031e198c4b384f503ce2f6c37f8b6e80df00d405181010f321f9c3da90e30e8a037c56d86891d1205040f581ef042a1fbc3648709047624940888223166a01bc5a2854307c101be26383f10cc6063c086806e828305044e1403595b6037c3cc87e721c600d43a280a302821a240cb87990fce1ed42ac838101be1f943258e86832f0064278854511fd00d606f80a30f321f9c01a81971f06270a0cbc01909e223b201ac5f3062a026c01a8eb31a3a350c0188381113e07a42ae403581360c543da85f3021a16cc0f4889f006a350c1c0911b1385052e90888ec81bf1e643f3899901461fb4363858e8147052c05187990fca41743f3912105920cd432180df03fa151432585fb155e0a0466691b509f6065c0e883d10d7e11e4267814683fb037c4c041f38c6e129a0a3c4e30031037e06f87990fce0b6c1fe40df8296028c3cc87e520ba479c27d80df0296051c0db80a30f321f9c16d85eb0f6a155447482d1132e36a42788663003206c464c8ccf031d079e7a090e7028a13ec26581cd993200620c7c47f188e32d475981dd070232940c78558833b0e1410a418b833a20d43974153842a1b44222852281f32f8480e81528163486c128927f0cf603e2031c18b0d1e0c4c2c0826124b209a404a8b4304760fbc096876d00c609bc3438335068e0b3c03980b10dba45ac8e5920108560c1a0c5c12d0d0e07341a38073217608540f3818b069641520f3c355062601cc343868f021e09946988c731a3907360f48015036e11bc3c08309060a2acc39d87f1068e15dc17a87991729071e00b81ab8cf604b20d3d071227a43920d1c0311b45063e2a08cb8831b063c7a041759f9a3f1c2698f2a825304a410a417386e637920b8c4810aa20b8a0b1c02d05fd0506559921103d2069a09fc2d90add049e24b8e3900250496550811312a9027604b851316fd023e597812f0906125a033c2150ae24094688854d0a9630f2028c215204a3444221800c808301440478067008229540f481e70446192c14b907c8083199417e812d1706014404780670082085438c81f5064a11bc04e856d0b82148c09281270c7e131424a41278b361fd42c8412583ea006c46e87110b21027623782151baa3f941e5809c80a3023c03380410cca2e0c072827306661f8402884c481eb01ec29140e3884a110c7b0409d80ce07a41848d5b0c96246413b8822811f023c03380410cca08545c1809d064a088c23782fd098a312c2b68fe8813b023c52a8215170602744cc84c10cda1fb436386c1036e0c2204ec08f00ce2e0c0f48665189a04341d281b70989023e02085ef00ce07a433282151706023c70f828e811f23041c8809d002a023c4c9836b1379) (ReplayFast.packedGroup 6 0x3f42071c0e308dd0b1e28189fa858b023407b42c38c7a18cc2d684510add08ee11d80a4857f176c01a41a78bc2069a0abc14302ad0ade0a18992856b123c16242b39bca1242158cf3b2082134c81c413b9dfa3f8409d8dce854304446e5429b9f92373c1068fd284ef21a443b885510e90936556883680cf0e2c1268ca505e2084c93084350892019a138c143103108fe2f281488477433c00c4223810602920f5c1ad19ed06e611180c908de08d42bd85c1208506c614d8fdc81f703ec0b041598b8205620cecebf1d96134c7414159814617c411180c91a5642ca051c0a30b76056437f8223019234aa0acc245000e0154042823f0601028e003822b014606dc0ac80030476191412283350681028e02a8007048a150c115800701462ab4042406b8412037c03581fe826b0504161412583c23d42043d01303c2401a02ac075021a01540db81b1024a12640478539010e06740468150810f043409284970c7618dc24c8539010e211490d87930679021e03a810d036e049424b86370dfe021c0018007026a0212092c1b9036201d40868055036e049401e8277092614e413882a1039a051c3eb8151011a067465584150826001c2858034833b06740f5427180ea04b47538dd31fc6472409781e1057609c47eb85910b8109de014848905423f9a0dcc10d00aa06dc03a8125007a06e40d886e30926338c318863b17ee05320cec1130339015608681b9036e06c402a82770dc6114c1b342778d5e04341a88055056217dc03a81b704ed0ac601482b1092d09de092865500060a843e382770d461a648f188088563051c040844d1a323c6a150c503024907967068dff1b0101561a882a100ea06dc357811300aa0ac401a4055836e01d408681250d5e079402a819d0606419202ac075006a0154046808100524d0424b800707020ce2158c1130c8e17ec2ed810d024a19540018087099a43943c384fb0a0602040148497028e0e041e88d19033a023489342a180ea0212123ce5d1f32091c7a9429f9d8a3a7c30b8ecc85373f8c2698f30852f051c052810725c102be32f918718fa152c43e80af0d1e1a4c77d8640852b05b40a342938966136a147c0290925053e03a814e84e309c46ea85391fd2074c91b8fd884e33f941388fd9041e3fa4147852b18260132147cdd5051e1f547ec853903c23f92138c7d5182609c46ea828f9fda3f7c244848f028e3aa426981371e661f5c78142719fca3fa40888dd484c3067c628425189da13bc0e8424b8052051a10ac39d042909061dc8214847b119410a423788b20852107c3bf042908361de821483c30f0410a41d3878608520d2c3c90429050e231821482430eec10a41118796085207ac3a30429039626383ec81b3131c87a401989ca0062052c4e900310286275801881031a1c00c4077885a0362033c62d05a501561ea85030aad012e00a8006808f1314251403989e6058a001c003038a13dc07b4003838a0854001803909e2006423f83e307ca42b4023800707220f7c072927f00aa03d2023c4f1003200d410a868901ae12dc32a85fb042a011c02583810dea1f3c65a86c1021a0f1c0a1404ba0ba1ef40d240478a8a156465e87b307a241746538c9a8007019c0018215048a001c023803500961b8411180c900ee0e8c06f81f5014207b427d8a7b1545012e00c84f104a21ac40254067848a1a2411b86530bfe019c10a845f014a43043e884fb2242326c1e888c90069019e12282370bfe032410a82410dc2170481a4047842a019c08882370d0e00e40409341008d04460a484f70221011e1228689008e13dc19481d2808f0914329819d024217fc22f80468103085411b8245000e16e42a186e10496085412281e715f60d7c1c0847080cf019c00c84f1042a0914001800704a20282033c2150be6091403381ff0006001c147803480ef16e481a4067806a00e42f9868721660854122868900ce0f448898d210f920c743e086591395019e64d807704e213ec04080068007000c033407b842a0e442f7857905960154688406780720e442f78f850b820b2c02a8066800701ec33183df052607841ef854b1182000c45191e50b990786333801909e2071203dc0e507220f7c9928215007209cc17e88dd091601ec09685910a4500e60f0820f007208320f0c215041e001c11e803503c217ec2a283390c1232f423187b30f760f44130905d0e76326c16184fb0c4a1a8a147c6590bf211ca146c62900690a165358214813f027c10a428183b2036a0a0c2b30562050202dc05b02020bac06b415d82ba006213cc4f305d5001e0038a1684ef001c1b0426f800e0d0a135c00704d50496003812484cb001c1704261800e0bb2043c007010d079600381e48113001c0444259800e0962128c00714b1092600382dc848b001c50d4243800e4c32120c007073508fe0038e64847b001c4884237800e257a11ac007172908c60038a568457001c5db4229800e414a111c0070711085e0038e62841f001c5e7420d800e370a105c007115908260038af083ff001c59b41fd800e2f1a0fac007154107be0038ae683d7001c54d41e7800e2e8a0e9c00716c107460038bb2838b001c480419d800e25320cbc00712c5063e0038a7e82fb001c53c4163800e28420adc00710cd0566003886282af001c534414b800e2c020a4c0071659))) (q (ReplayFast.packedGroup 6 0xb3c6398ea48073000c86186ab00ea130c83280b7051e354430383a910ba312201ac0030d56130c318862d20ca0f32017c07f0445007600490648007000c0308101010a035c18e8655254e1a9c27d85030f520732003c433031a13ec28181450399000e0428035000e015400e81b7000500762ed8088800f00bc0038039008207d40fe820904d6191c2768275003a179c2f1804b01bd010601c8007042e00bc8d280470c8e010402d814b06421bc44cf8809032e1d1403182bf26321ec4110825122220d6c9a2405b896613b40a183d90069011e4c9817d056e12cc276934a808300bc00381630282191c23d8217234a12cc2768041034e00d2020c24902ae08a201cc007137a07fc0a184ed04de0a4a00ac02902ee06cc0e680150149001e00380030071001e0178007008100560478166800f00e400a802f006a02140a080291f1a0e44003854507e20e040b491a50c120fd43d991d100d611f419c8157028608dc0f684f90abd00e60148f8d070200e41c8828d000d00e60178235007200bc00a8231005202a434580a30e764a5c09a40398c8e07d44c9818f00b605f200ac039005e000c00a804185fa099200ac311010217cc832801520d2026c02384c5100a043c1ab91c0807300bc03d8041003a082c1ef93310071007611a801d047e17940f381ef00b712cc4364041810a191c017805a807307dc2628386805f00bc2ec80410bde00d401c80850c8e1ec440480d71e2e058a020c02f0d1e01ec0208071005e00e455885d901ae058c280852480e301c411a4039807203da038c02f0d1e01ec020c0410b9201c40ad8046808300a410b8291008217cc2e1824303f63da2020c029042e11e4558809d01ed00be0178040813b41cc01a402f805e08d2020c805005e01041158ab101ae03dc0b184f317c90106017807b0a9611bc11a80411a6a03cc1cb8781013a085c14884b4813b00a4679807f1b060732020c02f046a11bc3c0804100f6152c331838f0ada3b7c7f282d90ace201481f404183d200bc262849100520944020809c805f02ec1c882d1005d02f66e88fcb041a3f52017c391098a201493f8129005221046278217005e40541068e088177170c05d824303f613142e840bb8b860c447f79065098a20141ac8fe880e3071406b816300e2040202dc05b02c502a60f381d103de0bac0a440a383ea264c0c7827902f901ee05180a902b217c412285c10c9201ec0dc40a98146170405d876b0152145488085748177170405190ff076601ec054c2450b8217fc12c82c5206a05bc814407b83aa303403d84c48147028c003824501ae058c12c8344813b02140ed8100811f032c86b402f842e0a44816401d8bca074200cc0750032008c00b846f186a1ab433d865f0b6e07ec40b846f108239cc0548c9301d23c0483a80970186110c1ae841901f205c4093939f0139006600b867b00ea006400e8153005e022c3ea8077035a023c0a880b5891605dc0d88146805f005c00c801d0cf6054c04587d500ea00bc245814700ee05dc0e34077a1620032017c075003a005c00c867b02a6125c241802924d202d200ec0170cf6008c00c808b0faa167c4178c350842108c06884970a9e07cc07c4019803a005c33d8075091e122401781bd21621b8c0cc819b001a006416d8150805f005c244848f0b6e008c33d80750d5a0c4c83a81ad005e062403b8c130faa16440a3810701b102d67538503016901de00b8313091e16dc03a867b004612243569075005e06243eb8077186a07ec0a880bb024a361a05dc143153d01de00b8313091e16dc03a867b004612243569075005e06243eb81510fae16dc18480431a9e35946e58d3b022a02d425282151ba60a440918dcd021201da05ac14313ed010e0f087151d4100be20f834b00a605e4052839905220dbc165401d802e19ec05a80bb017a0074247808b03d6003200ec0170cbe008c35680750cf616dc00e82d3091200bc05d831125fe010c1898697095a0cd41a9815f01c2373c21e8f891ea63e64078811303e103860708023002e1ab403a867b005e1a5c1a984890cbe02ec18892ff0b6e010c18980bd17fa02e417182970b0e4d2436182c8852f0ba406e415f817a2ff400b8489017200cc1b8837302be1b0c1658296805f02f405c80bb016a07ac2e9401d817216dc01180170cf612b4017843d003a04bc0a8401d9b9e02d403a8335003a068c3068c3505c23d4c84f80f11f120544089886503e23e62017c65f004601d400b867b0b6e0b4c24480b9016a0b7400e80330346183461a909f05c20b8c0178107260e455c2c382ef01b90b8e05e8bfd002e122433d80750fae10fc164c019023e0b22170c0bd017602d40f542dd817a0b4c05c80bb016a04bc01781eb02bd00be05e8bfd091202d416e81cd014a00bc171863d0aa60c9c3ab42dd817a2ff405c8c5105b70b241b8834c85a702f49c8808a853b06c40e3c175007e2132011c1c7025a18dc33d849100461f5414e8bfc804719ec3d286350b6e197c3bd820f0f02008c039914121a216d2156c009029b0e2c1c98c350be6197c34c8d251f8219d40a68493055a32ec0df42ad8062078c0ec82f11636453a0a6c5f30d3219d433b8c350be63f04156848d090618fc32f834902620532168c7d501c61082167c41b180d0b2e0d882c9909a07847eb8f2d09a6) (q (ReplayFast.packedGroup 6 0x14600289ca808f0014023403180520acc147402f883e0a8a015c02b02a204ec01787d5091e0a6a017c003005604ec26180050056054409d81bf22de122c05a817704c20292015c0050006066c6e7806d00be33843eb9267025e1c5c7518031005600cc07681050576198409e86411fc2130c0df916f1fe2070c0b490ad18fe3e647ba8fd3009a397418a85fd04024bfc7a982471f1202cc4bb81cb0dae08541864027800a000c32f825d0502122c06040258986000a00cc00309861aac27d85030a7e35541254017800a35440cf8c48800b000c0128051002e006433d867305ea12240028075030e42c483680770572459c8d040258006014400b80190cf601d40128027075609f469f402780060094188801700a2440400c867b0ce60bd42478489000a01d425686ad0756419473792d9026201c40c38026804b00949698003002e014424480190ce6009405f867b05ea032c1d58061000a02e4062848f00ea4bfc38b80dc804b000c00c82f5002e4724028867b0ce6123c244800500ea20840128c25075600bc03080dd20da4bfa030cc7903b2339a017c0030032001403a81c0804b000c00c801700a219ec012841907560d4466840258006001403a81bd0006006417a80170ce60144244867b22020eac24791c9072201d42569107004e000c00c82f5002e014433d91c900ea01c200cc051004a0014017910f07221acc03480190b7900be0178002804b000c012802f86220144096806119a1006600180192215009600180250006005c0288489025a01a43378019220216f42b1838f072e19040318ca500fe020c01793430595018e0018051002e01a400c85bd0ada0e44247807500e6018c4f5897b011a091a039c00300a204b4034801904d901a6001805122164404026406382861c5c0a84051800601a403780510032005c33d800500ea0a44031808b0faa0ed41d980cd0066058414e40698006001403a801700a200640ca83b30cf639cc04540518006005c00280690ce60142034c00300ea0014858806880d7012412540698006440c03480638006009600280751ce50016001801700ea0094035910300c619cc00280cd108201a61d5883d00b7016c032c0152021016e02d8ded048237da00ad029041a3812002c00300c601ac88188210366005c339802500ea0054148800500e621f403d83ab00ca18ec2d88c5700d2495c024407b90fa01ec24b806503021a3c2be407b800618ec64085b118ae08448444073800601d400a829100c60d1c00b867300d6440c01287d500e601ec024832d11b101ee012817724ae125a002c00300ea0054148806b004a00143ea87970766171c0bb804983ca30a401f82b0800b000c03a8015004a0c4c3568049000a125c31b907508de107492b8188800b00540018181002e122c0d9806306aa19cc035802500ea12b42378c930afa075406785d90d1e17cc0fd939d014e001200ac003004a01d400a806e80b700fc0f090048093000c031834700d6440c00b807b0aee01d4012829100920b1c339808509164ac4064819103f217fc01f8086800b016c002897a810b009424b9257000600940359103020605ac042407b800601d400b80250626018c1488049058e0d541a3867300d6440c08186ad03aa33ec0fd807b092e41dc92b8189082e02160f2819d026e012a03dc48b030210a434780c92562369c00281cf12da0c844b74063800601ec012806b0d5a19fc3188497002e01d400a829100c501ee001806b22161e5c01286ad0cfe18c424b831307fe01d42378841081e313c125817702ea21341068fd880d7000c189801700ea1ab433d8019025a01ac129846e80d7000c00b867b0032009404587d5182a0ecc12585c700c7022c3ea8177038e02d202dc4ed04e101260248deb1c0609046fa4049809200fc0f090028093403c1069026804b000c1898017004a33440d58003062600941d58cd0804b000c00b848f09120c4c356868f00b6440c0318673009200942f8854b0e563854057912f0c82077c3a182bc804b000c024807b002e0c4c031867300b6440c081868f091e222c244838100ea1ab4140806b268a107c04b8da7031200940ae8001800225f44bd898109da18a2012ceb3004a0aa470e406b8006005c244868f00c619cc140804900f6016c88185f517f2346c04a825f202e075c2d74049800601d413e8003002e016c881910100f6040c247806b009203240258137053d01ee1aa806280e3440402582b502861f2a035c34700c50126001801700c619cc244868f00b6440c95891010626040c2478075095a1ab403d80278e264ac4035807103c636946ae8d73059a38146f080db01de214c217819304f6364c11e830b0092072410a802680f74404081868f0e5603240fc82cd1c0a035457e40718e2601ac6d28d5d1ae60b347028de11b6a03bc429842f032609ec11e830f0616089c07a850880d7093c00140638006018602d910b220201d413e804c80b7000c00c82f880ab371c7df81d3034a3ee48808fb680973c740f08f24808f05dc0df404181ea40b201cd027207a074c7014035800619f432f809e8013002400186ab00ea130c01a84910252419c3cd40358006130c03a86ab006a17c41398e6f071e0ffc04080e5218601cc2b682871aa2062a01ac003098601d43558035007218dc20883cd0666) (ReplayFast.packedGroup 6 0x210402180650b26008434a8114801b003c054802b00d6033409581a10352073400680110b6a1f5414181c6801b0034007812d01520b94144804d011612242c3406b825a010c03285930b460132032c00f01522fda021c00f01520192003c005001a052401f81530056050400782e9000e167c045848f0272010c1fd4007801a054c003403f9c22003c0a480a9007e0044174812d012100fe0028599007d01960088bf6807f169c0264007828221840154005800a155403a80070b7a031a003d10100ea00142aa85bd00990016006806b00e60194064803f00fe001c00285f10172283435b80f51fb5001e4c98007137901ce04d89f680d7050c0a9802a80cb003c05480650522023c04080290406035429d4065942601944fc85011415019607683b51fae03d44fc405d83ca078402cd0232066134c79c40338faa2ff4035400f801e472400692c1001e04c401991c9019a42b482792df197e047c16580a0801f016400780b900ba016404d8993135202e403f8065001a1f2c62e8f0300e64d144de8a9f000a3022007c05901720164032809b132626a4506807f0bfe0c7c0558d1f001e25ea04dc143005601d60a9800c80cb0164043405d8a9602149914059804a003202ac97f053201ea01fc5ff04b500360068123007e0152006c059013a003202cc0a700ea02cc02c803f827a049401580a3007e2ff402e4059814e01d4059805580aa0164058802a80b3026c3cb846f00ca0e442de8fd903a6375202ac0a700ea1a4c068809b00b2165c071802b00aa04441fd4059814e01d434a80d1024e04b404d806500b2026c02e802b1082313c03286950d2602e420d8269017a074c6e980cf1b6d02f67cb80cf1fad02e617d846f005501661738059073205340fd409b99c6026c05380d100ea1a4c34a80b901963e6c48e802b108211bc0718c4f017a3f9c0a680ce819704f4092802b0147028c3b8803e8173026c06885971faa028c708802a8137032c7f3843f011e02e404d84a12375032e06589fb0a022832065c0c90195033e0ad85010009032e2ff8fea8173023c66040b1807e028c88082a11fa900fe01f834f0222372201fcfcb007e3742051c20f03c23742032c0651b9606947e240658242074c6e44055805604446db404f80aa013c088820f1bb101566ed8ff303a63fe2027cddd03c23fd2022c04f00aa01140af405d8222083c6e54045841a011202ac121034a36ea027cdb91f4a074c7d44039a15a177200ac039002a37d41078e08802b04440f0902c801b04d402a400b891a0302001c003001603b40ab860e801700ac0318781002a01b40a5800300ba0034027848d0b92015c00580652372021c08b809880cb05cc08e863d05b20382027c02b029602ec094859f0b2e12442a780cf019a01b40da80a30a610036015806d002a000c0a580630f0201dc247848b00ca00d43ea80b105860a54015806d00c61e040a5801500ee123c24580650162000c02e85c90c7a03f401a8edf0586003403c88030bee12b403287d502da01240a2804f01b2032c05c809b01b901e603c80da81bb00ac3c0814b1eca424480b8225153d02c63ea8ce50512190460880c3019a092c28980fb009100d616c85a8802b00540b180630056052c001805d002a02ec3c085bd017612340b3806d00ae15a42b180b1071e1a643209305062a0abc65282d7010622fc438873702c10056015806300ee005460a83b30f3a00cc1b783b50496033406c8048802b00ac03b8015091e4042001c0250056018c01a806d0166002c0a580bb0f0203e4933885d02d2015c24685c902ce05541b9858705e605cc32080ff226220542a08a15000632ec41d824d10b5000e24684fb01e2005c0018233014a2f041e8811b130100d601587810166024c01a8129029616f402b82f90ac603740c1930482ab015c053863d01fa0b640aa8cd518be300a0b4c1290922113c31f828882cf15b49814163812604a202ec02b016a01c481f805d007a27da002c00521d9000e1568002829b05340014161800a09da011c023000502c6058800280430084001414f829e000a0afc21f000504ce002813282bb0014131415b800a1dba0acc005187d0116022800282af00147f84099800a0262005c00b0005054e002846881a7034c0014151800a0a2a060c003000a03020a5c005110105260028c00828f00143df4141800a1f4a09ec005076104ee0028610826b0014424412f8b3a000a093c44b00050496002885e82471e3c0014115800a139a089c0051f81043e0028d04821300146a84107800a308a082cb410005040e00287208203001413f40f98a3e000a07bc3eb000503ce208800281e3001414340efa186000a076c00522dd039e0028f7881c3352c00140df98ae000a06ecd250005035e88e800281ab001486a40d1a132000a062c005062d02ee33e8002816b19dc00140b38d56000a057c671000502a63308002814f197c00140a3800a0cba04ec0050655026e00282aa811300140dd4087800a06fa042c5b70005020e00282a480ff00144e7407b800a274a03bc67b000501d6340800280e719d400140718cf2000a036c00505ed018e0018ec5087a018c75a81d31aad018e0018ec500c600ac33b867b051e304c761853f0a0601a627f89f680c7000c762843d1d6206946ab4061800a039a02fc0052095)))) (q (q (ReplayFast.packedGroup 5 0x4c34c80770016029c04380f9002e05a41e7802908260292009c005000201dc01180b5002200bc933800b010a457c0fd80830d2e060c078833304662f044be850b130100460028001004602d400e400b800a01b4002800100ee00448dc88d90046233405a8147001612649338013268a345c022815b007a006403e902d041a4052009c0050002051c03b800b0932499c248863f002246e446c80e9119a029c0ae806100360bcc02280090b32056c01e801900fa391c106902c8017001400081470022008c07480b5014e106c20c83930042002c34c926725ee060c0ae9289260900460028001004601dc07488cd016a3434237860704ce4bb4061806d02064e7c56b80e125ee086c060849900224142007c873093a126c58c40018072054c002814f02ae03b4043800d00020cc40bd80e7002643e416f802701be18ec2a8810b0552077411d8291001d009e002814f02ae03b40068001002643e409f8087030a0cc434880c10b41004e006814f0292055c07680a70026009c179860f1005009e076819b1841004e002814f010e000419881850d2200340608034800300140068039029e055c076807100021a6431a912b249a48fc1bb82d48003001400680a70d1e000400982d906f60dcc00340138aa2053c07680a70b621af45fe837906ee125c023824a8003053c04380e7014e000400985131dbd004e000800d029e021c0768149021e42b49454001800a0034109814f010e039c0268037004e081c01982df008607ec0ab8ed901da004c35e81a30702107c000802c809b009c02181fb029e021c04b85f48067084c0a78087022e046404c400f801e01340344027800a00e40a78087062a03b40ab804300e2039c03683ab0d32050430780270d7a307c11c825f0302054404a810f0e3a00cc16a404980c635740f08eba808f011c024400f801e383409b8eca809b003c38d8137186d012e02e90408087001401c806d029e03b40ab80430a9601c41d582d50c1e2ff48568c1f0aea120403c4043829e021a01cc00500da029c05d80b301da021c01c80a701761a54349811315ae1a34025849300861242025c0a70c7e0a2416a40398072003201fc28f008e073201cc0a9017602cc04380e701da00fc25191b9007100fe05480bb016603b435e808701ce2b5c0a386950d1a00fc02381cd00860a143ea8048808700140548e5717fa04fa01fc499092644bc0bc80c0805f12642498393018200bc6cd402b80a60302010c0c101e5004618a808501e612642408023029a1cfc060400f809635ca006c06d0009001e002812900ee016a002c00f025e021c0a4800f025a001401f8007001a) (q (ReplayFast.packedGroup 4 0x44043800101da0ed40ab800b039a092c3eb817702f6335c03786990826012417d82c08027146c0a4801300a20c744dc40138022146c00080ed076a1af40ab80ad0026140427f89fb0052006c09d81ce802700447fd40078002024c00180068017004c059800b0002051c04f4005808a001200dc21d0009004e05a8004802301dc002400b80e20012001c00307220e3c12a800b0102039464b400b80ae002c00183910026060c1c7848d000208ec00c809f088a05940084019800a02d48f44013800a000408486070026027c04080af016d002e0bb8d3c800700040058002802f140c00a4013810e005c07c400b8016123400080e9081a233408380130149002e24680011bf60f340bb80a500161114009c5bd00230a9c0f281d300b1002e00080038b7a027a000c005014e000405a80850016004401180130032043405b81730006060c15786990bb20bec04680d30e6e263200cc00500020214008801317f21df403b849300563622009c005000201dc005849102521204002800b000202d403b8c11215a14fc0764011800a002c00080b500ee008c8dc800d002200bc8af8013003205dc08b8119003600ec094401b800a008c05a8699010a07ec04180772372029c209848d0b92029403390a7013202fc62480f8803300140008023016a) (ReplayFast.packedGroup 3 0x7341258d3d02fe0dc400c8699082600c2003c013002a0044003828e802b020400680a9001603bc05d805f0035004e00680a90002007400980ef052203b41da80148027004c00080110126005c0cf8c490266114c027802100f60c744e0402181ea17fc818902b022237e2009c01d001a000400589fb0026009429f885d000e024c07b8c49092604cc0278531040a014418e82571669004e00989f6803b004c27d80f90a0627da00ad0411c1a078481940138a36000407686bd076a004c01f801d09fe005200ec51b028d004e00884ad0002146c07683b50d7a004c28087c7003611ec116822f028a0f440a3804a8037))) (q (ReplayFast.packedGroup 2 0x1631b800d002a0004008800b000a041406b40058c6e003405480070c7e29bc00a81af01ee004c60e80010022020c002800f00aa140c01e8040800b0044000800b001a035c00380830c6e02a431f8a6f08ae01440ad8005072229542824015828e001a009c007002a233401480111586124414780810016) (q (ReplayFast.packedGroup 1 0x12442499237000500060088013001a001c054800b0c6e18fc5378001183a03a400a800502ba022407881010a6202fc10c8009003e031407582f902b1) (ReplayFast.packedGroup 0 0x1a02a400080ef0029000600380110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38847 : (runProg 6 (evenMask 217) (s38847,get4 s38847 0) p38847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7799,(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z5165 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z5988 u68 68),Z1937,Z1937⟩,⟨(R u56 Z2832 56),(R Z6874 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6280,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3120 u122 122),Z7061,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4919 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,Z5492,Z1458,Z1458⟩,⟨(R u63 Z2407 63),Z6616,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R (R Z5675 u100 100) u107 107),Z1712,Z1712⟩,⟨Z2630,(R (R Z6777 u52 52) u68 68),Z2630,Z2630⟩,⟨Z3670,(R Z7633 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4060 u90 90),Z7820,(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5194 u90 90) u93 93),Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z6048,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R Z4391 u93 93),Z296,Z296⟩,⟨Z1222,(R (R Z5388 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2200,Z6408,Z2200,Z2200⟩,⟨(R u63 Z3231 63),(R Z7130 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4971 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u63 Z1566 63),(R (R Z5530 u93 93) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2475 u64 64),Z6688,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3506,Z7283,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R (R Z5721 u107 107) u117 117),Z1771,Z1771⟩,⟨Z2652,(R Z6814 u68 68),Z2652,Z2652⟩,⟨Z3741,Z7698,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u20 20) u84 84),(R Z7846 u52 52),(R u1 Z39 1)⟩,⟨Z1080,Z5236,Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z6128,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6955,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5426 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2262 12),Z6472,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z5003 u107 107),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1634,(R Z5566 u93 93),Z1634,Z1634⟩,⟨Z2507,(R Z6724 u68 68),Z2507,Z2507⟩,⟨Z3579,Z7503,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1825,(R Z5791 u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6835 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3787,(R Z7738 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,Z5285,Z1124,Z1124⟩,⟨(R u56 Z2044 56),Z6208,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),(R Z7000 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4659 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨Z2336,(R Z6552 u28 28),Z2336,Z2336⟩,⟨Z3384,Z7210,Z3384,Z3384⟩⟩,⟨⟨Z647,(R Z5038 u117 117),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u52 52),(R Z6751 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,(R Z7550 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5878,Z1897,Z1897⟩,⟨(R u62 Z2781 62),(R (R Z6854 u52 52) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3840,(R Z7759 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,Z7804,(R u1 Z10 1)⟩,⟨(R Z938 u20 20),(R (R Z5170 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1949,(R Z6004 u68 68),Z1949,Z1949⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6878 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4315 u93 93),Z268,Z268⟩,⟨(R u71 Z1167 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),Z6352,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u62 Z3191 62),Z7088,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5510 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6636,Z2423,Z2423⟩,⟨Z3452,Z7261,Z3452,Z3452⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1735,(R Z5681 u100 100),Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R Z6798 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,(R Z7647 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4086 u107 107),(R Z7825 u52 52),(R u65 Z27 65)⟩,⟨Z1044,(R Z5200 u90 90),Z1044,Z1044⟩,⟨(R Z1976 u110 110),(R Z6064 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),Z6897,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4408 u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R Z5395 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7135 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R Z4979 u100 100),Z519,Z519⟩,⟨(R Z1600 u93 93),(R Z5537 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6708,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3522,(R Z7353 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5095 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5727,Z1788,Z1788⟩,⟨Z2659,(R (R Z6819 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3758,Z7708,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R Z5252 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z6148,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4594 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨Z2297,Z6492,Z2297,Z2297⟩,⟨Z3337,(R Z7168 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z609,Z5007,Z609,Z609⟩,⟨(R u80 Z1640 80),(R Z5587 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),(R (R Z6729 u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7513,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5116 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5817,Z1833,Z1833⟩,⟨Z2731,(R (R Z6840 u28 28) u68 68),Z2731,Z2731⟩,⟨Z3805,(R Z7743 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨Z2052,Z6224,Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7017,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1388,(R Z5473 u107 107),Z1388,Z1388⟩,⟨(R Z2346 u110 110),(R Z6568 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z5052 u117 117),Z652,Z652⟩,⟨(R u1 Z1675 1),Z5627,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2598,(R Z6756 u68 68),Z2598,Z2598⟩,⟨Z3642,(R Z7564 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z864,(R (R Z5140 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1920 u117 117),Z5918,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6859 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3860,(R (R Z7764 u28 28) u52 52),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R Z7810 u52 52),(R u1 Z15 1)⟩,⟨Z956,(R (R Z5176 u20 20) u84 84),Z956,Z956⟩,⟨Z1954,(R Z6016 u68 68),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),Z6884,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z288,Z4342,Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6368,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3199 126),Z7102,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z446,(R Z4950 u90 90),Z446,Z446⟩,⟨(R u126 Z1541 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z6656,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3488,Z7268,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1755 106),(R Z5687 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2642,(R Z6803 u68 68),Z2642,Z2642⟩,⟨Z3719,Z7669,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4121 u20 20) u84 84),Z7829,(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),Z5216,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6903,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4480 u100 100) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R Z5406 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6440,Z2248,Z2248⟩,⟨(R (R Z3315 u120 120) u127 127),Z7147,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4989,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R (R Z5552 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2488,(R Z6715 u68 68),Z2488,Z2488⟩,⟨Z3546,(R Z7357 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5100 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1814 u100 100),(R Z5734 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2663,(R Z6824 u68 68),Z2663,Z2663⟩,⟨Z3763,(R Z7716 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4148 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,Z5262,Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z6168,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4621,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R Z5445 u100 100) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,⟨Z3353,Z7179,Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z5023 u107 107),Z620,Z620⟩,⟨(R u80 Z1644 80),(R Z5593 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2547 121),(R Z6739 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z7524 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5121 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5824 u117 117),Z1871,Z1871⟩,⟨(R Z2740 u61 61),(R (R Z6844 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3827,(R Z7748 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4240 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5316 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),Z6248,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3106,Z7041,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5479 u107 107),Z1392,Z1392⟩,⟨(R u62 Z2358 62),Z6584,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,Z7241,Z3428,Z3428⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5060 u20 20) u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5654 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R Z6761 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3649,(R Z7603 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z5950,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z6864 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,Z7772,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u107 107),Z7814,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1962,Z6029,Z1962,Z1962⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6889,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4380 u93 93),Z292,Z292⟩,⟨(R u56 Z1197 56),(R Z5368 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6384,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7121,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4959,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,(R (R Z5525 u93 93) u100 100),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),Z6676,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3500,Z7274,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1761 u100 100),(R (R Z5698 u100 100) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2646,(R (R Z6808 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3735,(R Z7692 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7835 u52 52),Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5224 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6910,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4518 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5422 u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2252 12),(R Z6456 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3320,Z7155,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z550 12),(R Z4996 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),(R Z6720 u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3568,(R Z7381 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1819,(R Z5743 u117 117),Z1819,Z1819⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6831 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3780,(R Z7734 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4164 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5278 u107 107),Z1118,Z1118⟩,⟨(R u56 Z2036 56),Z6188,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3032 57),(R Z6994 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4630,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R (R Z5450 u100 100) u117 117),Z1369,Z1369⟩,⟨(R Z2318 u61 61),Z6532,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,Z7185,Z3376,Z3376⟩⟩,⟨⟨Z626,Z5030,Z626,Z626⟩,⟨(R u80 Z1651 80),Z5600,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2581 u52 52),(R Z6744 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5839 u117 117),Z1888,Z1888⟩,⟨Z2772,(R Z6849 u68 68),Z2772,Z2772⟩,⟨Z3832,(R (R Z7752 u28 28) u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4267 u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5325 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3116,Z7048,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4914 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5484 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2370 u42 42),(R Z6596 u52 52),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3437,(R Z7248 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5065 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1700 65),(R (R Z5659 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u122 122),(R Z6772 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3661,Z7614,Z3661,Z3661⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5968 u68 68),Z1928,Z1928⟩,⟨(R u56 Z2826 56),(R Z6868 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3874,Z7787,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7800,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5166 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1945,(R (R Z5992 u28 28) u68 68),Z1945,Z1945⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6875 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5341 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6284,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3121 u122 122),(R Z7066 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5495 u117 117),Z1459,Z1459⟩,⟨(R u63 Z2413 63),Z6620,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,(R (R Z7255 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5071 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1715,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1715,Z1715⟩,⟨Z2631,(R Z6794 u68 68),Z2631,Z2631⟩,⟨Z3674,Z7634,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4064,(R Z7821 u52 52),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z5196 u90 90) u100 100),Z1032,Z1032⟩,⟨(R Z1972 u110 110),Z6052,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R Z4392 u93 93),Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z5390 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,(R Z6412 u28 28),Z2206,Z2206⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7132 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4973 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u63 Z1568 63),(R Z5534 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6692,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3517,Z7284,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5091 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5723 u107 107),Z1773,Z1773⟩,⟨Z2655,(R Z6815 u68 68),Z2655,Z2655⟩,⟨Z3742,(R Z7703 u52 52),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7848 u52 52),(R u1 Z40 1)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z6132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5427 u93 93) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),Z6476,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3328,Z7164,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z5004,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u80 Z1635 80),(R (R Z5568 u93 93) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2509 57),(R Z6725 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7508,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1827,(R (R Z5792 u107 107) u117 117),Z1827,Z1827⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6836 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3789,(R Z7740 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4181 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R Z5288 u117 117),Z1125,Z1125⟩,⟨(R u56 Z2047 56),Z6212,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3059 121),Z7009,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5458,Z1378,Z1378⟩,⟨(R Z2342 u110 110),(R Z6556 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,Z7211,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),Z5040,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5617 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,(R Z6753 u68 68),Z2589,Z2589⟩,⟨Z3619,Z7557,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5898,Z1899,Z1899⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6856 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3854,(R Z7760 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R Z7806 u52 52),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R Z5172 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1950,(R Z6008 u68 68),Z1950,Z1950⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6879 u52 52) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4316 u93 93),Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5355 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2166 106),Z6356,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7090,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4941 u90 90),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5512 u93 93) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,Z6644,Z2429,Z2429⟩,⟨Z3454,Z7262,Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z705,Z705⟩,⟨(R u106 Z1743 106),(R Z5682 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2635 u52 52),(R Z6799 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,(R Z7651 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4088 u107 107),Z7826,(R u65 Z28 65)⟩,⟨Z1046,(R Z5206 u90 90),Z1046,Z1046⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),Z6898,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4415 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5397 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2213,Z6428,Z2213,Z2213⟩,⟨(R u126 Z3302 126),Z7138,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z531,(R Z4982 u107 107),Z531,Z531⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2485,(R Z6712 u52 52),Z2485,Z2485⟩,⟨Z3524,(R Z7354 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5096 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5728 u117 117),Z1790,Z1790⟩,⟨Z2660,(R Z6821 u68 68),Z2660,Z2660⟩,⟨Z3759,Z7713,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5256 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6149,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6980 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4595 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨Z2299,(R Z6496 u28 28),Z2299,Z2299⟩,⟨Z3339,(R Z7170 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z612,(R Z5008 u117 117),Z612,Z612⟩,⟨Z1641,(R (R Z5589 u100 100) u107 107),Z1641,Z1641⟩,⟨(R u121 Z2535 121),(R Z6731 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7515,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5818,Z1836,Z1836⟩,⟨Z2732,(R (R Z6841 u28 28) u68 68),Z2732,Z2732⟩,⟨Z3806,(R Z7744 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5299 u117 117),Z1129,Z1129⟩,⟨Z2058,Z6232,Z2058,Z2058⟩,⟨(R (R Z3094 u28 28) u64 64),Z7018,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4906 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R Z5474 u107 107),Z1389,Z1389⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨Z3424,Z7231,Z3424,Z3424⟩⟩,⟨⟨Z657,(R (R (R Z5057 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5628 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2599,(R Z6757 u68 68),Z2599,Z2599⟩,⟨Z3644,(R Z7590 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z873,(R (R Z5141 u20 20) u84 84),Z873,Z873⟩,⟨(R Z1921 u117 117),Z5926,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6860 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,(R Z7765 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3903 u20 20) u84 84),Z7811,(R u1 Z16 1)⟩,⟨Z958,(R (R Z5178 u20 20) u84 84),Z958,Z958⟩,⟨Z1956,(R Z6020 u68 68),Z1956,Z1956⟩,⟨(R (R Z2877 u117 117) u127 127),Z6885,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4344,Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5365 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6372,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z7107,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4954 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1542 126),(R Z5519 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6664,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3489,(R Z7270 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1756 106),(R (R Z5689 u100 100) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2643,(R (R Z6804 u52 52) u68 68),Z2643,Z2643⟩,⟨Z3722,(R Z7671 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4122 u20 20) u84 84),(R Z7830 u52 52),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6084,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6905,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4483 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5418 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2249 12),(R Z6444 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4991 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5553 u93 93) u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2489 80),(R Z6717 u68 68),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R (R Z7360 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5736,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2664,(R Z6825 u68 68),Z2664,Z2664⟩,⟨Z3775,Z7723,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5263,Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6990 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z334,Z4623,Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5446 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6516,Z2310,Z2310⟩,⟨Z3372,Z7181,Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z5025 u107 107) u117 117),Z621,Z621⟩,⟨(R u80 Z1646 80),(R (R Z5594 u100 100) u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2548 121),(R Z6740 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7526 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5122 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,Z5826,Z1876,Z1876⟩,⟨(R Z2741 u61 61),(R (R Z6845 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3828,(R Z7749 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R Z4256 u90 90),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6252,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3107,(R Z7043 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4910 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z6588,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z7243,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5655 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u122 122),(R (R Z6762 u52 52) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5146 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R Z5956 u68 68),Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z6865 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,Z7777,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4049 u20 20) u84 84),(R Z7815 u52 52),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5185 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,Z6032,Z1963,Z1963⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6890,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4385 u93 93) u107 107),Z293,Z293⟩,⟨(R u56 Z1202 56),(R Z5371 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,Z6392,Z2194,Z2194⟩,⟨(R u63 Z3228 63),Z7123,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4960,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,(R (R Z5526 u93 93) u100 100),Z1554,Z1554⟩,⟨Z2454,Z6677,Z2454,Z2454⟩,⟨Z3501,Z7275,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1765,(R (R Z5703 u100 100) u117 117),Z1765,Z1765⟩,⟨Z2647,(R Z6810 u68 68),Z2647,Z2647⟩,⟨Z3737,(R Z7693 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7838 u52 52),(R u1 Z36 1)⟩,⟨Z1076,(R Z5230 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6108,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6912,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4521,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5423 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6460,Z2259,Z2259⟩,⟨Z3321,(R Z7156 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z555 12),(R Z4997 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),(R (R Z6721 u28 28) u68 68),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3570,(R Z7390 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6832 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,(R Z7735 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4168 u20 20) u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1119,(R Z5279 u107 107),Z1119,Z1119⟩,⟨(R u56 Z2038 56),Z6192,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3033 57),(R Z6995 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4635 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5452 u100 100),Z1372,Z1372⟩,⟨(R Z2319 u61 61),(R Z6536 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨Z629,Z5031,Z629,Z629⟩,⟨(R u80 Z1652 80),Z5602,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2582 u52 52),(R Z6745 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,Z7542,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5843 u117 117),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6851 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3833,(R Z7753 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3117,Z7049,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4915 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5488,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3439,(R Z7250 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5066 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1701 65),(R Z5661 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6774 u68 68),Z2613,Z2613⟩,⟨Z3663,(R Z7616 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5976 u68 68),Z1931,Z1931⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6869 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3875,(R Z7794 u52 52),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R Z7801 u52 52),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5167 u20 20) u84 84),Z917,Z917⟩,⟨Z1946,(R Z5996 u68 68),Z1946,Z1946⟩,⟨(R u63 Z2836 63),(R (R Z6876 u52 52) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z247,(R Z4284 u90 90),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6288 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u122 122),Z7083,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4929,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5499 u117 117),Z1461,Z1461⟩,⟨(R u63 Z2415 63),Z6628,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3447,(R Z7256 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1724,(R (R Z5678 u100 100) u107 107),Z1724,Z1724⟩,⟨Z2632,(R Z6795 u68 68),Z2632,Z2632⟩,⟨Z3675,Z7639,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4067 u93 93),Z7823,(R u65 Z25 65)⟩,⟨Z1038,(R Z5197 u90 90),Z1038,Z1038⟩,⟨(R Z1974 u110 110),Z6056,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R Z4402 u93 93),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5391 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7133 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4975 u93 93) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u63 Z1569 63),(R Z5535 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6700,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3519,(R Z7285 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,Z5725,Z1779,Z1779⟩,⟨Z2657,(R (R Z6816 u52 52) u68 68),Z2657,Z2657⟩,⟨Z3756,Z7705,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7849 u52 52),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z5249 u100 100) u107 107),Z1083,Z1083⟩,⟨(R u71 Z2012 71),Z6136,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4590 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z5429 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6484,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3333,(R Z7165 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨Z1637,(R (R Z5577 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z6726 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7510 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1829,(R (R Z5798 u107 107) u117 117),Z1829,Z1829⟩,⟨Z2722,(R (R Z6837 u52 52) u68 68),Z2722,Z2722⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,Z5290,Z1126,Z1126⟩,⟨Z2048,Z6216,Z2048,Z2048⟩,⟨Z3071,Z7011,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R Z4715 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z5460 u117 117),Z1381,Z1381⟩,⟨(R Z2344 u110 110),(R Z6560 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),(R Z5043 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5620 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,(R (R Z6754 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3620,(R Z7559 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5902,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6857 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3858,(R (R Z7761 u28 28) u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,Z7808,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R (R Z5173 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,(R Z6012 u68 68),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6881 u52 52) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z270,(R Z4334 u107 107),Z270,Z270⟩,⟨(R u71 Z1171 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),Z6360,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3195 126),Z7091,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R Z4944 u90 90),Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,(R Z6648 u52 52),Z2431,Z2431⟩,⟨Z3456,Z7265,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5683 u100 100) u117 117),Z1744,Z1744⟩,⟨(R Z2638 u52 52),(R Z6801 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3716,Z7660,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4091,Z7827,(R u65 Z29 65)⟩,⟨Z1047,Z5211,Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6072,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z6899 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4434 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,Z6432,Z2242,Z2242⟩,⟨(R u126 Z3303 126),Z7141,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4985,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5540 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2486,(R Z6713 u68 68),Z2486,Z2486⟩,⟨Z3534,(R Z7355 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5097 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨Z2661,(R Z6822 u68 68),Z2661,Z2661⟩,⟨Z3760,Z7714,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4145 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5259 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6152,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4603 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2304,Z6500,Z2304,Z2304⟩,⟨Z3341,(R Z7172 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z615,Z5010,Z615,Z615⟩,⟨(R u80 Z1642 80),(R Z5590 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2541 121),(R Z6735 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7518,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5119 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),(R Z5819 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2735,(R (R Z6842 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3823,(R Z7745 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4204,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z6240,Z2071,Z2071⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7027,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4907 u20 20) u84 84) u93 93),Z387,Z387⟩,⟨Z1390,(R Z5475 u107 107),Z1390,Z1390⟩,⟨(R u62 Z2351 62),Z6576,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z7234,Z3425,Z3425⟩⟩,⟨⟨Z659,(R (R Z5058 u20 20) u84 84),Z659,Z659⟩,⟨(R u1 Z1678 1),(R Z5639 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2602,(R Z6759 u68 68),Z2602,Z2602⟩,⟨Z3645,(R Z7592 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z882,(R (R Z5142 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1922 u117 117),Z5934,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2792 62),(R (R Z6861 u52 52) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,(R (R Z7766 u28 28) u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3907,Z7812,(R u1 Z17 1)⟩,⟨Z961,(R (R (R Z5179 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨Z1957,(R (R Z6024 u52 52) u68 68),Z1957,Z1957⟩,⟨(R u56 Z2881 56),Z6887,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z290,(R (R Z4375 u93 93) u100 100),Z290,Z290⟩,⟨Z1182,(R Z5366 u90 90),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),Z6376,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3203 126),Z7114,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z454 12),Z4955,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u126 Z1546 126),(R (R Z5521 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R Z6668 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,Z7272,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5691 u100 100),Z1757,Z1757⟩,⟨Z2644,(R Z6806 u68 68),Z2644,Z2644⟩,⟨Z3724,(R Z7688 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4123 u20 20) u84 84),(R Z7832 u52 52),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5220,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6906,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4486 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R (R Z5419 u93 93) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4993 u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1606,Z1606⟩,⟨(R u80 Z2490 80),(R Z6718 u68 68),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3564,Z7367,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5739 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2665,(R (R Z6827 u52 52) u68 68),Z2665,Z2665⟩,⟨Z3776,Z7727,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4160 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5264 u117 117),Z1113,Z1113⟩,⟨Z2024,Z6180,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6992 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5447 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z5027 u107 107),Z623,Z623⟩,⟨(R u80 Z1649 80),(R Z5596 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2560,(R Z6741 u68 68),Z2560,Z2560⟩,⟨Z3611,(R Z7528 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5828 u117 117),Z1879,Z1879⟩,⟨(R Z2743 u61 61),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3829,(R Z7750 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4260 u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5319 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6256 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3114,Z7044,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,Z5482,Z1427,Z1427⟩,⟨(R u62 Z2364 62),Z6589,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3432,Z7244,Z3432,Z3432⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5062 u20 20) u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5657 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u122 122),(R (R Z6769 u28 28) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3656,Z7607,Z3656,Z3656⟩⟩,⟨⟨Z897,(R (R (R Z5157 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨Z1926,(R Z5960 u68 68),Z1926,Z1926⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6866 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3868,Z7778,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4051 u20 20) u84 84),Z7818,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z6036,Z1966,Z1966⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6891 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4387 u93 93) u107 107),Z294,Z294⟩,⟨(R Z1203 u20 20),(R (R Z5382 u90 90) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,Z6400,Z2196,Z2196⟩,⟨(R u63 Z3229 63),Z7124,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z493,(R (R Z4967 u93 93) u100 100),Z493,Z493⟩,⟨(R u63 Z1557 63),(R (R Z5527 u93 93) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2456,Z6680,Z2456,Z2456⟩,⟨Z3503,(R Z7276 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1767,(R Z5717 u107 107),Z1767,Z1767⟩,⟨Z2648,(R Z6811 u68 68),Z2648,Z2648⟩,⟨Z3738,(R (R Z7695 u28 28) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4130 u20 20) u84 84),Z7843,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5231 u93 93) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6120,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6913,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4523,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5424 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2260 12),Z6464,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4998 u100 100) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5561 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2500 80),(R Z6722 u68 68),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3572,(R Z7393 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6833 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3784,(R Z7736 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u20 20) u84 84),Z88,Z88⟩,⟨Z1121,(R (R Z5281 u107 107) u117 117),Z1121,Z1121⟩,⟨Z2041,(R Z6196 u28 28),Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R Z6996 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4636 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5455 u107 107),Z1373,Z1373⟩,⟨(R Z2321 u61 61),(R Z6544 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨Z632,(R Z5032 u117 117),Z632,Z632⟩,⟨Z1654,Z5603,Z1654,Z1654⟩,⟨(R Z2584 u52 52),(R (R Z6746 u52 52) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5858 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2777 62),(R Z6852 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R Z7754 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z6272,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3118 u122 122),(R Z7051 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4916 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6604,Z2402,Z2402⟩,⟨Z3441,(R Z7252 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z683,(R (R Z5067 u20 20) u84 84),Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z6775 u68 68),Z2626,Z2626⟩,⟨Z3665,Z7623,Z3665,Z3665⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1935,(R Z5980 u68 68),Z1935,Z1935⟩,⟨(R u56 Z2828 56),(R Z6870 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3876,(R Z7796 u52 52),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7802,(R u1 Z7 1)⟩,⟨Z932,(R (R (R Z5168 u20 20) u84 84) u117 117),Z932,Z932⟩,⟨Z1948,(R Z6000 u68 68),Z1948,Z1948⟩,⟨(R u63 Z2839 63),(R Z6877 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z267,(R Z4307 u90 90),Z267,Z267⟩,⟨(R u71 Z1165 71),(R Z5344 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6292,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7084,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4933 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R (R Z5509 u93 93) u100 100),Z1464,Z1464⟩,⟨(R u63 Z2417 63),Z6632,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3449,Z7258,Z3449,Z3449⟩⟩,⟨⟨Z695,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z695,Z695⟩,⟨(R Z1734 u42 42),(R Z5680 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2633,(R (R Z6796 u28 28) u68 68),Z2633,Z2633⟩,⟨Z3677,(R Z7641 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4068 u93 93),Z7824,(R u65 Z26 65)⟩,⟨Z1041,(R (R Z5199 u90 90) u107 107),Z1041,Z1041⟩,⟨(R Z1975 u110 110),Z6060,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z6896,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4407 u93 93) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5392 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7134 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4977 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1574,(R Z5536 u93 93),Z1574,Z1574⟩,⟨(R (R Z2479 u16 16) u64 64),Z6705,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3521,(R Z7288 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5094 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z5726,Z1787,Z1787⟩,⟨Z2658,(R Z6818 u68 68),Z2658,Z2658⟩,⟨Z3757,Z7707,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4139 u20 20) u84 84),(R Z7851 u52 52),(R u1 Z42 1)⟩,⟨Z1088,(R Z5251 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6144,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6973,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4592 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5431 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z6488 u52 52),Z2295,Z2295⟩,⟨Z3335,Z7167,Z3335,Z3335⟩⟩,⟨⟨Z606,Z5006,Z606,Z606⟩,⟨(R u80 Z1638 80),(R (R Z5582 u93 93) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),(R Z6727 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7512 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R (R Z5115 u20 20) u84 84) u100 100),Z811,Z811⟩,⟨Z1831,(R Z5800 u107 107),Z1831,Z1831⟩,⟨Z2729,(R (R Z6839 u28 28) u68 68),Z2729,Z2729⟩,⟨Z3803,(R Z7742 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R u56 Z2049 56),Z6220,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7012,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4904 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R Z2345 u110 110),(R (R Z6564 u28 28) u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z7222,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),(R Z5047 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1674 1),Z5626,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z6755 u68 68),Z2596,Z2596⟩,⟨Z3635,(R Z7562 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z859,(R (R (R Z5139 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1919,Z5906,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6858 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3859,(R Z7763 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,Z7809,(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5174 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨Z1953,(R Z6013 u68 68),Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6883 u52 52) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z271,Z4340,Z271,Z271⟩,⟨(R u71 Z1172 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),(R Z6364 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3197 126),Z7100,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4946 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6652,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1746 106),(R Z5685 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2640,(R Z6802 u68 68),Z2640,Z2640⟩,⟨Z3718,Z7668,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R Z7828 u52 52),(R u65 Z30 65)⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4478 u100 100) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5404 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2247,Z6436,Z2247,Z2247⟩,⟨(R u126 Z3306 126),Z7145,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4986,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5551 u93 93) u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2487 80),(R Z6714 u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5732,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2662,(R Z6823 u68 68),Z2662,Z2662⟩,⟨Z3762,Z7715,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4147 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6160,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z5443 u100 100),Z1361,Z1361⟩,⟨Z2306,Z6508,Z2306,Z2306⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z618,(R Z5021 u107 107),Z618,Z618⟩,⟨Z1643,(R Z5592 u100 100),Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,(R Z7520 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5120 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1844 u52 52),Z5821,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2738,(R (R Z6843 u28 28) u68 68),Z2738,Z2738⟩,⟨Z3826,(R (R Z7746 u28 28) u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4218 u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1135 7),(R (R Z5315 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6244,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3105,Z7037,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4908 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5477 u107 107) u117 117),Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z6580,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z661,(R (R (R Z5059 u20 20) u84 84) u93 93),Z661,Z661⟩,⟨(R u65 Z1689 65),(R Z5643 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6760 u68 68),Z2605,Z2605⟩,⟨Z3647,(R (R Z7595 u28 28) u52 52),Z3647,Z3647⟩⟩,⟨⟨Z884,(R (R Z5143 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1923 u117 117),Z5942,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6863 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,(R (R Z7768 u28 28) u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3931,(R Z7813 u52 52),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R Z5181 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,(R Z6028 u68 68),Z1960,Z1960⟩,⟨(R u56 Z2888 56),Z6888,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z291,(R (R Z4376 u93 93) u100 100),Z291,Z291⟩,⟨(R u56 Z1191 56),(R Z5367 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6380,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3208 126),(R Z7118 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4958,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5524 u93 93) u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6672,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3498,Z7273,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1758 106),(R Z5696 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2645,(R Z6807 u68 68),Z2645,Z2645⟩,⟨Z3733,(R Z7690 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4124 u20 20) u84 84),Z7834,(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5223 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z6907 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4499 u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5420 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2251 12),Z6452,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3319,Z7154,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z548 12),(R Z4994 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5557 u93 93) u107 107),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2497,(R Z6719 u68 68),Z2497,Z2497⟩,⟨Z3566,(R Z7375 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1817 u107 107),Z5741,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,(R (R Z6829 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3778,(R Z7733 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6993 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R Z5448 u100 100),Z1368,Z1368⟩,⟨(R Z2316 u61 61),(R Z6528 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,Z7184,Z3375,Z3375⟩⟩,⟨⟨Z625,Z5029,Z625,Z625⟩,⟨Z1650,(R Z5599 u107 107),Z1650,Z1650⟩,⟨Z2570,(R Z6743 u68 68),Z2570,Z2570⟩,⟨Z3613,Z7539,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5125 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5833 u117 117),Z1885,Z1885⟩,⟨(R Z2744 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3830,(R Z7751 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5320 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6260,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3115,Z7046,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4913 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5483,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2368 62),Z6592,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1698 65),(R Z5658 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),(R Z6771 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3658,Z7613,Z3658,Z3658⟩⟩,⟨⟨Z909,(R (R (R Z5158 u20 20) u84 84) u107 107),Z909,Z909⟩,⟨Z1927,(R Z5964 u68 68),Z1927,Z1927⟩,⟨Z2825,(R (R Z6867 u52 52) u68 68),Z2825,Z2825⟩,⟨Z3873,(R Z7780 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4052 u20 20) u84 84),Z7819,(R u65 Z22 65)⟩,⟨Z969,(R Z5193 u90 90),Z969,Z969⟩,⟨Z1969,Z6040,Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6892,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4390 u93 93),Z295,Z295⟩,⟨Z1210,(R (R Z5383 u90 90) u107 107),Z1210,Z1210⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨(R u63 Z3230 63),(R Z7126 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4968 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u63 Z1560 63),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,(R Z6684 u52 52),Z2459,Z2459⟩,⟨Z3505,Z7279,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5089 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1768,(R Z5720 u107 107),Z1768,Z1768⟩,⟨Z2649,(R Z6813 u68 68),Z2649,Z2649⟩,⟨Z3739,(R Z7696 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4131 u20 20) u84 84),(R Z7844 u52 52),(R u1 Z38 1)⟩,⟨Z1079,(R Z5233 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6124,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4524,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1296,(R Z5425 u93 93),Z1296,Z1296⟩,⟨(R u12 Z2261 12),Z6468,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3325,(R Z7161 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5000 u100 100),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5562 u93 93) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R Z6723 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3575,(R Z7502 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1823,(R Z5790 u107 107),Z1823,Z1823⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6834 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3786,(R Z7737 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4172 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5283 u107 107),Z1123,Z1123⟩,⟨(R u56 Z2042 56),Z6200,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3046 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨Z2334,(R Z6548 u28 28),Z2334,Z2334⟩,⟨Z3382,Z7208,Z3382,Z3382⟩⟩,⟨⟨(R Z646 u93 93),Z5034,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z5604 u117 117),Z1659,Z1659⟩,⟨Z2585,(R Z6750 u68 68),Z2585,Z2585⟩,⟨Z3617,Z7548,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5864 u117 117),Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R Z6853 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3839,(R (R Z7757 u28 28) u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6276,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3119 u122 122),Z7055,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5490 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2404 63),Z6612,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R Z7253 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R Z5068 u20 20) u84 84),Z684,Z684⟩,⟨(R u65 Z1704 65),(R (R Z5673 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6776 u68 68),Z2629,Z2629⟩,⟨Z3668,(R Z7625 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1936,(R Z5984 u68 68),Z1936,Z1936⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6872 u52 52) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3877,Z7798,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38847 ok38847)
