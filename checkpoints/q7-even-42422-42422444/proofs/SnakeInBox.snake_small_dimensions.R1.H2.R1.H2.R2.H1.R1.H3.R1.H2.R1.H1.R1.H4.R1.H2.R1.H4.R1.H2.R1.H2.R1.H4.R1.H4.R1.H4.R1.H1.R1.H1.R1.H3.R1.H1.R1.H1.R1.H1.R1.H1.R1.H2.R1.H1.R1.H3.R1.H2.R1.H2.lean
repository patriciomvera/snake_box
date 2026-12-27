import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31745 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102266661453876) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8265096207105371308084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 9150621011627589025888) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 131956025983066) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 116555346772022) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1130534357749841932) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 10182836931262867980292) (lf 8486457122796149047324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 9372062984415078187066) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862863) (lf 1130525563669954602) (lf 140202833862863) (lf 140202833862863)) (lf 3211591)) (node (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 8855473095452583051340) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108012517094375590) (lf 7969714092754625363980) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026932874287022156))) (node (node (node (lf 1597575) (lf 14630469686) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 8855446060660679245876) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 9372063007504822370404) (lf 13758980237) (lf 13758980237)) (node (lf 2040053) (lf 8191210146121038413866) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 136354877866086) (lf 647179) (lf 647179)) (node (lf 8781505959783715651750) (lf 1144037459110920246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734747664404) (lf 1103512760522489876) (lf 46734747664404) (lf 46734747664404)) (lf 3244301)) (node (node (lf 3691241495) (lf 1035913683316555804) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 981890278997311552) (lf 1531963) (lf 1531963)) (node (lf 15101321433) (lf 1130512370872401982) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 1008894837821505680) (lf 1026915280154820652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 8486511196778003169364) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 6493992585651732906004) (lf 16175177957) (lf 16175177957)) (lf 1008926172358901850))) (node (node (node (lf 10000343173) (lf 136351925076026) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 9372026952319524274228) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695947) (lf 1130491476527284232) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 122058139566174) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 7822284280641524072506) (lf 16174686381) (lf 16174686381)) (node (lf 531476438982475846) (lf 1130496975696117792) (lf 531476438982475846) (lf 531476438982475846)) (lf 3178785)) (node (node (lf 119857371906194) (lf 8855247897879028072492) (lf 119857371906194) (lf 119857371906194)) (node (lf 69823216705591) (lf 8855473088855513284672) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (lf 16107233392)) (node (node (lf 15235080355) (lf 981883680853508148) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1144030862041235540) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324271) (lf 101165136936982) (lf 69826438324271) (lf 69826438324271)) (lf 1080990363466727526))) (node (node (node (lf 1122313) (lf 13691076684) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 105560230330422) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 1103464381473275916) (lf 1974477) (lf 1974477)) (node (lf 2056429) (lf 8781650082664010203198) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1144000075715231772) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 9371927876426256826426) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 1130534359360454692) (lf 51683154083914) (lf 51683154083914)) (lf 3244331)) (node (node (lf 2214846487) (lf 7822284272944942678060) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287591070) (lf 9371900864724097204300) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135)) (lf 981883683873701940)) (node (node (lf 125906229436579) (lf 8412580087702768582708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1777861) (lf 8855473103149164445786) (lf 1777861) (lf 1777861)) (node (lf 62129856913457) (lf 8781650066171335786528) (lf 62129856913457) (lf 62129856913457)) (lf 139648446742556)))) (node (node (node (node (lf 286727) (lf 119858847760436) (lf 286727) (lf 286727)) (node (lf 1035923583015338118) (lf 8855392017465150701620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532354) (lf 1144037459111002208) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007219) (lf 7453376409769309945894) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1008926169741606966) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 117110136283283) (lf 9371900838335818137628) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 9150503900445091135552) (lf 34638307680279) (lf 34638307680279)) (node (lf 1144037465621479630) (lf 1130507971886301232) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195211)) (node (node (lf 10625612834976808796176) (lf 9371900847131911159852) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7969759128750899150860) (lf 66527500755045) (lf 66527500755045)) (lf 1117004866834595916))) (node (node (node (lf 873787397950718084) (lf 868406) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882259080) (lf 1026919678201331764) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480325) (lf 9150666050922397696102) (lf 15906480325) (lf 15906480325)) (node (lf 2023543) (lf 7969849220534656024624) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 17046683754) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 1117018059967332406) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 1130494776001740822) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 10134634630) (lf 1116978477548781596) (lf 10134634630) (lf 10134634630)) (node (lf 3959832618) (lf 8412724209487914467392) (lf 3959832618) (lf 3959832618)) (node (lf 123709958062240) (lf 1130534361105285182) (lf 123709958062240) (lf 123709958062240)) (lf 12080021515)) (node (node (lf 1008911880453062800) (lf 1035922479409578028) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953940565911115702276) (lf 9371954912317672259668) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676909) (lf 7453250299084138692628) (lf 15906676909) (lf 15906676909)) (lf 1144034161180262490))) (node (node (node (lf 11074183301) (lf 119859653066816) (lf 11074183301) (lf 11074183301)) (node (lf 102266125508770) (lf 981886979388424246) (lf 102266125508770) (lf 102266125508770)) (node (lf 13893198023) (lf 1130496974085505032) (lf 13893198023) (lf 13893198023)) (node (lf 66528440295513) (lf 8191237178713918963774) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3288473609) (lf 7822230220953321111580) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 864793390150582330) (lf 12953460881) (lf 12953460881)) (node (lf 8120967257) (lf 1130512368859136032) (lf 8120967257) (lf 8120967257)) (lf 3178789)) (node (node (lf 1286173) (lf 981879282806997036) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 1116998268758081600) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139018789) (lf 7969714090555602108424) (lf 57731139018789) (lf 57731139018789)) (lf 17046757502)) (node (node (lf 1351717) (lf 1080962874132054068) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8412724223781565628506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 8191210135125922136086) (lf 132507192058031) (lf 132507192058031)) (lf 98966515908636))) (node (node (node (lf 145136138895364) (lf 119860995244116) (lf 145136138895364) (lf 145136138895364)) (node (lf 130304007577741) (lf 954875276826345526) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174915729) (lf 1103473177566429196) (lf 16174915729) (lf 16174915729)) (node (lf 69826438225983) (lf 909835983359918150) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 9371783744745506291740) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 8486529196882861523002) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1126021967331868874) (lf 138001058676774) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260721)) (node (node (lf 6375596055) (lf 9150449846254446313516) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 9150566957436944203852) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365607) (lf 6493920523659648335884) (lf 61029808365607) (lf 61029808365607)) (lf 119855827861558)) (node (node (lf 12148056197) (lf 9150449850652492824628) (lf 12148056197) (lf 12148056197)) (node (lf 118760544960648) (lf 1117012562409242714) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584153648) (lf 855785095276511268) (lf 7584153648) (lf 7584153648)) (lf 105564659515436)))) (node (node (node (node (lf 548899) (lf 12080463924) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 8412697181293080428596) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1035953265735155812) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8191327237512327004198) (lf 2023603) (lf 2023603))) (node (node (lf 918820095555379332) (lf 139653010145376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819243183) (lf 1080983764853276726) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 117110136283269) (lf 8855446047466539712540) (lf 117110136283269) (lf 117110136283269)) (node (lf 531458844581576742) (lf 8486457142587358347328) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1144037465621381278) (lf 1130525564072607792) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3228009)) (node (node (lf 106113677910173) (lf 9150566939844758159404) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 8265123246295321624660) (lf 15235326147) (lf 15235326147)) (node (lf 1621361843598311524) (lf 7231979437793722482700) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1008922871206674439))) (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1035926877456089140) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1144046255204073578) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 104465953521726) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 6641602571436743295004) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1117019159478976566) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1130507970141470742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 12550643859) (lf 810742494550982700) (lf 12550643859) (lf 12550643859)) (node (lf 12550824107) (lf 9150593972437638709312) (lf 12550824107) (lf 12550824107)) (node (lf 7181492323) (lf 138001997692998) (lf 7181492323) (lf 7181492323)) (lf 13691314252)) (node (node (lf 6644080675) (lf 1080958476085968940) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 999900282278887444) (lf 62129856929895) (lf 62129856929895)) (lf 1035953267681312868))) (node (node (node (lf 73735) (lf 12885770304) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1080966172666970166) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1130507969201946632) (lf 16040714439) (lf 16040714439)) (node (lf 8121024600) (lf 8191246185913173721150) (lf 8121024600) (lf 8121024600))) (node (node (lf 11879456909) (lf 8855247889082935050268) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 8412670162993851039802) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885013) (lf 1130534359092019232) (lf 16711885013) (lf 16711885013)) (lf 3162407)) (node (node (lf 1946320908) (lf 94565113970732) (lf 1946320908) (lf 1946320908)) (node (lf 140200686117039) (lf 9372062987713613070400) (lf 140200686117039) (lf 140200686117039)) (node (lf 57181383196708) (lf 7969849198544423469064) (lf 57181383196708) (lf 57181383196708)) (lf 918828887084204043)) (node (node (lf 55528357404677) (lf 8412553066105004310580) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503777987) (lf 9150593986731289870426) (lf 15503777987) (lf 15503777987)) (node (lf 140203773452463) (lf 8191327228716233981974) (lf 140203773452463) (lf 140203773452463)) (lf 116558702215196))) (node (node (node (lf 106507) (lf 14227947604) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 112157300195382) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079569) (lf 138001058463756) (lf 16175079569) (lf 16175079569)) (node (lf 69826371108926) (lf 8781650096957661364312) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 29140413874196) (lf 9371972912422530613306) (lf 29140413874196) (lf 29140413874196)) (node (lf 8523620447) (lf 1130525563401519142) (lf 8523620447) (lf 8523620447)) (lf 3277119)) (node (node (lf 12819112095) (lf 8486421102795223040044) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 8855446073854818779212) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 7305577262904345001996) (lf 127008828350631) (lf 127008828350631)) (lf 918836583665713163)) (node (node (lf 125906229502117) (lf 8265060178308352278580) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 9372063002007264231514) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124990128) (lf 828755801064947750) (lf 132507124990128) (lf 132507124990128)) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 12482723894) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 9371927873127721943092) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 1117018059967381604) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 972878685991010346) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 136354743648356) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 1035951066443415606) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1103489670777962516) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 954862087049461892) (lf 1026906484061798428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 9371900858127027437632) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510329944) (lf 138001998348358) (lf 6510329944) (lf 6510329944)) (lf 3309935)) (node (node (lf 123705863938193) (lf 8855446056262632734764) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 8855419056655101018196) (lf 14161633475) (lf 14161633475)) (node (lf 60480320979018) (lf 828750302298767380) (lf 60480320979018) (lf 60480320979018)) (lf 116557293109332))) (node (node (node (lf 4630618117) (lf 125356808634426) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1080962874132480052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1103463281693196296) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 1071965575314260038) (lf 974951) (lf 974951))) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 139646433312822) (lf 16174686383) (lf 16174686383)) (node (lf 6376071191) (lf 137998776467478) (lf 6376071191) (lf 6376071191)) (lf 3162391)) (node (node (lf 14698143891) (lf 8264952087519248678956) (lf 14698143891) (lf 14698143891)) (node (lf 69823350956091) (lf 8855464081656258527296) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (lf 15301640203)) (node (node (lf 12013838499) (lf 9372026947921477763116) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 9150621005030519259220) (lf 15369609413) (lf 15369609413)) (node (lf 69826572574823) (lf 8191102048734865047574) (lf 69826572574823) (lf 69826572574823)) (lf 1080989262411497483))) (node (node (node (lf 1122439) (lf 116561923440716) (lf 1122439) (lf 1122439)) (node (lf 26391299309580) (lf 954868679756480566) (lf 26391299309580) (lf 26391299309580)) (node (lf 16174932173) (lf 1130525561388253192) (lf 16174932173) (lf 16174932173)) (node (lf 136905573990584) (lf 8191327250706466537534) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1187977) (lf 1035913683047727132) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 9150539925943575281722) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083914) (lf 1130507971080994852) (lf 51683154083914) (lf 51683154083914)) (lf 3309863)) (node (node (lf 10537312397) (lf 8043618180232095678508) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299262110) (lf 8486457149184428113996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099004218327990436) (lf 7969903241739952013320) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1026915279751708683)) (node (node (lf 12148056227) (lf 7527136372163099492404) (lf 12148056227) (lf 12148056227)) (node (lf 14564253893) (lf 8855464095949909688410) (lf 14564253893) (lf 14564253893)) (node (lf 1144046262788145326) (lf 828753601639006240) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 126454307012636))) (node (node (node (lf 42333143932933) (lf 123159932829786) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 981901273039798326) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (lf 1148555360443678910)) (node (node (lf 46732801122323) (lf 9150503880653881835548) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 9371981919621785370682) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523604047) (lf 138001058709546) (lf 8523604047) (lf 8523604047)) (lf 3195205)) (node (node (lf 1826975) (lf 9371864818334892130348) (lf 1826975) (lf 1826975)) (node (lf 106115624272048) (lf 1026932872340865100) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 666609717644263436) (lf 135805189808295) (lf 135805189808295)) (lf 1026926274868150283)) (node (node (lf 1368103) (lf 8855355988668131672116) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 882806693175001126) (lf 811091) (lf 811091)) (lf 131952938975276))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 8412670159695316156468) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 9371981940512506298464) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 101166210678822) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017453136196747268) (lf 136354072559706) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 1080980466318344246) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1130485979774369812) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 954848890023739420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098977826827436180) (lf 7822338327135587500096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862815) (lf 138000118644778) (lf 140202833862815) (lf 140202833862815)) (lf 3227975)) (node (node (lf 35736342749213) (lf 954857686116761644) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 7969732107153134878732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026932871938015243))) (node (node (node (lf 1335443) (lf 15033172022) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 9150593965840568942644) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871749) (lf 1080990361923174502) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 8781505956480817807402) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1035953265466703926) (lf 1450033) (lf 1450033)) (node (lf 48384216432660) (lf 1130534358286712852) (lf 48384216432660) (lf 48384216432660)) (lf 3260685)) (node (node (lf 10256632915856606773254) (lf 8855473069064303984668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820293674) (lf 8855419045659984740416) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025179297) (lf 1130514569895690302) (lf 123710025179297) (lf 123710025179297)) (lf 10470088732)) (node (node (lf 1008911880453079196) (lf 8855464070661142249516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953868503918561476612) (lf 1008922871877861460) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175177933) (lf 7453223277486374420500) (lf 16175177933) (lf 16175177933)) (lf 1026940570868416602))) (node (node (node (lf 10000375941) (lf 139650460008506) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654370) (lf 864793387331960886) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695943) (lf 1130493675550572552) (lf 1695943) (lf 1695943)) (node (lf 17114783975) (lf 1071978769453793374) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 9371720694350722990108) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 8043645209526441345082) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1130500274231050272) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 119859250970780) (lf 9150395803058917769260) (lf 119859250970780) (lf 119859250970780)) (node (lf 69823216672815) (lf 9150620994035402981440) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139264581) (lf 828743704423596040) (lf 57731139264581) (lf 57731139264581)) (lf 16644104312)) (node (node (lf 12013887651) (lf 1008905279020384308) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 9150666041026793046100) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 1071957876451164182) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131950455947370))) (node (node (node (lf 1188959098322862084) (lf 131955086458956) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577771) (lf 1080969471201902646) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679505) (lf 1130485979237498892) (lf 1679505) (lf 1679505)) (node (lf 2007277) (lf 1071961172301643838) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 8412553052910864777244) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8412724206189379584058) (lf 12148170899) (lf 12148170899)) (node (lf 14967070931) (lf 1130496976098770982) (lf 14967070931) (lf 14967070931)) (lf 3178801)) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196232862) (lf 8265123241897275113548) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (lf 1026919680147488820)) (node (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 1613961) (lf 9150621008329054142554) (lf 1613961) (lf 1613961)) (node (lf 7584202856) (lf 828753601907441700) (lf 7584202856) (lf 7584202856)) (lf 98967589650476)))) (node (node (node (node (lf 286731) (lf 123157382692916) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 119860593524939) (lf 9150666047623862812768) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056439) (lf 8191246172719034187814) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 15033253984) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1026940568519524406) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 99516339626117) (lf 9150566931048665137180) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 8043735284817523802176) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 1130511270421233712) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 8265123224305089069100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 1144026463994724428) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 7969786150348663422988) (lf 66528037642343) (lf 66528037642343)) (lf 1144026464598868044))) (node (node (node (lf 1089541) (lf 16107044918) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 9372026979807314968678) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 972874283515314224) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1144039658134208566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109380) (lf 1130496975025029142) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244303)) (node (node (lf 10604437638) (lf 1144000075715657756) (lf 10604437638) (lf 10604437638)) (node (lf 105015911276715) (lf 8486511185782886891584) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 1130525565414785092) (lf 1859683) (lf 1859683)) (lf 1105974)) (node (node (lf 1335331) (lf 8855473077860397006892) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 8486529211176512684116) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 7453277320681902964756) (lf 15906480301) (lf 15906480301)) (lf 123154362876000))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (node (lf 102266259726498) (lf 1008908577555300406) (lf 102266259726498) (lf 102266259726498)) (node (lf 14966972619) (lf 1130500272620437512) (lf 14966972619) (lf 14966972619)) (node (lf 66528373178456) (lf 8781532989073698357310) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3288604689) (lf 8412526031313100505116) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 9150449853951027707962) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 18143888187405) (lf 1008900880973873196) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 1144019866924957760) (lf 106115691405487) (lf 106115691405487)) (node (lf 57181383442500) (lf 828753600028393480) (lf 57181383442500) (lf 57181383442500)) (lf 85770967105564)) (node (node (lf 29140078338083) (lf 1116991671687888948) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 8486511200076538052698) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 855766399552307222) (lf 140203907735759) (lf 140203907735759)) (lf 10469425180))) (node (node (node (lf 145136608681990) (lf 123159530176596) (lf 145136608681990) (lf 145136608681990)) (node (lf 130303739076749) (lf 1008918473160097846) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974497) (lf 1130494775330652172) (lf 1974497) (lf 1974497)) (node (lf 69826908110942) (lf 8781560015069509140550) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14161191059) (lf 7822284264148849655836) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1026922976736215098) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 6375858207) (lf 9371810775139363586092) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 9371927886321861476428) (lf 4362584096) (lf 4362584096)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726518)) (node (node (lf 15369412773) (lf 9371810779537410097204) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1144034160576118874) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7231979450987862016036) (lf 16175194349) (lf 16175194349)) (lf 112161729380396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953475846196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 8486484157588052852788) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 972868785957175334) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468655) (lf 1117012562409111606) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 138001058529300) (lf 48933972369477) (lf 48933972369477)) (lf 3211529)) (node (node (lf 810733704834072708) (lf 9150593952646429409308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 531458844581576726) (lf 954868681233039424) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1144036915530023070) (lf 138000521297968) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309929)) (node (node (lf 123705863954589) (lf 9371927868729675431980) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 8412697198885266473044) (lf 13624729795) (lf 13624729795)) (node (lf 1621361844068098150) (lf 7305766414088694906892) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1008922873824018516))) (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 8855473082258443518004) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1144050653250650218) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 1071961177267748926) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 774704901438930972) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 1144040757645852726) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070629994644) (lf 1130512368188047382) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178773)) (node (node (lf 14698127507) (lf 7527082324569524437036) (lf 14698127507) (lf 14698127507)) (node (lf 1126004372998078634) (lf 9371954901322555981888) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181459523) (lf 1130534361642156102) (lf 7181459523) (lf 7181459523)) (lf 14228185172)) (node (node (lf 2886000675) (lf 1116987273641803820) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9371972926716181774420) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574827) (lf 101165002719252) (lf 69826572574827) (lf 69826572574827)) (lf 125353386131556))) (node (node (node (lf 188423) (lf 131954281152576) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1116994970222805046) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130512367248523272) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 891817186803892286) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187981) (lf 918820090991263772) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8486457139288823463994) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1130496975964553252) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 17594132365324) (lf 1080958476085542956) (lf 17594132365324) (lf 17594132365324)) (node (lf 140200686117023) (lf 8043735291414593568844) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307497435301) (lf 8191210127429340741640) (lf 130307497435301) (lf 130307497435301)) (lf 981879282806915079)) (node (node (lf 10773132750418740527108) (lf 8486340042399976734772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843527) (lf 9371954915616207143002) (lf 15503843527) (lf 15503843527)) (node (lf 1144046262788341966) (lf 972859989864153110) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 119857237147676))) (node (node (node (lf 352267) (lf 131955623329876) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 1080976068271767606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069697327248) (lf 1103486371706159116) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140204310257855) (lf 1071975465952804952) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1728659) (lf 8412634117704157593628) (lf 1728659) (lf 1728659)) (node (lf 3557064724) (lf 1035930175990972474) (lf 3557064724) (lf 3557064724)) (node (lf 69825498701903) (lf 137999850209318) (lf 69825498701903) (lf 69825498701903)) (lf 3309887)) (node (node (lf 14966595743) (lf 918828889097732140) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 9150593979034708475980) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 7453151215494289850380) (lf 135805726941383) (lf 135805726941383)) (lf 1026922976333217803)) (node (node (lf 125905692565637) (lf 8412634130898297126964) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174300739) (lf 8486529217773582450784) (lf 58829174300739) (lf 58829174300739)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947)) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 12885426230) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 8412724202890844700724) (lf 12416491657) (lf 12416491657)) (node (lf 5167939596) (lf 1144039658134257764) (lf 5167939596) (lf 5167939596)) (node (lf 1859763) (lf 7231979454286396899370) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 139653278580836) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 123152416636982) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547396) (lf 1103490770289606676) (lf 48384216547396) (lf 48384216547396)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 8855464061865049227292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 8265123235300205346880) (lf 16711622837) (lf 16711622837)) (node (lf 53332622901280) (lf 138002266783818) (lf 53332622901280) (lf 53332622901280)) (lf 3342703)) (node (node (lf 123708011454621) (lf 9150593961442522431532) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 60480320978986) (lf 7969714097152671875092) (lf 60480320978986) (lf 60480320978986)) (lf 1080980466318344203))) (node (node (node (lf 2483200005) (lf 126456320278586) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664867) (lf 1116991671688314932) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 1130484879457419272) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 999917876880851032) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 8486276978811053899804) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 1117024657037197366) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973270551) (lf 1130534358420930582) (lf 5973270551) (lf 5973270551)) (lf 3227927)) (node (node (lf 14698373279) (lf 8412526040109193527340) (lf 14698373279) (lf 14698373279)) (node (lf 35738356211759) (lf 9150611986836148224064) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 138003608305758) (lf 15504007363) (lf 15504007363)) (lf 15436144742)) (node (node (lf 15235063971) (lf 9372062976718496792620) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 9371981933915436531796) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324327) (lf 855785094336987158) (lf 69826438324327) (lf 69826438324327)) (lf 1144039658738401380))) (node (node (node (lf 1237127) (lf 119860458373196) (lf 1237127) (lf 1237127)) (node (lf 24741830492172) (lf 981890277923356726) (lf 24741830492172) (lf 24741830492172)) (node (lf 1843407) (lf 1130534357481406472) (lf 1843407) (lf 1843407)) (node (lf 2089211) (lf 972881980096708670) (lf 2089211) (lf 2089211))) (node (node (lf 11879587985) (lf 85769020948508) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 9371900854828492554298) (lf 3959873587) (lf 3959873587)) (node (lf 6308978770) (lf 1130512369127571492) (lf 6308978770) (lf 6308978770)) (lf 3326247)) (node (node (lf 88521223348365) (lf 837764095804915756) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287689390) (lf 954875278302806092) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9003074083391570215076) (lf 8191327221019652587528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94565113888779)) (node (node (lf 15369281699) (lf 7822284277342989189172) (lf 15369281699) (lf 15369281699)) (node (lf 1777863) (lf 9150612001129799385178) (lf 1777863) (lf 1777863)) (node (lf 9372026984762097385646) (lf 999900283084193824) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 10469851164))) (node (node (node (lf 42334217805837) (lf 125358956118106) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1008922871206674486) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 1130514566540247052) (lf 5704933443) (lf 5704933443)) (lf 1148555360443547838)) (node (node (lf 29139004465157) (lf 9371864809538799108124) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 1116994970223198266) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195727) (lf 1130507971483648042) (lf 123710025195727) (lf 123710025195727)) (lf 3227973)) (node (node (lf 12819095703) (lf 8043735273822407524396) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 8855464088253328293964) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720846534) (lf 8781316788803793485836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105560230330375)) (node (node (lf 10846928735012479320070) (lf 9150503893848021368884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 9371972933313251541088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 891813892429758502) (lf 811059) (lf 811059)) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 112162266251316) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 1080987063388291168) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 1071957877524906022) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 139652607492186) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1117009263874179126) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1103469879568367636) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 99516339626131) (lf 8855392004271011168284) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 8265060184905422045248) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202699612367) (lf 1130534359763107882) (lf 140202699612367) (lf 140202699612367)) (lf 3293511)) (node (node (lf 53330676293661) (lf 8855392013067104190508) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112157300195339))) (node (node (node (lf 1597587) (lf 15301640246) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 9371954894725486215220) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1117019159479009382) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 855785096081817648) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 16107044970) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 125351439925302) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 1130491477466808342) (lf 119311307530437) (lf 119311307530437)) (lf 3293453)) (node (node (lf 86871553228934) (lf 9371981903129110954012) (lf 86871553228934) (lf 86871553228934)) (node (lf 4161232946) (lf 9150566950839874437184) (lf 4161232946) (lf 4161232946)) (node (lf 15101321377) (lf 1130525565012131902) (lf 15101321377) (lf 15101321377)) (lf 11543830572)) (node (node (lf 8265006124671624773776) (lf 9150611975841031946284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940561512599404548) (lf 8855446078252865290324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177901) (lf 828753600833699860) (lf 16175177901) (lf 16175177901)) (lf 1080983764853276683))) (node (node (node (lf 11074117765) (lf 112163071557696) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742114) (lf 918836583665713206) (lf 95669055742114) (lf 95669055742114)) (node (lf 1827023) (lf 1103473177297993736) (lf 1827023) (lf 1827023)) (node (lf 139654621749478) (lf 130854232637544) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 3288473613) (lf 810733698457960476) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8265006138411358617658) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 138001058627616) (lf 6510288981) (lf 6510288981)) (lf 3244321)) (node (node (lf 119859250954386) (lf 918828887084285996) (lf 119859250954386) (lf 119859250954386)) (node (lf 96111964126363120197550110) (lf 9371981922920320254016) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139264549) (lf 7305586267904576503816) (lf 57731139264549) (lf 57731139264549)) (lf 16643981323)) (node (node (lf 15235113123) (lf 1026919677798301748) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9372026969911710318676) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203907735783) (lf 7305766419586253045782) (lf 140203907735783) (lf 140203907735783)) (lf 139647037456490))) (node (node (node (lf 1188959098322862084) (lf 136353133035596) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 1116998268757737526) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079629) (lf 1130491476795719692) (lf 16175079629) (lf 16175079629)) (node (lf 16779215084) (lf 8191327254005001420868) (lf 16779215084) (lf 16779215084))) (node (node (lf 10134659219) (lf 837755299711893532) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1008908578226700346) (lf 12550824099) (lf 12550824099)) (node (lf 14967070923) (lf 1130500274633703462) (lf 14967070923) (lf 14967070923)) (lf 3211569)) (node (node (lf 6375612447) (lf 8265006130714777223212) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 8486484170782192386124) (lf 1581121) (lf 1581121)) (node (lf 65427989127239) (lf 6124985642184786214924) (lf 65427989127239) (lf 65427989127239)) (lf 98965107064884)) (node (node (lf 11611185285) (lf 864790091615698996) (lf 11611185285) (lf 11611185285)) (node (lf 14564237449) (lf 9371981937213971415130) (lf 14564237449) (lf 14564237449)) (node (lf 62129789796400) (lf 7969759141945038684196) (lf 62129789796400) (lf 62129789796400)) (lf 11543167020)))) (node (node (node (node (lf 548875) (lf 125356405981236) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 9371900851529957670964) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 9372026976508780085344) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 909818391173873702) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 131956428636256) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 1035947767908483126) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 117108525670533) (lf 8412724189696705167388) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479582) (lf 1130512369932877872) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342667)) (node (node (lf 87046201075363972919820304) (lf 981879283881033772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 9150666036628746534988) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 855785093665898508) (lf 66528037642341) (lf 66528037642341)) (lf 1144026463994478603))) (node (node (node (lf 872488965) (lf 16643981366) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 9150611980239078457396) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 9372063008604333998182) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 891817192172601406) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 139654083887216) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 126450951569462) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109332) (lf 1130500273559961622) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260687)) (node (node (lf 12550660253) (lf 9150666010240467468316) (lf 12550660253) (lf 12550660253)) (node (lf 12819325107) (lf 1008911876761583680) (lf 12819325107) (lf 12819325107)) (node (lf 6913040483) (lf 1130514570432561222) (lf 6913040483) (lf 6913040483)) (lf 12886007872)) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1026937270387376212) (lf 14295802051) (lf 14295802051)) (node (lf 1080994217999302828) (lf 882806691967041556) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117015861950873696))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1026922976333217846) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 138001058430984) (lf 16040714443) (lf 16040714443)) (node (lf 8121139304) (lf 7453376422963449479230) (lf 8121139304) (lf 8121139304))) (node (node (lf 9731940489) (lf 8486313007608072929308) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 9371810782835944980538) (lf 16174686353) (lf 16174686353)) (node (lf 15101272277) (lf 1130525562998865952) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 2147721236) (lf 1026915279751790636) (lf 2147721236) (lf 2147721236)) (node (lf 106115691405471) (lf 9150666030031676768320) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383442468) (lf 7969786148149640167432) (lf 57181383442468) (lf 57181383442468)) (lf 1026906486007955484)) (node (node (lf 29140078338053) (lf 7822257255745224917044) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735727) (lf 8191246163922941165590) (lf 140203907735727) (lf 140203907735727)) (lf 105563585773596))) (node (node (node (lf 1122437) (lf 125358553464916) (lf 1122437) (lf 1122437)) (node (lf 792728653582860428) (lf 1026932871938015286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843345) (lf 1130496974353940492) (lf 1843345) (lf 1843345)) (node (lf 69826908110910) (lf 8781623065464292442182) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1237139) (lf 8412580074508629049372) (lf 1237139) (lf 1237139)) (node (lf 3557179428) (lf 8855464078357723643962) (lf 3557179428) (lf 3557179428)) (node (lf 6510338139) (lf 1130512369261789222) (lf 6510338139) (lf 6510338139)) (lf 3162431)) (node (node (lf 1319071) (lf 8265060173910305767468) (lf 1319071) (lf 1319071)) (node (lf 35738289045536) (lf 8412724216084984234060) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599)) (lf 139646432886795)) (node (node (lf 15369281669) (lf 7822338320538517733428) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 9150666044325327929434) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194289) (lf 7969849213937586257956) (lf 16175194289) (lf 16175194289)) (lf 116559775957036)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 8855419039062914973748) (lf 12416508041) (lf 12416508041)) (node (lf 5167988804) (lf 9371981942711529554020) (lf 5167988804) (lf 5167988804)) (node (lf 2056403) (lf 7969786166841337839658) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453732493) (lf 15301689444) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745452199) (lf 1144034160575987766) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1103486372243030036) (lf 48933972369429) (lf 48933972369429)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 9371954881531346681884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531454995955236886) (lf 8855392024062220468288) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1843297) (lf 1130534360165761072) (lf 1843297) (lf 1843297)) (lf 3342697)) (node (node (lf 123708011454623) (lf 8412724198492798189612) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 8486484175180238897236) (lf 14161600707) (lf 14161600707)) (node (lf 1621361844068098148) (lf 7969849200743446724620) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1008922871206674443))) (node (node (node (lf 1409392645) (lf 119859250413626) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150620987438333214772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9372063014101892137072) (lf 5302214727) (lf 5302214727)) (node (lf 1040503) (lf 999907981276201030) (lf 1040503) (lf 1040503))) (node (node (lf 1695879) (lf 7527046286976412385308) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 131948912394294) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376071251) (lf 1130514567211335702) (lf 6376071251) (lf 6376071251)) (lf 3195157)) (node (node (lf 14698373277) (lf 7822230229749414133804) (lf 14698373277) (lf 14698373277)) (node (lf 1564735) (lf 8486529200181396406336) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (lf 15033491552)) (node (node (lf 11208532131) (lf 1144008871808679980) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1035944469642133588) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929871) (lf 8191075027137100775446) (lf 62129856929871) (lf 62129856929871)) (lf 125351439925259))) (node (node (node (lf 319495) (lf 136352327729216) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1144016568389681206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 1130514566271811592) (lf 1695949) (lf 1695949)) (node (lf 136905708437688) (lf 8781541996272953114686) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805715081) (lf 954848888547098652) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 954865382698156090) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007636) (lf 1130500274499485732) (lf 136354476007636) (lf 136354476007636)) (lf 3227943)) (node (node (lf 10805813397) (lf 1116987273641377836) (lf 10805813397) (lf 10805813397)) (node (lf 140200551866543) (lf 8265096220299510841420) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099008066820260036) (lf 7969885227341442498568) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008900880973791239)) (node (node (lf 10773348923200854310916) (lf 837768493851426868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144046262788341934) (lf 8781623039076013375510) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 123155772080156))) (node (node (node (lf 614411) (lf 136353669906516) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 1117004865827602486) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 1071978764487688286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 8486421093999130017820) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8855473085556978401338) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701855) (lf 1130534359494672422) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 1302679) (lf 8855355984270085161004) (lf 1302679) (lf 1302679)) (node (lf 106115691323553) (lf 9371954907919625748556) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351)) (lf 918839882200645643)) (node (node (lf 125906229436549) (lf 8486421107193269551156) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1026943867457142880) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 8781442903887011250214) (lf 974931) (lf 974931)) (lf 126455380754476)))) (node (node (node (node (lf 1204359) (lf 13690830902) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 8486511179185817124916) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 9150666049822886068324) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 7305766430581369323562) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 15435907174) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1080987063388209206) (lf 16040452263) (lf 16040452263)) (node (lf 48384216547348) (lf 1130514567077117972) (lf 48384216547348) (lf 48384216547348)) (lf 3178765)) (node (node (lf 954862087519248516) (lf 9150611967044938924060) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711688377) (lf 8412697187890150195264) (lf 16711688377) (lf 16711688377)) (node (lf 6510329888) (lf 138003608961118) (lf 6510329888) (lf 6510329888)) (lf 3252619)) (node (node (lf 123708011454609) (lf 9371954890327439704108) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 9371927890719907987540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320782378) (lf 720657311219318804) (lf 60480320782378) (lf 60480320782378)) (lf 1117009264881107028))) (node (node (node (lf 4630683653) (lf 12483117114) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 1144013269855191092) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 118759604682840) (lf 974903) (lf 974903))) (node (node (lf 927837191354318982) (lf 774704904928591900) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460909) (lf 1144046255204073526) (lf 12953460909) (lf 12953460909)) (node (lf 6376022039) (lf 1130493677161185312) (lf 6376022039) (lf 6376022039)) (lf 3277079)) (node (node (lf 14698373267) (lf 8486313016404165951532) (lf 14698373267) (lf 14698373267)) (node (lf 35738356211743) (lf 9371972915721065496640) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (lf 15435874315)) (node (node (lf 11476983971) (lf 918833285130797108) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 1080980466318524500) (lf 14295801989) (lf 14295801989)) (node (lf 61030076833839) (lf 972878684648833046) (lf 61030076833839) (lf 61030076833839)) (lf 1144039658134208523))) (node (node (node (lf 1368199) (lf 123158993305676) (lf 1368199) (lf 1368199)) (node (lf 26391299260428) (lf 1008911876090232886) (lf 26391299260428) (lf 26391299260428)) (node (lf 1974479) (lf 1103463281961631756) (lf 1974479) (lf 1974479)) (node (lf 2056411) (lf 8781623061066245931070) (lf 2056411) (lf 2056411))) (node (node (lf 1319057) (lf 1080949679992520732) (lf 1319057) (lf 1319057)) (node (lf 3959840787) (lf 981886980462428218) (lf 3959840787) (lf 3959840787)) (node (lf 6308978762) (lf 1130514568150859812) (lf 6308978762) (lf 6308978762)) (lf 3162411)) (node (node (lf 87971467526284) (lf 9150422824656682041388) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019871287689374) (lf 8855392030659290234956) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1099008066820014244) (lf 972852293282758664) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116987273641295879)) (node (node (lf 99517413499043) (lf 8043645206227906461748) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630345) (lf 9371972930014716657754) (lf 1630345) (lf 1630345)) (node (lf 1144045712428351662) (lf 7969849211738563002400) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 131951865233436))) (node (node (node (lf 80999653353768227677749252) (lf 126458467762266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026937269984591926) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 1130525561656688652) (lf 5704933395) (lf 5704933395)) (lf 1148555359906676926)) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 1144016568390074426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862875) (lf 1130512369530224682) (lf 140202833862875) (lf 140202833862875)) (lf 3342661)) (node (node (lf 14966579351) (lf 8265096202707324796972) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 9150611993433217990732) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846502) (lf 6124994649384040972300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1144019866924613643)) (node (node (lf 10847144907794593103878) (lf 9371864822732938641460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1035951066711900256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987)) (lf 139649520484396))))) (node (node (node (node (node (lf 548869) (lf 116560312827956) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 954862084163272756) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300482) (lf 1117015860944126048) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007251) (lf 7969849215037097885734) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1144030862041055286) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1130491477332590612) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 117108525670547) (lf 9150539909450900865052) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680295) (lf 8486421113790339317824) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202699612319) (lf 138001058758704) (lf 140202699612319) (lf 140202699612319)) (lf 3162443)) (node (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 1080976068272013388) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 7969741114352389636108) (lf 62129454243941) (lf 62129454243941)) (lf 1080976068271767563))) (node (node (node (lf 1597603) (lf 15435874358) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 8486529193584326639668) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 1144040757645885542) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 972878686393663536) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 16643981418) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 1080989262411497526) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530389) (lf 1130493676490096662) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 86871553228934) (lf 1080949679992946716) (lf 86871553228934) (lf 86871553228934)) (node (lf 4161232938) (lf 9371927879724791709760) (lf 4161232938) (lf 4161232938)) (node (lf 15101272225) (lf 138001460822078) (lf 15101272225) (lf 15101272225)) (lf 12080701492)) (node (node (lf 1008911880453079184) (lf 9371972904725949218860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565910645915652) (lf 9150593983432754987092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676941) (lf 6494019607249497178132) (lf 15906676941) (lf 15906676941)) (lf 1117012563415990362))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (node (lf 102266259734699) (lf 954865381221548086) (lf 102266259734699) (lf 102266259734699)) (node (lf 1958095) (lf 1130494775062216712) (lf 1958095) (lf 1958095)) (node (lf 2039929) (lf 7969876249829001691198) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 7527082315773431414812) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8412580091001303466042) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 1130507970812559392) (lf 8120901717) (lf 8120901717)) (lf 3277089)) (node (node (lf 119859250970770) (lf 954857684640120876) (lf 119859250970770) (lf 119859250970770)) (node (lf 96114251527134608856825886) (lf 1080969471202246720) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 55531981545509) (lf 8191029983444245594120) (lf 55531981545509) (lf 55531981545509)) (lf 17046683655)) (node (node (lf 8338730055520019054755) (lf 98963160481844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 7969849206241004863510) (lf 132507192058063) (lf 132507192058063)) (lf 94568469331996))) (node (node (node (lf 1188959098322862084) (lf 139651667968076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 1144019866924613686) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101173905) (lf 1130493675819008012) (lf 15101173905) (lf 15101173905)) (node (lf 2089087) (lf 8781623064364780814404) (lf 2089087) (lf 2089087))) (node (node (lf 1220755) (lf 8855274910680699322396) (lf 1220755) (lf 1220755)) (node (lf 12550824083) (lf 9371954898024021098554) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 134702523793446) (lf 14698569931) (lf 14698569931)) (lf 3244337)) (node (node (lf 4228112407) (lf 864785693569187884) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 981896876067078220) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 6272559594774731063308) (lf 57731273252903) (lf 57731273252903)) (lf 105557411676171)) (node (node (lf 15369347237) (lf 8855301945472603127860) (lf 15369347237) (lf 15369347237)) (node (lf 1777801) (lf 1080983764853407834) (lf 1777801) (lf 1777801)) (node (lf 7584202800) (lf 7969786163542802956324) (lf 7584202800) (lf 7584202800)) (lf 102266124582956)))) (node (node (node (node (lf 286739) (lf 126455917625396) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 8265123228703135580212) (lf 11208532105) (lf 11208532105)) (node (lf 119860593516738) (lf 9372063005305799114848) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023635) (lf 8781559997477323096102) (lf 2023635) (lf 2023635))) (node (node (lf 774704907479523460) (lf 136354475212896) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702695) (lf 119853881704502) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 1130500273425743892) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326211)) (node (node (lf 117110136348821) (lf 1008892085552283676) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161687) (lf 8412670166292385923136) (lf 65425170161687) (lf 65425170161687)) (node (lf 9371954918371161129118) (lf 1130514568956166192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3318163)) (node (node (lf 10625756967207516225552) (lf 8855419034664868462636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 9372062994310682837068) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445551800420) (lf 972878683977744396) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 981901276059746388))) (node (node (node (lf 1409359877) (lf 17046683702) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 9371972909123995729972) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 1117024657037197418) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 972881985465417790) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 139654620758136) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 1080990361923141686) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9002984002601856041108) (lf 138001058545686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 14698143901) (lf 9372062967922403770396) (lf 14698143901) (lf 14698143901)) (node (lf 12819325099) (lf 8855446067257749012544) (lf 12819325099) (lf 12819325099)) (node (lf 7181475939) (lf 1130525565549002822) (lf 7181475939) (lf 7181475939)) (lf 13690830855)) (node (node (lf 2885984291) (lf 9371981911925203976236) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8855464092651374805076) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999)) (lf 1144037459110920199))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 102261695397942) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1103486371437723656) (lf 14966972615) (lf 14966972615)) (node (lf 8121139288) (lf 7969885257028256448574) (lf 8121139288) (lf 8121139288))) (node (node (lf 10805715085) (lf 810733701947621404) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 9150503897146556252218) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 137999447556128) (lf 136904298930389) (lf 136904298930389)) (lf 3309861)) (node (node (lf 2147721228) (lf 1035922479140749356) (lf 2147721228) (lf 2147721228)) (node (lf 140200686117051) (lf 9372026958916594040896) (lf 140200686117051) (lf 140200686117051)) (node (lf 55531914428452) (lf 999900281473581064) (lf 55531914428452) (lf 55531914428452)) (lf 85770967531548)) (node (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 8855446081551400173658) (lf 13893165251) (lf 13893165251)) (node (lf 140203773452495) (lf 8781541974282720559126) (lf 140203773452495) (lf 140203773452495)) (lf 112160655638556))) (node (node (node (lf 1187977) (lf 126458065109076) (lf 1187977) (lf 1187977)) (node (lf 1062946280693907620) (lf 1035940071326974006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1974417) (lf 1130500272888872972) (lf 1974417) (lf 1974417)) (node (lf 69826907979838) (lf 1071967769371410506) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 14161207443) (lf 864776897476165660) (lf 14161207443) (lf 14161207443)) (node (lf 3557179412) (lf 9150611983537613340730) (lf 3557179412) (lf 3557179412)) (node (lf 69825498701915) (lf 1130514568285077542) (lf 69825498701915) (lf 69825498701915)) (lf 3244351)) (node (node (lf 10805829783) (lf 8412634126500250615852) (lf 10805829783) (lf 10805829783)) (node (lf 4362469408) (lf 1008918473831350348) (lf 4362469408) (lf 4362469408)) (node (lf 131407143526567) (lf 7231790286609372577804) (lf 131407143526567) (lf 131407143526567)) (lf 864793387331960843)) (node (node (lf 99517413499013) (lf 8043699249423435006004) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829040083011) (lf 9372026973210245202010) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177905) (lf 8781505953182282924068) (lf 16175177905) (lf 16175177905)) (lf 119858310889516)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 9150566944242804670516) (lf 12416589989) (lf 12416589989)) (node (lf 5167988748) (lf 1080989262411546724) (lf 5167988748) (lf 5167988748)) (node (lf 2056371) (lf 855785095679164458) (lf 2056371) (lf 2056371))) (node (node (lf 918828892453707908) (lf 131956697071716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226795) (lf 1026943867054456886) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (lf 3260681)) (node (node (lf 954862087519248530) (lf 8486529180390187106332) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 9150539929242110165056) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 138001461477438) (lf 53332690018337) (lf 53332690018337)) (lf 3285391)) (node (node (lf 106113677893777) (lf 1008900881645305900) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 981901274113589332) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 8191210129628363997196) (lf 61030076604459) (lf 61030076604459)) (lf 1026937272333533268))) (node (node (node (lf 2483134469) (lf 123157785346106) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9371981916323250487348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 108864000032838) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 136347495776310) (lf 12953460911) (lf 12953460911)) (node (lf 6376071239) (lf 1130525562327777302) (lf 6376071239) (lf 6376071239)) (lf 3227925)) (node (node (lf 12550660243) (lf 8043591158634331406380) (lf 12550660243) (lf 12550660243)) (node (lf 35738356244535) (lf 1026926275271098432) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 138002266128458) (lf 15369789635) (lf 15369789635)) (lf 15301927012)) (node (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 8855473099850629562452) (lf 14295867589) (lf 14295867589)) (node (lf 62129856929839) (lf 828753600967917590) (lf 62129856929839) (lf 62129856929839)) (lf 1080989263955099748))) (node (node (node (lf 581639) (lf 139650862661696) (lf 581639) (lf 581639)) (node (lf 26391299309604) (lf 918839882200645686) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101190349) (lf 1130522262853320712) (lf 15101190349) (lf 15101190349)) (node (lf 1121531563521802424) (lf 7969903271426765963326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 1026906483658768412) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8855392020763685584954) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 138001058660388) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 10805813389) (lf 1144008871808253996) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866527) (lf 8412670172889455689804) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260004) (lf 8191246156226359771144) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1008900880973791243)) (node (node (lf 11611185315) (lf 8855274923874838855732) (lf 11611185315) (lf 11611185315)) (node (lf 1630405) (lf 1026940568922259546) (lf 1630405) (lf 1630405)) (node (lf 1080995317645164718) (lf 999881587628425238) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1144026463994478646) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 1130511268005314572) (lf 696403) (lf 696403)) (lf 1148555360443678942)) (node (node (lf 29139004465171) (lf 918820093004709916) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 9150620990736868098106) (lf 101716973740181) (lf 101716973740181)) (node (lf 8523604059) (lf 1130500274902138922) (lf 8523604059) (lf 8523604059)) (lf 3178821)) (node (node (lf 1564831) (lf 9150503889449974857772) (lf 1564831) (lf 1564831)) (node (lf 106115288670369) (lf 8486529206778466173004) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (lf 981890277923356679)) (node (node (lf 8412526040113556504708) (lf 918833287144243252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 8855464099248444571744) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899)) (lf 11543593004)))) (node (node (node (node (lf 1335431) (lf 14227767350) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 1008905279691817012) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 9372026978707803340900) (lf 15906480331) (lf 15906480331)) (node (lf 9224480056518695862450) (lf 7969849217236121141290) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385035) (lf 131956831289446) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1117015860944044086) (lf 16040583343) (lf 16040583343)) (node (lf 396363501956268052) (lf 1103503964429336596) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195149)) (node (node (lf 3691175955) (lf 9371972895929856196636) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261812) (lf 8486484164185122619456) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510280736) (lf 138004682702958) (lf 6510280736) (lf 6510280736)) (lf 3187075)) (node (node (lf 864779649745649808) (lf 8486529189186280128556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 8412724220483030745172) (lf 1613893) (lf 1613893)) (node (lf 58830449360938) (lf 6272631656766815633428) (lf 58830449360938) (lf 58830449360938)) (lf 1144030862645379156))) (node (node (node (lf 9463472261) (lf 131953878499386) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 9150666023434607001652) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 1071975470918910040) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 8855211860285916020764) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1144050653250650166) (lf 11879686289) (lf 11879686289)) (node (lf 6375923735) (lf 1130494776672829472) (lf 6375923735) (lf 6375923735)) (lf 3293463)) (node (node (lf 102265185861778) (lf 810742498040643628) (lf 102265185861778) (lf 102265185861778)) (node (lf 69823350956087) (lf 1035933474525855808) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 5460866824533992112136) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1106026)) (node (node (lf 12013854883) (lf 954862082686631988) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1117009263874359380) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324303) (lf 999900282413105174) (lf 69826438324303) (lf 69826438324303)) (lf 126452897759334))) (node (node (node (lf 1630343) (lf 125358016593996) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1026926274868150326) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843405) (lf 1130484879725854732) (lf 1843405) (lf 1843405)) (node (lf 2056379) (lf 999903577860980798) (lf 2056379) (lf 2056379))) (node (node (lf 1450129) (lf 1116978477548355612) (lf 1450129) (lf 1450129)) (node (lf 12550840499) (lf 9150566947541339553850) (lf 12550840499) (lf 12550840499)) (node (lf 6107578442) (lf 1130525563267301412) (lf 6107578442) (lf 6107578442)) (lf 3195179)) (node (node (lf 1302559) (lf 9371783753541599313964) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 9150539935839179931724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (lf 1144008871808172039)) (node (node (lf 125905692565667) (lf 8265006135112823734324) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 1035947768177016922) (lf 14564253833) (lf 14564253833)) (node (lf 1974385) (lf 972865487422292000) (lf 1974385) (lf 1974385)) (lf 136349911810076))) (node (node (node (lf 81000833945388945089052676) (lf 14630600794) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1035944469373550646) (lf 7449485359) (lf 7449485359)) (node (lf 745555) (lf 137998105378828) (lf 745555) (lf 745555)) (lf 9408965512754617893054)) (node (node (lf 46732801122309) (lf 8412670146501176623132) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098979476296319124) (lf 9150666026733141884986) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195679) (lf 1130514568553513002) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 14966841503) (lf 8412670155297269645356) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 9371972922318135263308) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071983720075411622) (lf 7969669056758351577100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008918475777507404)) (node (node (lf 10847144912193109417990) (lf 8043735278220454035508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 8855473106447699329120) (lf 113813212455107) (lf 113813212455107)) (node (lf 64877763379250) (lf 972878685722574886) (lf 64877763379250) (lf 64877763379250)) (lf 12080037940))))))
set_option maxRecDepth 524288 in
private def p31745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26a632d89a9135e16cc4d54f698d4e1c7c34e4f67807e023a7b2c65f0cb62be42d98af29a2711046894f63887210f4696468d8da21b64341868d0d221c140034f618d56029a7afc0a70d4e1aac34186870d221c0c003c00700cd3d7638e87029eaf06ac1254f55836607f27a8c17b1e9f016c0954d138cba3c3a685cf551a16312c0638f511985342e79a818d1e9e05dc7ae8f55017e341c01f8ce519ee1984309860b0c06086c2be8d1319aa155c1378563012610ac2108d0b1a1e15242cb8c109e7f197c32d8f3e9eab05dc7a78f3519ca06347af8f571ea93d7632f8f5c9ebf197c0398cf71ebb3b8414b8f598046092a7aac9b90512015432f865b014e1aac34386d506c60a5c67b81b31ea93d4632f865b1ea20d6a7abcf591ea73bdc6614f4f831a26e479a8ce50512015432f865d0cb63c946378efb00e233dc1ad8f531eae3d3c053836301763d646618eef195a05a478b8d111eb7066c2874f5982c23bbc6564f5783660a2402a86ab0d0e1b547aac1fd0ac6344a7a9c65f0cb60d6c63780c319863d461b98d069e9f01c40af8171014e030c66149b98cba10e421e8d0f1d7a34324d5c65b135626e44d84f4d82e20d8a4dcc5bb13713d2e0398251018a00227a4cebd1a5d3d1e35d81229e8b018c00181229e871c843724f41888202f279fc38106b53cf679c80a69e771c7435d4b4f8cb62d3c5a385bb16813ce635d8f378e3a1aaa375c68d0dd5001e00383cc801309fc32e82ab1dda1b8c004805300ae1a0c6558cb30dba3af411b859719693cd614d8f129e6705dc1b14f319e62335a775c15b1dd53cc61278cf89e5f014c0188f2d818e3c460318689814e1a243484eb78cbe06f4125435f9d6e0aaa0c6c18d1a2a197c32d8f1106b506361af818d0cc2197c151826f1e4f0a5c7934ef584f6015432f865b1e563bb21afcef502be0d7c0c682651a0a01cc1338d1504f205fc69e8ee902f632ec029817119a2032c05386a70d061b8c12682ab0cbe196c795c36506b53c2e14d83629deb3bd40a48f168ebf1d7c3684ef782ae3c5a77acef71dea3cac62d4ef586be0634785829b19ea099c68a865f0cb60d6c1b28ef49e57086c68f4f298e3e1b421afc177031a3c94148865f0cb63c441af4f278496008c7864f258cc2197c1388275052e3c82791c2751e4306dc1254f1f8e3e1bfa78ec1710cbe196c148837506bd06360c68d1e9e371b040c54f198312029c34486c09e2f197c32e81429e2b1a0c3488062831b0634789c1771e153c360bb8ee0831b063477d8d050cbe196c056829b052233d468a824f04a233846408045011e05241ad836506e6334477a821b18b53c0607281249deb032c77a805503121b14343869500d53be60fd895f8d7a1c5c36b49598246018c35c875f8e3e1a423a9c6c30e421ad20c6c65f0cb605dc1ad865f0cb60d8c1b28efb1a0a197432f875f12b2263411987531df201cc0c6475f9df23bec68280730cbe196c780875f12be26d411981771dfa0d94786818d81760a4468a818d19a20dcc68f4f0d9e023c34788c3711a3d3c361b28efb1a0a197c32d895f136a08cc3af8ef900e63454785817f02e234f46688ee901963bb277dc65f1df53c067868f011ddd3c3e210840a9e1b3c0432f865d0cb613dc69e8f0d06be02ec2894f0d89ee34f465d80531e023be432e865b06ca3c3405d827705220a5c68a8d0500e6063474c8cd09e1b3c04785c65f1e13196c1b14f078d7e06cc0fd8f058d1a1b62781c52f0b313c060bf84f71a793bfe36c80a70d1a1aba77ec65f0cb60d6a777c65f0cba3bba77dc297048d3be677a8ef799a2347c32f865b06e60d6a77ac15f0cbe19740b08eef19753bce0d981fa9de3144c69e4eef81da051a776c2ab0dd3029c37186898e3e1a9a0c6c65f0cba196c06582ab0dc61ba434186890d4e1b1c0538ee91a7a143c28a818d0292050a775c043011d3ba632e843b086e34cc75e8d389dcf02b41b14ee58c6619b2771c1eb1d753b8632f865d028d3b7e227851286bb18ac326435b86ba02dc1ad4edd8b8a19e20e0c625076e12aa0dfc1bf0382187a76dc63f0cab188418e86549db3188426886529daf18ac3374ed588de02f2769c6210ca93b4631b866e9d9f06141b54ecd8cb618fc33c42cf8c42194a15dc2cf057602f2765c1c505320912764c29704853b1e14a82449d8b188c2554ec38c6e0cfc1884ec188ee126a75fc29704893a6e1c98e9a9d7b11241c9840e9d77189c18b82fc97033aec5c085870b1a2e0a5c0cb8d0b122e0275dcb7d16f6162c5bb4eb9855a3ade3688eb58e3e1b8a376c71f0dd93ace32d86649d6302bc05c81a09d5f1c5c35e4ead85be0bf20ddc0b5005106e60dc81bb0c3d3aae31f85089d53017c329864107a93a9e22980bc9d4b03ac2474ea3888a06a60b9850a834706a405581a28cb3134c32c4ea18c42196274fc6210c7e195a74ec65b0cbe2bf274dc449080d3a5e31381eb0ab914361c68e968a13143405c85089d3305cc29284450a1d3a5e20e8441080d3a560fa81e100513a4e1f884d89d2306f41214e8f8b561992746c3f109bd3a2e2bb8e7a9d13116c23680bc9d0f03cc0a04e858992131c5d24e838c62193a740c487091200a273fc64f0bee0bb22dac5b50b6e029a73ec2db066e0c8a73dc1bd052a082273cc4ed08fe136273bc2a504ad) (ReplayFast.packedGroup 6 0x2bce7778cb102c2032c029865d0cbe1ad4125808d017609dc14c840b1a52348c03a8aeb88722b763748a618bc2349a36ec6b31dde32c40298d090cba196c32f816d028e050c77b8023004a039c0a48c75192e01c4062803500fa1a7c34e87210e3e1aa436e8a61049602ec13b8299081e34a46918439014e3a640b48d2494c331d40388d0919f609e411b81b3035e33ac66c820d1a2d256e684865d0cbe0d941be816d028e050c77b802301ce052463a8c9700e2031401a807d0d3e1c8437282ab04ee09e41258cfa8d671974309860b0cb6198432f8a6112b63e3c1bc837d063a05b40a381431dee008c0cd827104ea092c10681e701760a642be850f0be21acc56e865d06822a3c55b8a9b154a2ab47c184ef0b1239d256ec65d0cbe3a7456e8afb15ca2bac57984ef0b1234ea530c3650cbe29847c98e9c9d6b1b7475a82aa9f1f197c7c7495b8cb6197c7cb895a9f1f2984564496782023c4c7c7865b12ce298415e8f97936a0d044a84a618cb6298419b83411695298632d8ab9067229824b3cf970546349c1b486130c06085c33085571f320844305865b12ce2cdc16082b1168e161c7ca8b3e9f330af418e82cb136226842c689b29f2f3e3c32d8f97057a26d47cc89509f2f3e3c32d8f9714c22d2c7ccc3411a2d3e5e7c7865b1a2e0ce419b8ab89f2b15f42c084510bb13e4e19f8a4e9f23066c1be410182023e3e32f883c9f1318d47c3c4f10cdd1ad632f8249048e008c05b8ee082031ad40804f858066019a35ac82906821ace32d88a885bb05b477b422d8b121932080c325064e0b7416d82d7045a1ad4789824d18a23e1463a8eef196203347b38157198e05847be8c9700a6048c35c86bd0e3e1c5c35986d702023bcc01d8ceb041e33627c2c25304a2336410c8d088d6b3c4c7c28cc702da3bdc63a80c10d693e1606386b49ddf05d477746b59efe014412680630d221a4c38f87210da21ad47798ceb020231d4129825119b2082c68441018cba197c7be8c97020205240a181450156005c0474f7d8cba197c7be4f7f8cba197c016802f18ea325c7bec0e702b20512789cf1300130a7c14880089ef70b6c1a083249dd7033c7754f758cba196c4da899312f212fc1f88d2c9ee7184c305865b1ee316042ee4f5b888e02f2793c0531eb609e43748f2700d631627adc05300d63122793c43b086e314c7938d2c8d0710ec21b86829ea303347b34f4d81ce3c3279fcf3f053e3c4a7a5c05b02f6049279fc2a300113cd616b82ec9e571c7c36e4cf399e63e146364f279dea00b40314efd8cba33fc75e8cfc9a6f00b403f4d318e3a1b52685c1231955340e06480c5186d33ce12a825119a533b636289a98e3a1a52343c0551f011a0e6778ebd19d90c2e32e865b0615002632f865b00120d6a185c4bf0a2633c2004c9a91e6a1a0c677818d1a163d44681868719c601cc32e8ebd19da10f430586130b0a3dd4654830b0cc2197c1b28373197e058400485f119e608c42f0856115e9340e32e8ebd19da10f4654865f0cb63cfc1ad81711e9a0d9405d82971efe338c7a58f7293530c2c341818d1a163cd433086130c1617c42be89a91f2234da4d4c65d1d7a3dc468189a91a263c92681c65d1d7a3dc4343889f0bc23d941188d028d0f197c32e865b1df90c2e32f865b06b61a0c7a8865f0cba196c1858687196a3bf4655468786161a0c79a818d0cbe197432d86130c161a1c75e85851a62338c77ec2970496009c2078efb81720d8a698c65d1d7a34c414b8cfd0ad62272698c65d1d7a197c32d8363017205fc2078027049633f4667c4bf1a011a1e32f8f2719fd0c2e341830b1a360c2c79f8f4d0176197420780251e190c2e03986831ea2342c79a818d0cc21974309860b06e617c42be8ccf1f123e1c34381611a6e032c1858ebd087a34c277ac65d1d7a102c2108c78999f19746778cf31d7a1784676856118452d3e06580c918811a0e6858f35031a3df47ad8efb0b2e1a0c0658efd06e61a1a341c18d1df6165c7c78f5b1efa10e403a8d0b04fe3cd4185815f02c21a0c128868706e61984309860b0be215f45a782a51846158c77b8c7e969f196c59f8b4f0b722d2a341c1b30cbe196c11b86dd0d061b8c79582aa8d0f1984309860b0be215f47c38cce8617015413f865f0cb63bd4053824f0d4e1aac34186870dc61b547aa8ef306160d6c1b28317055e16e41768a3c9df706346858f7d1ef63bec79a86610c26182c2f8857d1a063e462f08563113d3dee7c78f5b1efa01540c6843900ea342c13f8661049a3c947bd826f0436340c62485e101921ba40af81611dee33027c7cf7d031a3d446858f350cbe3e3c7938caa9f1f165c7c44f8d8dbe3e2e7a182ac9f131984309860b0be215f465c8f878bc2158c6114f5b9ea232bc79f8f4d017605c432f865b06b63e1c0b4865d0cb63d6c68e4f879ea23cfc7a682970cbe196c1ad836502e2063421c8d0b19f23d2c77b8c709f0b093c6334f838cb62ae455a85b915593e0601780629eff197432d816919e23d6e7ad8f169efb063479a8d0b1ef6338c2cb86610be233cc2f088a49ef7197c7934f4d8cbe196c7a64f7999de15ac6964f778e421a7a374c6e905593dd60628f739a2631aa7b8c56b0ac634c27b7c07300aa06cc7aa82370da63db639086de9e6f3cdc36a4f6b83360e024d5c0551ea9)) (q (ReplayFast.packedGroup 6 0x940168d0d028a09440a480648b6b05b40bb80510b6a1bfc38f86910d2a00c43818cc9198d1c0e34a80310b6a1bfc38f86911e7605b4028870319823326063806298eb0a2c68247038b6a1c0c38e86ab02da057c028806100e60a0c66980a7018e2d3c1088cc28ecf165c56e8cd08d2b16d4381871d0d5605b40bb815f00a21a541068c7519b232f4039828319911a562da87030e3a1aac79d816d02ee057c67c869500e6334c66c469582ee001c79d8cf90b6a1c0c38e86ab0dfe1c7c348869d020205b40bc815f017202dc05880610cb606d4104820b0d2a346c03a85970ece17642bb85df19a6331c7d88d09018e08bc7934cd380a20a0c6628cc9818e029a63cc367055d1a5600380b90cba197c75e840b081e104401281450292344c25f8c7900e2030469b45b5800e02e405b80b100a219742da8695199206d410682091a36157c75e840f1a320e0c1e64cc98cba337475e84bf19b531d679d8cf9041a334a34ac00702ee16d463a8f3b0d2a32c625f8efc98eb19746918ebd1d391a5603985b5000e05b40af865d05063cbc6658ebd097e33222dacf3b000e04040b6817702be01d42da859719f633041458cf9041a3cbc66945b5800e16d434a84bf0ece15dc66d820d1a311d9e670820d1a3d1a5605c80b70162196c10485dd036a33822dac0751e76001c0b6817702be02e405b865b0d2a177403a8f3b097e15dc6908cc90b6a33f234acd2919a234142dac2831e5d001e04f810102da05e40bb8eef02be01446548ca5196232dc79d80c718ea32ac0398283014e1a9c355871f0e3a1a4438185b5196a165c0038cba8b6b02e405b80b100a2197475e840f1966009c1c182090abe0f32003c0b9016e014432d85dd0aee157c0038cb2813f05b40bc81771dde057c05b8051013e16d46528cb1196e031c1438c750d2a3ed405386ab0e3a1b5405b865f1de607ec7ab8caa8d2b3bbc0bb85b519620a1c0b68ca5018e027c080805106fa32b41b3876715e516d60b680610b6a1a547dcc0c7169e330a34ac09f02be1a547a2c2870ed9257e05b865f1de607ec7ab8cc08edb01443be870f0db207ec007800512b116d604f817902be02dc028865f0d2a0a1c3b685b50efa1c3c36c8ef303f63d5c680477d80a21a6435f8f448edb1a54143809f02da057c05b8051018e03046328f7d1f4a321c66080e31de6257c09145b58d2a0a1c04f815f017202dc028865b0b6a1c5c35686d703f607fc005855f014e177435cc43f1dd116d634a8287013e04040b6815f017202dc028865b0d723ecc27b876d0efa0b042ec8abd19a216c42da8f379e6e07fa3bec65b0cbe295435a89570462330235cc6c70d7a1a5404f816d017202dc32e865b152a3edc3348a5b0ede0b2c2ec8cd08d2b027c0bb816d02f2057c028865d0cb6197c7bf8cc71a4a031c03186910d2a1a5c38f871d0e2e1ae43628fb302462a5407084f10ef93ede32e865b0cbe2a5419c8a489f671b1c35e815f00a2197432f812301c213b43bec1450292062a378c7170de11dbe0af80510cba197c091818901c23eca04fc09f020205b40bb8eef00a2196c32f8ca51962031c1438fb706fa3ebc1b38af30ede0d043be4af39dde05b4652817719620d9c0bc8cb718ea057c05b865b0cbe029c77686a7049a1c7c35a86e319560abc11885df15e62b327dbceef1f6e318c0168179196e31d40bb8cb1050e05b465280c702be014405b8fb51e213c5678a86a69f6f3bbc0bc8cb718ea05dc658828702da3294063815f00a202dc7da80a70d4e1c7c3488f7d1f02320a7dac07300e232ac7d28c6298eb197421b843b196a3af4659409f82da05dc05b80510cba197c1868f7f198e031c03186910d261c7c39086a70d3e3ec404f827b0502342467d86b51f4a092c1268c75004601f47d9c14902893ec60bb816d198e031c0bc8d2502be014432e84bf1a423af46918075086e029a7d7cd09061a32b27d6c65b0cbe3eae1488f329f5303947d34f9d836e3e727d3c05b02fa049a37dc71d0df53e9632f8261048d3da67b480a69f471aa405342dd818e030465f82dd18d53e860718eef19513e7e1d78e949f3b197c12f82489f3733b40c44f958c26182c32d8f9480cb0144060807d00ca3e664d486a09f2f11fc27684da97ab2f541f88b76846b01cc11a4f938b8e184c30584430af53e3e330865f1f1709d41398f6f851a092a79dc65f1e393c9602880c702c206240918f3b0d893c760de829504953ade43880fd0fb534ee387868a95e73bbc32d80b902f2176465b866919752bae00b803f02ba051256ec5ed0bb1298635780a692cf3bbc65846dd9e3a3c92359c2d705dd040632e865b0cbe04044b38f131dde1acc6848cb100a61b7466380cb02c22bac05b80b902f2349456e8cfb04963adc0138ceb081e09ec6918075086e1ba42ef85d914c234a256ec0cb0cb601cc13c8add1a5217642ee85df0abe1ba47b7843b19d615dc6904add887e2b72575ceef0d6632c436e8cc702c2014c684865d0cbe051c0a18023003a0094073815d15e633ec5758d3b1a522b742198439081e348a56ec27900e6032c56e4d3b996234ec22984511a4a3a7625f8d209a77034c05e4aeb9a1233ec13c80730196197432d80bb081e348c575829d19d63dbc0d9855f046e174c36f85df1f152bae6848cfb04f201cc0658aeb1a51) (ReplayFast.packedGroup 6 0xbc641830d1de532c632e865f000e051c0738c8d0d0e338a632c3cb1ee529566328cb119ed1af608080070cba197c56e86bd031a051c0128a550b2e2b0e6978d2294ab1af47ac828d19f51af60038d190d7a0a3c69646bd9a32001c32e865f0d7a103c01281468d7b3d2456e8ae11a32001c32e865b1a5a144c35e495780a232ec6828cf502ce0c347838f388d7b0a3432e865f000e051c0708eef0202014432d8f5f1902330477e8ac319de32d40d98669061a295409182310d7a255c38b82b50dae2af42d882009983197432f8007028e0384777810100a201d421c859719c632ac18681230d7a1c5c35680a7018e03046608ef718d932067af865d0cbe001c0a380e11dde01446828d3d1e7201cc35c86bd0e2e1ab464080a69e933464003865d0cb6144c68c80070cba3d2420780251dc13d2656e8d190202001c7778d2d051a3d8c699859719b7336c69a4d339dde337a640c0c701823202696c65d0cbe3de268cc101000e02ec6968f3b1e9234646994f49817602d456e865d0cbe001c0a380230412184c30583cb0af534b622280bb0202001c32e865f1f4234cc0a38023049634667a485971a32110c6964fa18176001c68c8f5f15ba2b8405d8101000e197432f8eef028e008c070824b1a16031c0608f631902165c6658ef718f53d8e3058613079616146808fa51f41342e219810100a2342c03980a70d561c7435d8f390b2e33bc6688cb49e73014465d8cd119e9342e21980bb00a23d8c6718cab00ea0c340538f391a153ece0b38cbb196a3ec62cb8caa99a30c340914c8199a23bdc6404fa59a0a15ac6714fa18cb634146718cab0cd20c345594f85850e338a7bccf17028e007407380bd01a2036c0ae4f719e3e1a4256ec44715b93d66003865d0cbe3d6467d4f63800e197432f8cff1eb33d640a34f5f82ce05ac7778cb69eaf144c692422f85ba08ba561c65d1585345632e865b031a34f474c837d19a20d9c42449b993723452688cd11097e32b2699c447088634ca7a4c44319f9334e1c48cd29e6f3cdc0534f4785023bca7a2c0df1e792b7632d829315b91c2639087089e7b0a3405e4f2f80a2019e05386a70e3e1a44033800512b10b1e16380bc9e4f197432d8f259d32331a78ac65d081d3bfe02e828f01790cee14e833a9a27014468946a39ef21a8a77ac0070cba196c22285129dd30c343b64e9d84fa0a1c6724d37851a3e92694c63d0bfd346632e844101be3464207418d831a34a2697c441081d0c3e0648435061d34ae06480c118dd3476064843b0ace0c3a68cc0210179344e2af89589a1b111c309860b0cb63cec14c8f7099bf337c69e4cf99a2633fa358c6b1014d3386334834899bf12fc65d4cdb897e32d2669c59707f931d61418c748677196c19d430f80a23d7a184c30f061217fa666cf631a6610d469c4cc98d4e029a658cc6504fa33ea351c1b312b106ae05b865f035606cc3514c8b8cba10dc21d8d231d7a3482570cae105120a2c6754ae199ea0a1c6944ac39e9234d24acceff03f91bfe1868f448d47092c66042dd8cba196c32f8fb7066e0cfc570422f8cba196c32f8a5b164e0d0456140a180a2028208fc9a90dcd01ae028806a814300c4031409f818e09ec3b6400782be02e405b865d0cbe05dc0bc816d013e001c050811f05ba33ac6788cbf0d2a1bfc67186b5049609340118027028a103c0a48cef00ea08bc1b38fb719ca3ecc7d2871718d61a8c03e422f8d2a0b740c48f250d8e3e8438b8c8b0d463df403e8c6a823f001c05c80b70cba196c79d811f0e0608bc21b843f08763ba42ee85d90aee34b4230840a8e0701cc03a8cb0845f047c79d80a1000e05b40bb815f00a208bc67d8cc1018e256405386ab0e061c740018f4692b33cec05c80b70cb60a2c68285dd0aee12fc67e470382da3cec66080c70edd08be38180a1000e05dc0af8051045e000c7bf812305063cf2117c7030142001c0af80510cba197c117814501c22562381c16d00c2031c5a780c10e06330a117c16d00c208bc7dc8177045e31940af8c7d80a23c42632c28304f23422117c11f000e05dc0af80b9016e014432d822f0e061dbc0538283050a34a42ee85771d391dbe0288f148ecf31947be8c868e0704040b680b9016e196c0638c651a261d9c665422f829204040af8051018201941178f10823f3cec050800702da05e40bb815f00a234946668d01018e01cc141811f014e1a9c355871f0e3a1b0435d876f06ce34741088d10823f3cec0bc8d0100e602e405b865d0cb6197c3818d351d7a103c6978025071a10f40a28d2b1a7a05240198d130bb231f42f6806504a23442050c007013e05b40bc817702be02e4028865d014233c46928ccd1e76031c6808d1d00e60a0c1068cdf006206bc79780630d221c7c34087031a6a103c1c1811f00251c0e05c80b70cb610d421c8d2f1a7a0cee2bb85dc8143027c0b6817702be02e405b80510cba197c05082dd19d632fc2da86950dfe338c35a824b049a008c0138145081e0524677807506761c8434f807d18d63e94672836704fa3bb219dc6a90d86029c19d81888dff027c34a85b502ee33ac16e815f00a201cc1418f108d2b00b40178c6b1efa322a341c0511f0916d632e8682814302e405b865d0cb6197c79d85b5014210dc21f843b1dd23bf42ee85d90aee34b42078ef50bda))) (q (q (ReplayFast.packedGroup 6 0xc340d5895f0db21c3c357868b014e03143b380e30d0d091e0b38e9d1dde311c1238f7d0ef6032c1b380a71dda1a9c126871f1ece1b040a48188848f31d41238b4f06ce33cc7764b4f98de335467b8253006e02024dcceef188e3a74356865d0cbe051c07080e7137232fc65e8c87061a06b401d81fb15bb004c69d86d89373197432f814701ce3c5c0a481671d3a3bbc623877b01960d9c78c477b988e33946478cd51f5e06b477c86b88d5b3bbc6528cad194e058c06583671dda093412786b519551aa60038c5118961a1413e837d0d591a1603a816d1e2e05540a48ef71dde001c32e865b189630fc6818c37187609f40298167006a1a1403e869f0e421aa405384371d323162342c007049a094435a8c4886773cec02b877b19660cec34246ad80ea3bbc0038c4b169e30fc620805302ce0d9c356817918b210dc05386a70e3e1b040c784ed045d1ab60038eef187e014c03a865d0cb63c5c0a481890d8e1c5c35680a7086610dc2898c588d73038c0914265800e0994108821318991a1e01d801284cb001c62186870cba197c0b68147004632dc77b81011dde196c3308c5b196208647c7826515ba3a641ee8ca307c610c44dc8d39196a31ec66e8d3504a619a47ba42659dde04040b6865d0cbe051c0118cb718b6295c00e80db056e0b2c05e82651f2a346c22a86b91a3d316e10e8c5a996f197c7b74c81990208ba52bca57195d32c60038c4c98b7001c62a8c490b2e2b7462d4c43800e1a1c30b86030cba197c6218aeb043a086417e8cb11a6e0a341258023028a32dc0ae4c9d993a08ba658cc43043a2b741bd8cb0996f180c30a83e302320f9c2554cb1988608740808eef07ba346c32e865b1372117c2848ca30b2e347a575c0410cba197c5754ca39ec633f24dcc22f0d0a0fc44dc830d19c6165c67a42658cb6099264ec3f1195e295c4dc4c8187e226e252bc30d19d126e64dc8a56988f014c02a8ca89887040477780070cba196c32f8c4718aa310461f8055050e01d40b1830d15ba316c21c859718921ad47ce8d37051a092c1268c43186e008c061803701023b841f88179152a19a462c412582de049263ec16f017931d606580c318dd0cee228833a98cb18dc2ff4ae185321772561c6350cd926e632d89b9067229da524c05503f9091e330865f1e46091a522c6ad014d26e632e865f149e29241f88a448d73196c35c8f830b7616c455e495781be1dbe22180bc8d7b11fc74946b98cba2a3455683f114dd1a8e06f8695888a02f2040cf6901011a1e628821d1a2d16d615c80bc86170c2c141828119d50c2e7c28cfa84cb3e542ea400981760d8a003c2650012197c0038f0904c90b76148836284cb001c32e865f04ca051c0128ac304ca259c32e86bd19623dfc080865b00ea0b746758f3b19f629542cb818d061631f40b481611e4a3492185c433086a0cec69042dd84ca259c16e816902c23c9c69242dd8d7a0994684865d0cbe001c0a380e7192e32c434386910e3e1a9c13d807500a2196c0538433086e3d5a132c2650cba001c32f8147004a34ba132c1010b6a099479d8eef1f6616d41328f3b0cba197c003814701ce1af46588c7500a2196c16e8c9d19fe00bc039876f014e10cc35c85131a690b762da82651e76197432f8007028e039c35e8cb118ea014432d807505ba029c219843708723bc216ec1011e760144353871f0d220b742cb8f8119190b76353871f0d2201447c08ca284cb0c2c003865d0cb63bbc13281671ebe3b7c65942658d7a16d45708cb11dde34ac2da8ae10d7a04043518265137210dc21c83f51a29099635a80750cba197c003814701c232c47778051014e1a9c355871f0e3a1a4435d8f3912ae099434a806284cb01d402880a70d561c7436a86a70e3e1b8c34e824d02020ab477685b105ba25640ff83f1000a06b41868081194e0994631495780a232b46688ce48d47197432f8007028e03847778cc112ad0c2e2da830b1e763bd4351477d86ce0622351ceef0202336c3428ccf0b2e337a342cfb119750c2e1858f5f088a3412185c6bd0b6a2b8432e865f000e051c07080231dde32c432d877d0a2616d457086bd1dde32c432e865f000e051c01180e10efa0c2c2da86bd15c23bbc6328cb1079633343428d110d6a09343514c6580ea336a351c3cb0c16184c2c280511a663bb4374856b1eca0cdc79b46859dde32c432e865f000e051c01180e10efa0f2c66680510d0a3d8c64080730d451df632f80bb0496342a2dac0070cba197c22385b500ba0a7478b8147017a039c69e45b5888e341422380070cba196c28986bd088e001c78b8cb10cba197c0a3801d01ce3bf414c8e9d00a21df4671869519e201cc2da8f108efb1af42238c651dde001c78b8cb10cba197c0a3801d01ce3bf414c80251d3a3c1c7a483d51a3206cc03980510abe344c7aa84370db232dc387830d0ef93bf60038efc9e933ba46594f079dd232aa632c447000e197432f8f17028e00740738c65053a3bf605e8d3d81ba34b6069815c98cb111c7778d050d7a32c474e8c6505321a14695ccef1a333ba465a4d05800e197432d85131ebd32c600380c701923d4c6954685871210d403a8e9d000e3bbc02880a70d4e1aa4355871f0e421c7434886850daa32c4682830b861632a2682c65d0cbe001c0a380e701c23bbc02881b30026) (ReplayFast.packedGroup 6 0x32f62228471017932ee297859e997311342eb4cb788f2137a65ac0550e0a3d747828f6100162922659c07508721be2657c0470121313606e8c4c995b0e2464b4ca982e6037434a4ca7829601f2652c27d06ce0d12651c0330192099264ec033192f0f347b88264992700fc0484c8f852617b422385d6991b16ac2184c8b89c63a1a031c36702c6018a643c167061a048a641c0e702da055409f4c81827e050c07984e88e43093c0d7872095bb2b745244c7f8c0219922b9c4450a2115b62b685730c3d31f6775815b008609a41338c4318f318943324c7785220b4263ac397072a187a638c4290cc931be3af8a4892af09a44ab4c6b8b9619da633c60d1da5318e0b8835898b714940d34c5984ca315e7cc807e98ab016c63e4c53816e067a628c2851ec117be2f78664989b14940d24c4b82fe0d62624c34d0179311e148817f0d4530fe0bf8c3e9887045408e80e905f91a160bd805b0d09295e2298a56988309ec2b185e10b8530fe14f8ea694af19d452b4c3b85ae0c8a61bc2db06492d3e310866495e709ec2b185e11d722922575c6f91e35295e14f85da94ab04140ec802894871264081495b92b60d624dcc55f048d259e0dc81f692bf189c310831e92b70a7c33b49598886091a4abc42d01251dee14f876788a202f2390c2791f1a08da38fc675053e0d8238ec32106ca0d6238dc0d30856024a329c073049e06bc329471987220e3c30f426b84d61992366c1d30d9a1b821f9c04307e5031602a80c48ca709e4329408180e2020238bc05512b11c5602a8f36861f01d4187471384f63472346c0570d191c4613e8c788e1f01d4669406580e20192386c6211d511c1e02f8956813f058404f46598c421962034c05100d107ee02a81fa846f01cc11b43cd80ae0f3203ec07100f90fee03a83fa8403015410041ff80aa07fa091c05302450fe603a83f880ff01c403f423980e608e21fec07507f91bf638e87108d9b1c7436646b78e3a1ada37cc71f19911a0638f86808deb1c7c38346f38dea1c6a372c6f50e291b7e37a86fc8db31c3c38c46d58e1e1c4a367c70f0d9d1b1e38b86c68d971c8437c468f8e421b2a009c68f00251a2e34580128d031a040094063818e014403146d180aa3d1a35dc6411db11ae632d8edc8aaf188c2ab43018c4e0c02181c62706051abe02e8e8a84130174104467f8cb619fa33ec65b0cf919e632d86788cef196c33b467b8cb619ea256c625095913a632e84e8824f016c09345558c4615522aec6230ab9156631185588ab7188c2ad44b38c4a12ca257c625095d12ae31284aa8963189425842ff8c4e0bfa182c62706090bf631382fc8caf188432b43338cbe0cca080c3eb02011ab632082ce8d57189c75646a980ba39ea003c00718b11a9e0038c568d4b001c62a46a1800e314a34fc00718951a1e0038c3e87e7056c1f94685853e3d6a329ceb5046d180e2d3866480c73e6c031416f82de0fde02d8f0087eb0394094c05b02510fce06780911d1e023a092c05b02490f562d5826e86bf09f40658367055504ae02d816f02550cee7a186de86171494751426580a2018a123c05f07a908be29181fd82e614420d5c70f0de504067d68082814f1bd438640838106029c68d40c59de608c41af40a7814e020c68b40a7814e05b478b81551dee01d47778083020209941bc8685045e0fd41f881ab1e762954657805302ce07f41078cf319ae324c638803b018a02020fec2650106341a0d5ceef010604041328379014e1a140b68ef70cc2295c1858c80814f020c68b8265010632c403a810106f208bc1fa80a71e76083c52a81ab14aa341c662816700a6032c1b38f311dd906ae03a8eef194a32b435683670675029e7778083020209941bc822f07ea32c403a865f188e295c74e8c9d035607f405b815f048e341c1f98cc51e42197c06583671dda029c52186ab04621c7464686bb0d710fce3308f7d06170f8c21842479dde329465680cb15e507f67778101193a2bac301865d0c2e184c330865f1e2e051c01180e702ba0bfc04681f707721552041c2651dde001c0418c551a46343c65a821504363a740298cef19ba0c340d681fb0db21c3c35281fd02da3bdc78b8c7b029201c40628255006e01f20fec2650106001c62a821519de086c66e81ad1a463a747778cb500a60c340fd86d10e3e1b8c68781010cbe0df466580cb06ce290c1558231049a1ad467f408382023bbc30186170cc201d435482150436311c123816d1dee035478b82750292055435a8303061607f40418cf307e60d940cd895b00ea197432d816707ee3bb4219843707ea143c678830d12910fde30986030cc2155c0628c6b18fe319c18683e3129a152463b43f38c06182c0d3831f09a6194a041c30b0cc209d462380750cba33946478c6f19aa33dc7d7803b04a606b40fd89490db20fc438786a5010507f66238ca9195a32e46538c63190633cc0d680c5006a01f4350869f0e3a1c8436686d50dca07540fe85870559091e7778c470d5201d432d81ab12ce33ac6638d091a4e33640b0827b019606b41238ee1016e02e40bc8d25191625642af85630bba0632123c1ad04f601d408080e101ce325c01d824712b207f41f98adc848f159c1ee8d2083570df47778c470d5201d40808e9d045e0fd41fb83f10d5a059c4dc80b70156091c6618cbf197a)) (q (ReplayFast.packedGroup 6 0x15ec1ec820d0ab11d4603a807100e61d642d485a10b4e1e143c387510b3a33ec7d9859f0b5e1e3439e85fb0c8619e412c8335054a1dd479887708eb31d6c03880730f0616ac2d187590f721ed412c82a50ef201d4039859d19f63ecc2cf85af0f7a1cf42fd86430cf20ca41a787728eb741143ad85ab208541160398071198b073c12d475b998a1d6a821ccc50f091dc63b8834f0f19410631a866aa07f190432a4c598182316281ec61b0b0140ee064868ca073034c04a5037849e0d7a64bc44d0532175a346cc970d1908060d9820095d316342c58ae8a06b0e8477e503387423aa2818c4f70d7940be5dc83a11705138e07984e299270334649502d916a22e41d088b6a05726541d0897ca05305e408e4ec78a7a00a20dec1bd1d8d143e22584e50a1d17560da82088ba7174c05d85d4a04f18b43265025898e13243c9502385aa17fa7f1c56b1fc5408623c849aa03f13940a0501d891e187a80dc5930e851a7634e807e8d9f1b3c0ea5019854a0dba80bc60f0959405630c84b0a027349c258501180b6016425f8686a01f0c3404f500d8b423ee2805c2311cf940262dc9007867e3b92802c1b30e2d40060e782f293570a044d54fff8b4a19927fdc01d002a189c31281188c07188c3014ff58bee0bba369c5350aad061e0c387168b071c24369457f8b0618342bf4e35816202a40d34e118bde089a705c62b0cd5375e0d68fea9ba3190c7fa4dcd816a00846e643f987120fe26e6c5a30811325e0088005192d36e616a8f949b6b16842aa43a5874a356e36586929aaf18d43374d478b52199264ec3851939164e2c98d471ff60b3a6a3c0b501623ffa2c9ce35063a3fec02e85931c22016c6e880b301621cac1868d571cb1164e7fd8d5b1c16351c02d80b10152069c6da80c70e6a1314399805b00be373402e8db90c8e02d4054805900d60fa46eb8699076e159c36a84730bbe164a705c31d1c69356e71a831d09763fec02f80b100ba382c059872b061a39446abcfcb06c1351e02f805b00b2356c6a384bb1aad38d67fd90011c69400e31985b90cd538d602d805f1c7638d425d8dbea00302d405886571fff18fc2884ffd867e3b427fdc4c30a321cd27fcc015003e169c2d581f69fef0a8c1114ff580be01742e285829fe70d3c1be4ff187e2105a68cc5a903e2346417e4fef80be01747f6c5350b0132960b18ca49fd709ec38b468d8d1a29227f4c6190c3a071a7f3c4c912193f960d68fe3851229227f0c4ab02313f7e05c80af034d138e271814699c305ac1458ce09fbb0e6c30f4e9b89ca3a6a100c28104013f6e0de82449fb303bc0934fd79fa6187a7eac15d01ce051a7e9c44d073610227e8c80d0fae03f44364fcf8fca01ec3e54fcd904e16244124fcb8c7e0b3a7e4c65f0cc93f1e2e28fc58c8619da7e1c95907d13f0626881c09f7f14bc2a54fbd9f6a17e42cc4fbb8c56192a24bc5f9092e153a7dcc5350aa93ede171810906053ed627784d89f6716c47d8c5310b313ebe2d5808d04e13eb61d783bf00513e9619f836a9f4337c46fe85971c093e760f1826c9f37078c1824f9987760fa2637cc6f04c93e5631d85310bfd1ae632186b89f1f0cd433c4f8d85b60d047984f858a5a17fa7c1c63f1da53e063208ed29eff16343264f7d8742126a7bcc5a10cc93dd61f88e789ee718c47b8c4c90c9d3dbe2658f698c5e193a7b3c63119a53d9607a8f589ec713342554f5f85aa0bba7aec52f0a993d662658ce29eaf14bc11883f10b3d3d5623f8e8c995b10d46564f538c4e19927a4c4ef09b53d1e2658e829e8711e424e4f3b8a5617fa79cc04701253cde2dd8ee49e6308c419141c38386071430f4f2780e609e45304f258a2202ac2394f2381be11ca790c075086e1be278dc28702d63d82130c0d104c2024a78cc177065e04fa78bc0db1e1305c405e4f0781b605cc05e4243851a097c0db82429e0305c4148837506b115462c685509dfb14bc2a74ef98d52088a77bc2a506d13bd6296853115493bce2bb820887f7165c1fd4a43807a290a778c297017910b621680930b4a11ca775c04d00513b7e0d7825304690cee13c82ab067608d276ec279035e093c11b4eb9887a15841e64eb582ea3d3a756c177065e0a5c1ac4ea980f6106a753c59b1d470cd411583329d3b03440494e8b846216cc7114e7b811a057265fc335197d34f623b84c5093934ee296854c9a730c6c17f4d37863a3a8269ac1e305f90476073813e822f047400b81169a6716cc3364d2b866a3e22693c6190aa9349624281c09a4712142554d218c26199268fc0d301253476167860d0aad346e16a82ec9a33186c2ad4d17890a12b2270c4f709c1345624284b0864f0ce41934d1383e20c0a688c2cb0be1343e265864e9a170eec2594d0983d60c12683c4eb0cd5341616a833f0625340e1e0855a99fb131c24e4cfb8b66167267bc19b06f533d6278851899e70b4c1774cf18a7200a2677c4ef09b933ae315864e99cb0b2c1c04ce3893a17d43274cdf8a7214dc0144cdd890a13a266dc60f09d10b1e03a80730b390ad615a82c699b3173405e41998332064c05e4cd7821e0c0a66ac181029d334e263864e99a307ac17e4ccf877612aa666c33506d5332e16b8328999306dc1224cc780ea01c420b4cc580ea01cc65d4cc3899218a43274cc1830a053a65fc18106f5) (q (ReplayFast.packedGroup 6 0x1f6e0c287daa0e713dc705505d80360e3482dc4b10103039c089404f809e020419381471593008c012824b0176103a193c0b70172416a08dcbe91cf2301a040c04f0236197c193808104560fac564904f20b924b616a82f08103197c193892d159222944548081112941c67418ab4a0d7118c05e492d8cbe24b4835906f969e2efa835c3eb196d418e0c0836a89c31384604492d969e2fa208dc04f04560fac8299063023624b4835906f20da41c47b88465173d3dc63158f70a0e308ac65d506f87d632ec44d506b8cbe2d3c1f58d0f20d632ec5d8506b8cbe0fac65d8b4f07d62bf42328bf89a1f32ec610492da0a608ac1f5892d20d6343c65d8b929a1f18ac232822b07d632ec6878bc8a0d70fac65d8bdc925b197c5a783eb19762f6a08dc04f20c60fac835811b178233bc4964fb581ea0bba08dc4651f6a046c836c62b19a53ed623c865f169e0fac6038fb5186541ae831865f169e2e5c5f58be90c56343c2328bcca0d30b0413a50678c6e0cfc33650658c621932564c32f1591418e32f832f08014186012801b0231417e22085550736103a82eccbb17b233ec5ee504f89be167a3b2c39b209d07160e28764a0b7092c013840ea0b30cfc55b505787723ee282ac6430af5414e32f8326a0a313b428d504f871a1552826c34f1591409622685d89eb330cc57e8be89e3332ec2cf891d0be6343a6f0c3b913d5366e07e892099fb14d464c4ca18a5a161c2a548e3857a238a64fc1850a39326e3108fc8993319042bd4b3f968e16e459f4c95924e03f45de4c898b6616ec5ff4c8581fa1f8263fc5b30b7628ca57ec4791f692b5631f8c6a957303f43e647bf88ee1efa4f3ccb71799100663f867a809f100402747c388ee33f2200c1350802100c099812f011a1f0c13a89e7057e3cf24f3c01f0166092a3e1c1b703ca1f0a4eac4c91ed124b62328ba291cb16cc70547c586723e223e1c24b016600a23dfc0fd19f91e5e07e8f588ecb06dc2ab47638cba19923a6c4c71ed11d2e07e8f5e8b0b03f424e411b98123d1c55c404f809e1d8c2c28765023619741f5822b080211943a58f1913aa407c3a686648e9f24b407e8bc28e9b188c3a68cbb0e9e1efc3cb80fd20991efe6658af08e9b23943a6879701fa2b523cbcc9f192a19a4650474d99962bf22c2c32f0cba1994300867b0ec6100411583eb08ce414400a811b08ca407c311879700ba1814300805f0b0a188c4f3874d0f861f143df80fd0b723282639c5b91dc927562328ac893a305b405e476387d608ac32e866508021d8c3a58f190c0219ec31189d113a91d8e200865d04560fac332876308ce41423b1c6230ec52b8e0e482f2810316341ae404f81021974027832715c531a607e82ee95cb16bc2f84ae387d608ac8298ae319962b92571ccbb19962b8a630c0fd0fa9313e295859e987b03f417949eb83ce15724f3ccbb0f7633ec3db48e383ce09d23a7cccb11c51d363a68cbb0e9d1e5e3cc8cbb0f2d239e0c2814c8103013c04084010e963c642308ac9203e2b243a5822b07d627ac032904f141228344648a0713b616cc27881851bc102060278765023610043a58f1909ce100c32e846113d6019463f874b1e322b245a78081064f188c3324081a03e3c7411583eb064e13144f38c3911ce30f404049e78eca08ac1f589e711ce020407e81851909279e0e1824b0a7e02cc30f80f100510c9e821832713cd2b2633e867b0c86325a473cac911ce311607e8d3c9593332c5644c3d81fa06146cd4c3987b615fa4f5c74b057a27aa3b2c019002e092c05b813e8e9702b4055824b004604fa0d2c63f0cf5046e073811a82d70e7c760408191ce2392032c16d0349013e210840108061974115824d027a0cbc11f86650c0219ec02790510052037c0f28274809f188c31083eb0822005408d841d0ec630f402f805d00b2013c3a5808101fa0192040cc9f192a32646448c9b187205ac01c828708760304040474b80ba016c6398c5d18c231a407e830d0e951d8e3b18cbb0ec930f63ce879f204a33aa032c05d00b60164032874b189e31141868c3ca0a7286c65d8a1ea0a308f409d80bca09f2b54826cccb15b633ec56b4f19852e3c640bb801d01792b566658ad4a097280c65d8a0693ab275451e8f7b138d23a624e85fd05dd239e66588e719f623a2472cccb11c9412607e8150a08f33ac495501f853217624f5d01f06f90c9e19389d18b3e17ec297832913a10c9e4ea83271479279e4f489e113d616344f349eb93d23eec4f5504588ee3e52821c4cb1029407e0b681a0a023061428f4fbd8d42199252ac1e914a93c962c490269e37015478d4f17818e062a785c4451e493bce2d98fbc885b034c2164e9185223c5a653c035194d34ee23f84e08e23032c388470f886a1c3a032c02d00c9143e0bc850e998f05e480f4c8b82f63c2a626c5871a75255e14e8ef28e3f05fc38f47bd82e631323dcc3171a11051606989568287197432f8145004a050c05c840f02ee020a350c0b100b2017c350865d016a196c8088513000d1ed616f833289c705e4271478d82f2322a3c3c2951d211e162058409090a1e0e1c684b08ef315ac34644df8bf2137a3bac44108111dce229829901791dc6298859e8ea307241cf852b0ab11ca63a887288eb71844199464b8c5e192a3a8ccc70ea11d6676982cf0afa) (ReplayFast.packedGroup 6 0xcfc7c4509f839e30f2027c461009d25867af8a96918f06041b7476585320cca2dac2cd0b6910060c2880a809f013c09a8765118e100445b88d511fe42ec46445f58c7e19da200c04f0bea1d9446383eb0802260c85b8b5a880310041f5909f12c242dc581509f87d6427a853cf030b5e19dc31f8a852176261a84fcb571e0616bc33e8335214e0da25abcb57216e25fa116c63b0459231e02785f5026a3f1c84f88c7217a23dc45e892112320e840e7852d0a9d42f61f581351f8e42fc7e390c3176642f445a50c3922e430c48e50bf892a2ecc85f88b4892b245c46b85310c760b54811864f092a0bba463c13507d6231c5d988caa13f17d402790c7213e013c2fa90c708020fac3df80fd21962ecc78185af0cee18fc7af8a74a19703f486490cb00f6054c8688f5f14bd43460c28f5f15522a5c867c63f219b134c16750cb9ebe2532864cf5f14d9431e1f589f71f8e0fac4848fc7210a2ecc862ca27145a430e29890c18c7e19dc2d78598a10b27ec4f9863f210a19da484c6cd216e23ae4fa8f2513e51b3649d8f25127917d609a85f50d9a242446488eb0eca23fa475c3eb12063b7c48090911e0616bc2bf81f91a2223ac48f88d48d9b013c2fa86cd13062d6c85ac07b16fb0fac20b46cd8eca17d402786cc91f7011404b46cd87d6424436688fb16fa40b685b8b57039e0bb416a8a6896fb3b7c4bf89811e0616bc2bf8b7d1a2225825bec1f9128e247e16a8ec291f72d8485b89888d9b24d485b89ec8beb04d402786cd216a17d447b88bd11da1d9448c48ed839e0e8447689290a9e17e4296849b124223ce26186ac91db153c2fc84c7093517d63b2804f026a1b3485a85f5216a0fac81688ed11e625b448f891d1dbe40fc48b48f391e623ec5be88d30a5e073c24b8c6585aa3192476d09107d643044b6891f11da247476f8441122e1024320839b0af6235c2d79066a18342441f588f911e623ec2208f031dbe10242d788f507363262816c3eb116a40b420a45f5826a17d285fc8f3217b234c85dc1cf1a3517d626385f4a16b22c43b283eb216a233a85cc6110ca942d646388cb12db0e8465d841904a640d2366c765009e1b344b6909f81fa0fac4b790b7216a2de27eec3991fb925be4b9909b134125b61f5876513ed1b363b286cd009e25b44b780fd213e2df61f58b7f1dbe40045bbcb7d11d22dda4b7c0fd07d625bc5d989a7134a3b7c474899e92df42441f5896f12f225dc7818edf0b5e25c464c839b0ee925b64b6902b213f01ec824502b88d640aa5bfd00116fd40ae07e879705e6073c5b6496d88d640ac3cb896ca05703f43cb82ef2056427a366c6cd0ecb1d943ba4edf8a6216ec2cc407980f232ea366c04f07d642ec19090b9217a01e61d08f03050a106481a807b00f206bc3668edea17b42e41f5909113fa41bc78185af0afe17c422080df02763bfa85cc3eb217142ee65d90b993e624ec85bc07b082d42d64b98a71125b073c49650b3889a02f2858c475093928a603d825a93ef24fc51489f7215f0e8403d8418a15b011404850ab85aa343a854cecf1401429e15185f0a11b0a8c13746059ebe2a7a027c04f026a181484650a583921572851c0fd21430bbc84fc5fd09414236160826f04e20794328c0d3012117d632785f50c56194473f849b0a92247a837c9f313ea412e2dd8f0291d31ab426188e88c0b013c302823f0882102401080252095313e627855aa0973eb42aa855d073607cc0144d0f83920bb2572c229121b324c13a46058c0a0b142008d0f07d6013c825890d0c0a1004572906f17822efc5ad862b082a2a0416a864d0a920bb2837c22b07d632ea687d03f1a1d412e4868ae50456013c09a83eb19762ecc47b80fd1ebe29c2486cae5026a24345d689190e962a92486c60504560b141f5890c8803197c1a7840095cb1814115804f07d62b92687c5f108822b82572d04b15ca32ec4fb8bb387421052572c2c514522436572859c8c0b08ac09a83eb0c0a326c7e3890d176632ec6879047977e3c945da4d0f9976343c6cdc9290e962ada687cfc7098e32ec6718f251b352ece7e3890d1766343c5d64bb397661dc45d54bb38ee2245c3a58aa2921b42344868cbb1e4a28c2486ca290ee2289a302c22b009e424432f83eb0c0a243465d8bc1176641bc264846b17452ece31a864f20dd24365d98bad0ee218d45d5859f0b3a14ac2d78c991762193c264846b173d181632f8b4f0c0a08ac027813507d6243465d9047098e24a45c4909d81fa426e1d0909988ee1282823ccbb208e03f46718b890742128a823d04712512436302813507d611ac4864f1988ee1272486cd0f121a131c2628bf89a1f30643df8918921b08ac48680fd1a1e34f45944d0f8456243407e8ce31a1e308419f8aa8921b3c64486509581fa338a302c65f169e0fac027822b209642448468fc90c02181484a8a2913ee131c84bc4771ef9425665d859d145e16bc2dd857b144d424e278851aa1230e4c22484089a1f343c619908f9f12301a687ccbb1a1e3e245fc508d945a32ec51d508b83ce09ba3adc75b0cf5422616a847f0bfd421e53c833f173942162d78f02809f013c21082c104e1420e2628ceaa103107422084ab090e1214207507f830a221a83ec107005141ee3128fc8a0a3061482850798c6a13dc33750779d062a6a83ac0b906c1))))) (q (q (q (ReplayFast.packedGroup 6 0x23e65de8c2f0996193c2fb862d05da308c0e488ef8a6a15623fbc3eb13ce2e8a270c135009e108c27088ef134e102c2268ebd07d623e43fb891d1eb233f4496491d977e33f448e49a789c2169c1f58fb911f21fdc496c91d15fa416a48ecb9720ba2ed247ccbbd17ce2bf4618435d8b4e0d74675858b0996415c5da48ef89c213241f58ceb0fef39e45f54423809e189447c8485026a1fdc49688ef134e247421188a6923b013c2428135134e0e7c1f5891c92e706141b74423884625ca4d3c8b1096203d486d88e710a1249e68d88da91df013c47c87f7125a0eec02788b1026a121431284ab098623bc4b98927127624a24b9c65f0c7e06942fa832d1fad23be24284ab0986013c45881350b4e32e44778927927640445a448ef8b4e22f449489271f7223bc49085e9854a17a2496ced5026a243c4cb892d073e0f047548b6e925b30144588b2d054a04d44878485096203d44968b6f00f60542496cc050b4e32e460385550a6a2ff42f4c58b0bd11fde312804f12e61fdc49685ad1f9123de20a88f6925b1894211c4231f911fde47c8485096203d44b987f7112a24b44144973877623e409a848512e6269c2558b7909a230ca5becb4f18652de62618cf4934f12141f58b7f0b4e2df24b9c04f11f204d424283eb134e24ec1cf891d876e247420a8b79205a25ca48ecb871362247449349a7877623e4242893a91f301e41db89a70c4a197c1f5905f023618fc2fa844d081e0e641cd84b111f2187a82fc4e107d639e443f44e187d613845e6505d89de400a65ccfb91971416e5ef904d8c6616e486f504b8b4e349a270c47f09c132e631f81a50cee0d5465c49a793aa269a458d04d11612f5e4c68bd721762a3a823c39b1a5d269e4d38ed4a05b073c2a8502b8b4e15524d3c9a720030f047fac5a720bd3b564cb8bf51b9b42ec54d4bb38b4a3f225d8c38d0ee92dfe5b7890f123a265a516c2b9043d013e0278a2c934318dc844404f809e04d4242905d13421dd25bec3c10aba23d482d4b77839e24225abca93164a0cfc5f84ad589de3ff2516c9a100f127de2d18fc8934f10341c683991275268602789798b4641ea4b8c4c30c9d24ee25584b1098603d449d490985e224242a7496f81ea3d7a4b6c07b1981251629c81db0aad24ee7fa864e926714e40ef8556923b01ec20c815112130e7c07a84b091ff27cc03d893a91f303d467948f5890a0134476c049096123ae5d681cf1a362a02474c33f06d1233e2648ba0918f0d84199404f809e118403c48b78546231a382c5a3169d1b6636c87048f9f29dc6dc8b848d9b18b432746638b7618cc33544a187d639e224ac3a1094108b6308861b0af501e6220840a809f0fac02786630b4a16842d18079092a3f1c3e78135116e1b3447f890111aa08b448348b7a08e2eb2366cfc70d9a22dc8538bb0916f3f1c5ab902d130208b44a346cd940628144df822d1415125603c804f0b46169409a84950d9a2d6c481898300f63adc0a846cd892a013c09a80790d9a168447f85a5116e073c86848bb897e35da45cc93314f91b3624a8079009e168c2d086cd07d640b2366c5a51b9a16842d186cd21220fac4c48f031daa432a366c3eb205a25fa24ac04f0b4a168c09a8079126a27b4464807b0b462df44f64079809e168c2d085a50cc60fac03c8fc70f9e04d424a86cd117224644948f25124122e63df8b89183242bc4d946cd93ee233a24ac04f0b4601e409a86630f9e1b3447488b90b4616841f58495123a25b447c44959f8e168c1f5849512da23d411688d2892b3f1c2d08135092922e62d288b9026a230245cc8b91f8e16947928135117522e62d085a5026a22e2474c6630b461f3c7e385a10b4a0fac86988e913f625b451648e991d225b447548e9826a232a3e7c65f0c7e069456a867708123f4c1cc832d0c3d1b3602780790b4616842d283eb0d9a03f43e790b5200243223e7c0fd1ebe1f92366cfc70b4616842d286cd0f9e25b4475908491630d3c3ad47cf92124312366cfc70b42169436690d712851b362d285a11f8e1b3203cc04f0b4616842d283eb026a01e43e78919119e22f447688f68f9f168c2d085a50f9e27dc07e900101fa25ba3e7cb79216e268203cc3eb11621f3c4b6804f0b4204d4474807911ae24ce16a8fd105dd23a63e790b5116122d636a87048f9f013c09a88b50b461f3a45ac0791162013c2d185a1116a427c07e83eb1dbe40ac5bb48b58b46168445a48c38bfa0bc245ac0fd16fd22c645888b507d62eca45ac04f0b4a168c09a8079116a03f47af89449163013c2d2813500f222c42d088b901fa1efc47489a4916316941f588b11266427445d8edf118524ce2d185a512e2412c4bc48b18b4216944d38edf133d01e602785a3026a42442d083eb00f224cc1f588b11b9a0fac7818ed58b5e15fc09d820708823b52499c9f3119601ec20b89f2916324cc4b688b09267168c2d0906f13f922c62d08a2f1dbe289a03cc135009e16941f583210b42168c458893b00f224ca86fc4f10cd54376307867aa1b722f448c90bb11b5436616a863b0bfd435e31f86770b5e3c0c86250d589962872869c6cd1285434668d88d499e315742ab83c519e1432e4bf904b1301431e16583788dfb1bf47b050a5893a128c2fe839f214a0bc2273c4e70c3d430e54f90bb133542fe19a866ea17b) (ReplayFast.packedGroup 6 0x3dd44e04d2f820e12c25bccb7905be043c679c1eb06052de609a8b79023634ec6798f691a5d34ee5eb88149a5f28ec50b8f7513f5343e29885b10b3533ce7b48a2299c716042bd82070bb1325616f810f05fe12c41818319090e12240fa8e95015238d43c14a1989e213b450c4c45816609125ebc4c910152dc61bd821706f924ee50789f11d1a287a3c1c09302b9046e1dd811a8c0b04c401442e785ca0b9c014411b826a24ec27586051d56164c08d84df17fa12c408681070896113c0dd87830739046e270811b0c0a24ec30c8bd702fe0d3c2858fcb015e129c0d3815d012601142ac4605992a1384302493b8236197c5b7862319c612c407a8107021a24ec31f81a50bea137c1aa8c4519e6187a49dcb7119c6181630284b101ea24ec1774cfb869e0dea49dc5fd05aa24ec6444b7199c6169c5b84ce38236181432f8b6f0c1e2dfc86e833519c63e5c4244ce39f2e1fbc77b888099733e5c4104c95a096186423a8605192a24ac6444c9593aa1812644ca9314ea2adc5f3c4ed1d251d4e69784308c0b04d43028753096203d42708be698630a341224be789d63d7c5f34bfd82f2142a5f3ca9b15121af453547538c0a046c5eb834f17f918163a9811b186212c407a865f16de2f9c0d2860497cf0cd41a78f5f17cd311629b85350376175a618c11b21ba046c3078b7f17fb186419a865f16de24ac5f3ca9d12963bdc52e4753826a1d4a5efc2990cf12f5e30781790a16114c33c4b878176142a481c3331d96187a3a9cb790ea612cc07a888b1ebe240a3a9cb79098641dc74189028207040c3a9818a96ff0d3c33d4b7d95123a3453549039512240c5354b798b4e412c5b8c4b11fea05642184b6f8c463de208dc13502352cb62d986370cd5279e1c68408934f0fc467744df8c46197c17285390c3d12861f88ef28237128426f83bb023622144da88a9098612ac23a84ed1d26219a3fbc20d1da5046e08d85a708621fdc27689a68fef02242d387a90fed26d6276851889430eec25049738b664102479c5310b763a9c77244a1936a25cc26f84a113ce23cc57ec5b315c713c482048f397d213c4801851911e62f7a4f3cbe709e2198c5f085350ab242ac54849b589be13bc47584da934f169c21885190986056425949739ee2137a47bc4f11c1523ae23a85fd11d5137e26f8c0917a623dc1cf83c1117a2dd247bc4df18122f4c08d847f11ee3a345ba492985a60bb2493c5a1169d240e49d84751d19137e26f8878894b183c25282ce8fef15543c1c6190a7214dc83e84b089bf240c3c184df094224641e08b710fee302c1f88edf207e2ffa481c7830942046c47b8903123316cc27b9040921f343c2ac4903a0622dc247bc5a7086205642d3901289bf0eec26f48bd87e21052211c3f119f608ac199833508451e0e5e6850f89ee11fc26d44df99d624ec26186190966156407a8ae289431684829440da0ce2a2208dc50f05d6046a178c5a720ad046e25081351d7a046c02783eb05e24004205844d19fa137c6778edf17c22a342d9863721bd0bc6027811b094204d41f582f11cf22fc47b98a9485e30fac76f8cef0f0616cc8008599081a14ac2fd8399071a12c407a892105e11e0e5488be105aa400429a82ed081a07241c6855889bf137c7d98e7917c9137e73c8bee8943013c09a811b09420fac3c1903f09be30347d98c0289bf3b7c26f8c89179618dc27b866a8f071e0c6078aa10c620b5432782ef098603d4685478387d6137c16a88bd0f0523ae7da84b0917b0b542d383c1208e343c2ad44df953a137c54444a1826a0fac3fb84a116362ccc26fc5b309be1662250c3eb026a1fdc7d98ebd117a128460185350c8233f42c0844d053a1762250c4a1084522f6311865f117a199416a85a70f070bbc20680f507321e0a45ec6230cbe19942d3840d07320e3449d8a9e8fef2f3c6068b2f153a17ce27b8ffc89430cfc69d8a88884716cc2cc85f30cd9046e3fb811b0846128447588f7188a22f247bc42302361fdc25088eb11ee073c622892691ef311448c48eb932e243c84f8bf48fef046c76a813507d639e45eb44a191d6260a1aec6190af9046e21183eb02360e7c1ae84a107721fdc62288f691f316bc2f3435d82360e341ae84e18c46169c7e4435d826a103208dc423009e0fac08d835d09c223e43fb8c4509c223e41f587f7120624a42fa8fd31256236a481c4cb1d6e338a0a9c07b030a054a47cc8b10b4e32e44818d9b099642542d3864f0c5a23e2481cbbd1306240c58987c3854a25ca270cba3121e03f427087c3180e17d47e98a9b1257346c490c1c90ab1138660285a71972301c82b8bfd0b16409a1aec11b08460fac270835d0fee24744da892b216e2e2a48ec4c519e91fde4c18b5b216e240a1aec5a709c2013c08d84230cbe0d745be84e1009e108c08d87f70b4e24747dc89211a7924b615285e6924303f48268920923b325469e47f78b4e2ef45e08fb9209a2ed21aec5a706ba132c3fb891d212a24aa48ec5a71f7642942c580fd11f3415c49047f7992a42921aecbbd06ba2f02270c11b084612865d1890f01fa3d7c54d411b8846013c270813511620fac75e87f70942102c206844d073641542fa88f902363dbc2f4c983162617a45da44a18b4e32e43fb83eb0236169c48e84cb0942193c3168fb917bd24761f58e79172d)) (q (ReplayFast.packedGroup 6 0x2ea47fa8c088847061c08d85c10c56108c6698ba28847061c08d85c10c8e073424182df08462172241c62b1d0a193a0c3c4e10b82046c0c388a9210621c20c3c11b0b82191c0e682df038a061c260801f004231143da833509061e3c2658ceb0f51120e241878b1fae1e7a241c4ef1dad061e08d85c10c8e07340c38483110a0b7c2d9908312f624b47718b0a89072e648418bee830f046c2e08647039a0b7c0e281870f122d843cf83f11a76120c20a478989963dd47418a76830f420c27788e5030e2d722e0c5c1111617043c4811b177e2fa42628ba68f13022427988108b8317043c481cd13222fc43d3879d09822fb23cec2df0b6624b47718b248f13022427988088b8313842e08789039a2dcc3d684c105be303c2118c0a8f13046c04484f3140211e449d46fd89de19ba2e0c4e10236170437e8fef178d1bf6044811b0dfa13cc50646fd811211e427989fd14323a4a2e0c11b0b82073437e8b5f0f3a0fc477984c117851bf62e081cd09de11e43d286fd09823a4c3c447a58b823bcc3bbc3f110c91bf623c8e9317191706044811b09e628f448744f385be13ca260c2df038a34ec2d08db50982155a279c31b19a113060988f9e89070e7c1e5c1eb0ab1071608581f50605022609a82eb1382022476d811b05d6120c0e2887107963d2445443cb923a2faa0e2c1c502360bac4e0808909060f2c7cb8b9d09e21954331864117290f2e32f8fd7124e131423b88850c6a13c433584c10cc616bc2d983cb19fa2f820e2c11b05d6270404484831db613840e28b8b16b63d245b341c589c240fc27981c516d642e45b241c588f207143e744f396c207145a94187978a269c5cc4089826a270404484831f96130c0c384f3109222043f782a50a3213d61b484eb066a0692279cfcb09bb130c4da4187830e022408d8483025a3e5c22e850b1f8e32e416a8869208a21f21e2c3f11d1a13742fc84eb2181061e43f8f970905022609a84831382046c5408b030112157c1e28187054f3e5c44241878c8e150456a81870b660b1c2e0896314b61ddc31b8b2d0cda13d427985e30bce0d0c15386fc8b83419c4968948830f2a444c787a516460b540c38d1a81132c0c5408483023602242e09041163e11e45bc8fd717092de65cb82d516f12e5e7ca8b79957a409c53b45c182361702593c5b320cd2c7e5f78be513262c9c2d8892c838b33bc2778f4907e2198c5ac40898b4e022409683b916f215540e2861b1a760ccc05983609607270432f89268b832b5458185c105aa42f48228b1e8b832a342788662830f419c7fe8ec31f4a072c2e085bf09ea061a590c6111da52c0e5ca8b0b210e3cda56accef1e9213bc1f88b031ffa29a2540ca8109050f164e086410a6a169c04483c50aa92a0608d8a811f2e2faa540ca811e922c8485e8a8e95032e5c5898ad5150141065b08b9d17762f14813c3f11f65404e2d88fbb854a1792503c39f0935120e4e084830c7e19544e08483140e222c09a8fbaa0030efc2ac4fbb89c2046c7dd885d1fae21e27ddc97d16aa2c345d28b91054a0fc41b48335034a13ac26e4a07890627047e584c309c2046c2d081352002281c5b182d505da07242ae839f1f76408443c4fbb92fa2e447dd83f104a610625b1ca7b16fa11e45444a0796aa29ac5038b62a0032e8c54d8bcd140f346c81081c9073e15724fdc02709bd271e1f88ede890704d408d89c713f6281c7fa848310f13fd65ba8fd717a53dce23c8e8d10b92e0e1468332940f2e447aa8b5493f72e8c5e68c09090711e424149c79382197c2d38b4e938304d40e64791889610220e6c1cd0f22285c08d874d13fd1e4608d81cd0f22282c27089fb144611e45f38a3a8f2313840e687910236271c5038b8309963a0c4e04f6f9d0627227acc5af0cee322627585189707132c7fa4a079eea27b24e3c11b140e132c490ce83138d243e4f689a714191e4608d874d1401073608d84e1039a1e445cd8bd1098a046c3c88be917362a4c23b82d509363e541cf892b17c51bf637e85908f231e4448784c50f22243c49084791d1a2dca490c4c5180d243e3c8902112423d6423c839f1ede32247ca8e8d121e2e0a644c47919113dbe16a8e8d14e93d6608d8f5892431e4423c9021073e2adc16a8d1b124214ac29a85ff0c7630925d3cc07196e30ca3c8c11b174e2efc7ba8b5e839b07343c88f6f1ee52d964798b64921f14d44874f73823621a23c8c11b0e9a2e420e6c4e10e9a073226dc5a10da5120e27b84da839b046c0e684831eea1e423cac5a10ab91e467b98a808907073408d8f7314d1073608d85410f2a1e444be8ba316aa0fc453d82d505da07340e58e8d0bf21204241859f0d02094c37b83a708313fd674189bc925714d44954cb789de146251ecf49196e27f41f88a3c9eb32dcc7ac8bd11d1a301a7f7cf49196e2e3c1f88c329faf11e47464fbb96aa2e445d183f1209d3d2623c8f489ef307b42ae4d3b8a7214dc30243c587663fbc69d85568113169c00d8089078a1d4a7b8ce0b09de21a27accbd108f22e9a26fc023091e137a765c2e7066538d600f81c7048202f26cdc4c5099221d20e2c1c5188b31143024d3b83b6181264acf9710d12de629b855482370eec5bc84e1192a04d4270811b1a76202a5fec63f069e2dfc766845317f934ee40288091cf20fc440849c1938e) (ReplayFast.packedGroup 6 0x16242c68a99054e11fc7e389f709d63a4c53544f58f5617f427a493b8a763b1a487c5fd03a2430c3d547ad898e21aa3d5c5fd02621eac4be87ad0b822f5c29784c3021e0c0c25981c9121d1eae50f87ab127617024becf690f5924ee087893b06051eb62fe81d1144617f40e885c1021e0c0c3d681311275254626181cf05e63bf407a876892133a0c4a845fd93aa17f23d3c1cf05e60bb407a85fb121e12c23b4c39f096517f648481d10ed225cc26b87a708fe17f23d3c5f90f4d25ce0e88814921317040e88769026a26445f48a17039e2a4c29789088ed317047cb89730992043c181813502623a0c3b4893a92e7043c18181d102621d0c49dc1e903b224dc74083ad096124de0ec81e9005124661b08903853e0a6c2bf47cf86220da40fc8ff68f5f04d47cb8bda8f5317147e38c470be117967ae85e5049e1dfa3d3c5fd0a5e3e5c5f447a59d06270a3acc4770a5e269a2fec9a70bf91c1668d8a848b831c143a685c103a2223a382c86b0b83170409a81d10e9a1a767cb88828bfb3e5c54945f390aa22ac77b87fa8b8304d464a45b78b5a1992153c7a7133107460e882a7078b022444341d183a20a9c44541d1854e04d40e88bfd078a17f4287852f141e262c54481cf0c6a0b542ff890908ee2e421e2c13503a22ff415382df06320bfc0aa837b066a224483c887884b32f4c7aa8b7483a30a9c0e883c5026a14bc2e085fd04b2262c2f9894a84b30a9c09a81d104b214bc1e285c10bfa1a740e785b71a3640c4535469d941e17cc4e145fd8d3a267212cc2a703a20f1409a865f0e0a17f412c87a70b6e246434ecaa1217628922fecb3316362cbc52e84f7165917065998b1b13be268452e45b7941e13d685d8a8883a30b7c3d282a7026a074442583c510f22d8c27a85f31fe913d62f98ba883a3197c38283c5054e212c0e88259933a252c593899883a30a9c09a83c50cbe1c1442585fd0f6a08ac208852f029217042cf877f09ea40642d985b71cee09640b187af03a2030c659869c8bfb197c38283350b833bdc27acc0d153a17cc5e743c5826a04b43ac8335054e13d43f885c1078a073c68d82ed0bfa2df21e2ca0f078a27c22e0c65f0e0a170477b87a7953a42ec51045c18a5e297458d85c113bd1d862688fca89eb04d40968759065a1e9427a4759834a1f3c28544f5854e13cc27a8761054e04d431f808912063dcc3ac47618c4213cc32f8665026a04b43b087a90f4d13d627a8a009207130c16744f592fa42ec53d42a781120a9c09a8f9710f50a9e153897309ea04d4481490985aa269c23a89089207240c7cb893692073e5c31a84f1120624ec4c790bb152124de54790bb131913d64b984f5026a22a4297893708fe270249bc9371325270641789a785aa34a24bdc4ed110925ce15384f512e625ec09a8a1910223e5c331903f142525ee15382df06320bfc0aa8d2b06f525ce27a8817054e13d416f831905fe04d407a810f1f2e34f45ce496389d619ba4a4cf89113524fe1f88cba92770c7416590bf06f124e6262909692072cb44814937839e346c54a42a79f2e0a9c27a8135110a13c47fe8820854f214449b84f5054e215c4d38844926f04d442449278636195a487c39f0a9d240e31a866b0b662a3a153c2a7026a197c38289031f2e2202481c4f11f2e25cc43f42a789ea04d415347eb867e2a9212cc2a504b11e2e3c5851a8f4b043c69c477f8a5e166a27ac4f5011204d47cb887b10421dfc68d44f5825a04d427a876181761e9227ac4f3026a1d843d384f48f9f3b3422981a48ec3164c27687608f53168c02c805d01523fe416882228f4f04b43ce47a586aa142c0d247a18896142a3cfc4c51d811e7622a906a8ecf017c3b34799804e123a3c9c1cf05d91e3e09a88088f1713ac66681a48f13131424d44f58f1213d427980891f96134409a89ff12f62e4c85d8a788f1313d427980891f96130c09a887f0eb31d6442d887b206a1dfe0e787ee8eb3284484b89ee8bd3073c81a44f589e6022427a8fcb09a221c47ba88588b830b5423f8d2889eb3f2c26184f50b8240841d088948b8313d423c8be689eb217c40287eb21762072279c31b1f0513861d08fbe8983130c24e41cd808604620c3c3e11b69046e32f8902811304d4270865f16de046c0c38089039a27042608a1f141e27c45008a2108f22ff449c89df054a13ca260cbfd098224fc51c89e5125a16bc7e585f509863222260c63f098224dc50a89dd125a16bc2d88a1309bf14d43ac44c19eea20120e6c4c1039a046c26f8ba319a618c454d44df89820b7c0e2811b030e13d43c98b9116aa2e9469d83f103d63ecc1818ba1020a15643218fad075e137a27ac74d0399130616f8ee3039a0b7c0e2811b030e188c32f85c10efe13d44c18799162634ec49685e90b5e190c2be857b0c3e0814260477f82362ef426590708b83073408d85c109ea21a22e0c11b0b82216416f81c507e207ac08d8415073e15643998d3a8b83073427ac2df03d63d9418144f389ea3a4a0e6c1cd09e6220a260c3950c09120e0778128839b073427988a68847190c33c440d817211ca0e6c1cd023613cc43a41cd89e63f5c432418789c2061c2e08647039a046c20684c10f261dfc3d08fd70f5510360c385c10c8e073416f8423179a2f4c5e7840d1dc62c6a206c5b30819108e08d81870846))) (q (q (ReplayFast.packedGroup 6 0x3512843c027003e0064765411f823e0282842c6250ec541f62fa8c471d99040e2778e0a81c7038c0b08102819b00fc066507b808a347a83bc04b095541c62d9859a89cf197c2734d398b5234e2837c5a70ab941ae14c8ccca0bf31cc457505d88060e723bcc43d0ef10e96019838708260e9482dc0c104c9415e2e985d708a619ea737c299049539ae622867a9cd303742944e0f899e0b3a706c58d1f7d38267048e0d1cd215ac7374e099cd638242b08e0e9cd7159c2b18e6aa0ab0a7c2ec407d805a01f25d8c41d17610aae26b8140823f047c15550538ace1a321e6c389086a0f32825c07b0ff5411e0bc813ea08b05f47a7433b835e093c19d46539ad2358c3298d669c5b37ec1868e2ca083202c2788816a077010408c4bab97e62eac2658c129fcb11241c98246996b158c7f286db0dca163a006ccb5079a003400887168db3215c44881850fc1170e36c85c2a0371684688405580a6015418a4ff98b4a09ba27dc4fb088213a27fbca230f6a3cf41bc4ff5853a17527f7c5c50af5013602681f69f7315fc1ee82269f6b19745a74f9f8fe2132c3f64f7f941e1fea7b9c0d503413d9674084aa987708ac61d4f5d8596136c2f8855d088e177414e83e304453d36162837c8f173f2c261878a9e9315ac2b18e369e7f09ec81d4f1782da03747a04f0d82da04fa76bc2950179389e28b81651e2d03b60768cc6880f034c22084210122006c20345479c4e151c7e587351d8f3b5c7634ef39bfe0c347174ed789921d0a2a3c72b1daa130c31e872705aa1344399847705da126c2ff839f039214ac2a385590e6d3b562618ec79ed21d0a746c5a51d65389e7468ec68b27389c2c94ec78e921cd4278901a9d1b275439a4e67816a02cc2d285d69c572ecc0444cc38e6a330c7154e6585ae0c92715c7430e6a164c31f8e2789e21d2270cc3bb1b6938562618f689bcf0b5c2ff4de5845609ba6efc5a5058a17c26e6c09104e9363e312861f094e0c0a6c4c05f00ba15fa6c1c5a107763ee26aec08d1919340e2d08f7896df196c5b749eb8b5227aa653c5a71a052dce0618ca6926716a449942338cbe2dca062c2330189137e32084de800b1b5c34b8265000a2922161c46508110ace16182b3017934ee31f8677053e069269cc1e70da534ae26685289a53190c2e886789a0b323c33e4cfd8b4233be3d486b899b315544a28fac999b03747ad4cb9833a311264ac5cb19b131261498f06988b0d4c1a880bc980313bc7684bfd816e02e42ec4beb981213b45f540cd819a024a5f6c537076a15525f3c3c71ef115d62ba861e97bf066c0ae4bd38672206238dc3c70e352f362e4824a978705b40a34ba780960462597cb2f16a12e9611882568d3f3cfc34f4ba3849e0da25cec5a10aad2e6670c8e2704a2363a5cbcb971c2a362c1298de6972f2e5c12782551b112e5e6c182511bc919a673286691ccd2e4e6c682551bd12e460db8248971b0b7c17f4b8b82ee051a5bec23119952de6350815d16e6039c7a6804b01062dde1c6802896eb0a5c12542378b2e08da5b9c027004619740a38f0d01722dae78a808296cf0e642034b6585da3cd416a8a5296c713dc2788bd096ab0a7c2ee409f9bbe35747158dd3013e384a58fcb1f13752d4e31b8d04965f2c0419b8abe837713a4204813303752b0623f8477173528f651e8ac096470e2c56a4b1f986608c45804b1b8aae186c29b853906062c4e082802895ab0b8417180288e370ed456a4047808e1c6a585c0ad015e1772581c12f0ae52b560878a9a95832b2c1a08a6495373edc18182e100512a5657d85bb15ed2a3e0878304943f287c42a46718ce23b945f184ef18012a2656d8f3514192a062658a4694ef0cdc4214a6b89e213dc43c4a5b95820d0452c4a3d867e0ce452940e981d203ac30f4a3b85ae0b545254a39867231ca511c34b1891287e263884694330054010805900be0f241f44a0f898e1fb24ffc41f0cc927f630e84aa93df16242c68a3293cb183c25549df81ea0bca4eec0ad01560d824bec7af12f927061db84b2934305740228d1f02b925f64be80890c4a197c4ccc66508be16b24cbc31719c9264e7e386b906aa32f24becf6912f9262e49b82fc92fb17f44be898b131b425c432498b8bfa21d44bec0890cbe2d3c4b9c46b0b59254618c837a92431904866490f867e3bda484c3550b9a19e23d7c46b01111eae29790228bfb117c04445e58b0e16c42f243c586aa2f7c199425988ce115c05e408984b202241e245c19d062a5a27acceb145d074616a85fd1d0502264ea825903a202243d742a79d460da212cc4f504b20b7c1538a1f1b9a265a153c4f504b218742e082a7098612ac1cf89090f561fc23d2c58d15390a9e15385c10a5e13d412c82d30c3a2ddc3f842a784b20b7c27a87a5054d242612c82df101613d60e884f512121324453490984b213d4487892105a60bb40e789089243243c27a81d11366170412c861d0f4d243e27a825905be07444908a3a8f57073c77e45fd89863ed425644f593aa0a9e0e882a70a5e13d44aa863d026a42244c844f5854e1704297825905a618745bb42a784b20b7c4b942598f5617f412c80891da909662fe87f1121e1eac12c85c112a233aa12cc5fd0fe2243c09a85fd09ea0a9c12c862f1efe118460642a78f56243c2e082eb0bfa1894317864d2176) (ReplayFast.packedGroup 6 0x35e228800d0526035a11bc2931eb506de063826482f70a1411b415f836e097c122400d801a35a40bd91251a7d00366bc817b1a7e1dec6b08c411aca057c13d80cb07ce0f746ba8d710ace003421d8d7702fa12ec6af417b9af205ec0638fea82f744b46208d6502be05ec6b88567001a0a1c88a8d6c82f70a046b98075227235dc896817b1aea0ea434186da875301d46208d6513523c6c0bb8d6c82f731046b291391aee01ac4d48f1b1ada05ec25c8d5e850331046b2912d02be0f5c6b7806b00661a4c34c86cb0daa16446bd8ebd050209ec6b38d690752323a75ecc411aca057c0ba8177226d164614491048753157c1eb8d6f07b635d48488ebd082244fc0db90e70b22131c1d4513f816e04ec125513d8386092a896c09d227235dc21d8d71225a44ee348806aa27331046b2815f02fa05fc6af86ff1ad944de7748d6ca25b3ca40528c411aca44b42af81ff02ea357c1868d6d02fe35dc25c83db1ae944b604e8c411aca057c89b8d6d225a35dc0be86ff1abd44de0bf8d77225b10dc7f28d72a233032c0648d610ef634fa88ac17b02fe22ec6af42af84fe0aba620c177042a31047f5c16d1ac13f6e3798d6898831bcc05b8d69023f34fc6b6836704fa031c8888d63023e09341278fdb1acd1bce1088d6a855f178415746db87b235ba347c05f017a3bc413b829b0522359c6b28d6903661a3c52480c90db61bcc6208597223235ca7a5c17f225932d62288246995b09dc02e8cad0abe1aa41048d67004609e46b48f4b1abe12fc06f8c3f1aed32b604d8cad006244ca62ac29d08a2175a45acd6f070a22d23bdc77b042b08546b5477b8ef60f9c6ba477b87ba35c43bd80d500b2315405b84bb222931562238ca918aa357c25c8d768ef70f8c6bc8d651af632d488b877a996b35e42f091268ef7358c8738cb48d1f159c2b18d710ef635ea20ec07303663faa0eac1d501b234fa0eac1af039215dc6b88d790abe02fc057803104ca32b43498d7301be1a3c6b4824f03aa439c1c6841d08111c7628a818e86e30dc438f423584f2093c08f871d046944d60358d3ea26735ac1068d62a263445c6b140d780b2035c05e512f82c609f437c4f4584f60a046b48f451acd44b622386750a4214423afc75f00d53bae38c8eeaa257057c0b09114a253159c6bc416982d23ad46af437786ee35aa893cd69224b08746b551238532113464b8409004e092c5d98244a243093c15648b58ac2439c75c88b50b1d40160399004a23f3ab46b3511d976235ba88dc4e51d7944162b18c6f22094466224805f0ac63bc46b381b313562bcc794824f0d22358c848841d1ade328c69f9117843635aa88acf4f1abd31be000800b18dd3ba67748d5ea227049c6af5111841a35aa887c15f1e9d43fe05e8671888a31aa315c66d0c5619c286fc2db1e612f4e2d282c121bd2bc65558b3d066e2bc2563cbd314be0d045634bd3867e0ce45264a77958a29dc42b4b2f8baa08a2562cbd3105d28f651e8b2e95032b1419c90ff067e2a02562ca5b099629741a08ac496672c6459984cb16a126764dd899d099626224f4c0c7031123c658b88f101fa27a27cfcf9f0ff544367e6882c990b321443b510b8fda1f1c07e87e2a2130e1475c5107a05e304a882c2891e5d440e0bb833297a72f4c40d4c85990a205a880c47909b143fe19c833f149543f6078813ea1f72a1c56d8337163143e62a285fe9fdf18643078feea1ef07ac26d50f58776349c7b14d0b899a342a471c5a911c543ce323831ea1e3133425650ef85b617fa6d0c25304a23682876c5a5058217c21b6c18506d91b9618d8f808b2b00b42ca905b0dca1a6a875c5a10be11fde29a86410b021fdc36950e9842a160281ec6112079439e6b185491add40561a0866e99e3169c6784ca78782405465350e5804a122c823d04709d1438e871823f1d95438e09e8028a1c309cc068809083bf14e40ef8ca6a1bf078c13742d985b203dc17750dd8ffe207c07e87caa1b727bc513858b1455435e27281a8a1a7066c2944caf81a610ac65750d18b16225a865c815039e2262864c4cb111143162c4889e8f9f0b5431b833f1a3607243e750c38b9a17c2860c58b0b1a2eaa85ac5c90be125ee535897b112142be31b83410cd9429e2d0907d0be138c67018dc1061a38c2198c317218d046e198878d023542362d885e299a70cdc73e83690456423226fc4df110e334c44690af214e223a857d0af09be221c18d882310161aec31e886b08ee1eac44550afa15e42d285fc0e9005142e681484e8a16b3e0c4474f8f8b5e3e3a857c4df110e334c44690a78b1a42ba827c4eb0d793b162618e8299df073c79a4cd38e6a33bc44786b91f8e05fc2e288230c6211bc669886b0d2a05fc05d829b0a1615fc61c83d71a4533be39a8cef0b4621747e584c309be221c3218ed9212e21aa26fc2f10a6a1cd426f888f10463b147b3886a9d8b0eec2ac81db03da3a0c74084c31d89137e827873519fa223447c84dea09f217439a8cfd111a14d4853884b0c861954447904f10f2208c318864f0986131c43583bb090a3b12827c535214a1fc485a888b082e094482750b587e2222a857d0651045429e15287f1214b079c2d48556a1130f042554c4988a631226a2c31f044128c60288d4493a724f44e98231146137d6142828104f237d26a2c05300ae)) (q (ReplayFast.packedGroup 6 0xddc6b040039a7e15bc6af91191ad20a3c6b282911ada0c341498d7b0ac60a346b389ab1e521a4436b8eaf0132048c0018068814f0f5c6b78d3f00a2017c032800d1aca097c0538d73035635ec04e8d6919461a4479481ff1ada08046b0906b1ace1b4418681251abd080688c8065001a058c0938ee883ff003402f809d1ad24464221829f199a02f43ce8e891ac211bc0ea8d770cea3c2a0eac1651e4106ae0538d7300be359469f83d71ade110c0068439035602f405f80dd0b2244ac6b041ab9af235942b184391a7e00cc00680ad0d1e35b40ea8d67051a35a488c8591023f059c8878d5e814f017c6b2825f1a7e0f5c6b780331af2029c6bd8563023e06ac6b4828d1ace07564d58f290d2201a20d5cd791aca158c69f82a32232328c2f082230d221a640e48f290dd626ac12d82ac823f017c006811e814f0e4c02f800d014e047e3ce9090814f34fc1eb8d6f001a017c04e8d6919461a4479482991ace26ac2af8cb4813b037c11b40059ac234fc00280a71ad235ac140809d0146017406bc6ff1ac90016006800505261a8a053c09d0146003402e8d65201e35b4035871f0d2e0d94363818f0a2a035a002cd611a7e35a40028d65035634fc053811e8357358469f80051aca10cc00680a70cea14440068521197a35d452b8577097635c2002c0a7013a028c052800d201e35b438f836501ae145465e818f14ae1b1c2af800481af19d42198510814f0a7414f8d65201e35b2032c02501ae35c40328433087610d42248d7680cb029c6b282391aee035c6b8856f1abe003425d8d7500ca44641a48d69017614840d58293051a142c6bd8d670ad608042c1857480cb035c6b8856f1abe12ec6ba82391aee00740ea816102ce35846b68ca90a4602b405d822f03520d44099806483ab0b340538d6503fe35b406b8d712252029c6b2856f1abe014c0ea8023200a1c5c6b381ad065e3afc7568d63048609341b28eed1ad107fe06b8d710ade357c0538d65061a07fc2df8d7b068a44a40ea80a70e2a35922dfc0a71aca035c6b881d50ad61c54166c2391aee009403a8d7308960b320ffc2391aee009405d81ff00ea11266b982cd89ca103a0ffc0a71aca15bc6af805303aa3d8469881ff1af60a643688d6683ff035c6b881d50ad607fa053c2391aee0b3414a8d67053a35ec03981d5051e35a488c856f1abe014c14d8d6d02ce1ac405385750df21b0405d800d089235841b381670e3a142a2bac0d71ae2135c272870f1ae5112616682951ace01cc0ea828f1ad244642b78d5f00a60a6c6b681670d62029c14e8d7b017608e46bb80d71ae212ec6ba8523083a06a46b984d70e1d107622590d6859b08e46bb834901ae35c42b78d5f00a6075400e800d195211146b080bd02c212ec6ba85210a1613946b980750df21a441664349803a003405f8694868b0094011807300ea359c6b9844d049604f4207428186e235b211cc0d71ae215bc25f8d5e81e30a3c10440e1888a148428540d798be317411c80d71aca03c407983a881af0a0469f82390abe03842b78d5f061a035c6b68d6b013205846b083731d5a0abe6b3875f1355035e2b78d5f01c20c346b681d50472157c06b82af001a0d143838d68868b0a0469f80d70472157c0ea911918de3cba157c291052e35a46b3911920090a06070856f1abe0abc006823901ae15bc6af877b1ac20584140855f0522081c14b8d691aca359c88c841c855f35b41868215842a359206bc0d707ba34fa06bc0d7013a01aa06bc4330ade357c11c80e1001a0f6c6ba8d79097235dc0d58d6901ae11b428585111a2e3f2c6cd84de81af1a6437586911e520274219823901c2007400680bd068a35942bb829b1dae35ec6b68d67055e0cdc06b43458472157c070856f1abe0074006830d135635b47788d66835715bc6af801d001a06aa11cc02512b106ae62380df1ada3bfc1868d6481c3110c0708eaf0d2e0f7469f81ab1ad2446403540e18ade357c012800d18be317411c8d6d01c2028c0b08d610ef603c40798d3f048e15b406e85751af503862b78d5f01c2048a11cc56f1abe03840b38122835715bc6af80e103560a4c1478291051a35ec6b28d6d1ace35e42b182011e0a1afc64341ab801a1c1a06bc1ab1ad2035c0d9c6f31ac9035e2b78d5f02ce01cc02981d5061a035c219844f08a229146bb8d7b0de2338206bc56f1abe0c340d981ab1ad2059c039805303aa00944dc86e10dde3d8411c83490b7e35ec06b876d1a7d06ae2b78d5f02ce01cc02981d5004a11246b98c411aca0c340d589b90dde3d841a28349194a10dc1b286671ac235dc3de81331d3106ae219844f08a23c9c6bb81ab1af5310607980f10046317c62e83a9188202ec10441ab83563382620cc5d18be03c407983a91881112607980f1004a317c62e84491d7a35941d482469d7b11242b78d5f02ce01cc02981d5004a0c344dc86ef1ec20d2488d84f91aed26e669889b9040107ee18681fa9883009412345918b2235e236dc00d0aeb1a3c6bc456f801a3d3a1d4c5710af2187a166c0d922690a0600e80d90edd075614081d51af609fc7ed41d5888e0a0413b801d0046003405e83a90496359c13c8d69059a075489942cd859a175a1d4c277003a0a0401280170046317c62e82e701e608242b78574850300746b2825f851235ec00684471e89) (q (ReplayFast.packedGroup 6 0x15ae1f8859886930d2433d4523869e0d245bf4449866a19fa21ed00912a9107615d837c87f70b241c043c38cea05fc14f84530a2604d41b1437782c2062a1b9c6430a02173c33b4371877241ba1a4c37b06f2312433c434780be2c8a001c43900050d1600c802302290cee14d8c4a864302b4629430f8216041449d430d8fb221bc07e880e859b190c33d42b992b619ea157c54900d2356c1d342ad95c22d5419942958b4a4212147c1f115350a3607381408503010c328427981ce05b40a040cf819e097e021809084872c8417f423996c6303a11bc027049108d60bf86b8845f337c2ac42158b4a079483442018572430a0ffccd9128a337c7d68f7883f7156430d8302836b0f0c25841b38a6a40020d6c2bf044506ae012801b0225063e02e829d216505a62208f0e82cf4324467412789e22f2a091cbcf09e22fba06bc0d7111e131443a411f82f21e8206bc4c90f59031642c885d0996219205fc5870bc5029e17181051a2502961dd84af0c3236d2050ce13061a374a04cc4ad07c212c2033c17f0a21019608888f500c501860f78111060500ae5b1866a801b0a7c784400b958a29dc19f83411061001614985ed05a1000e1c383fa800300040058d65000635b413e8fda8007002c6b286f3001635940628d3f0002029400180bf1ad209fc13c80051af6359c6b886a9195a157c6b98c9d2239002e00080030152097a002c00104f2359c13f8d7b04f61abc6b240018006037400080c51ac200146b880a72266031469f802b1ad2000c05f80ad001a028434886991e561bac0308d67206e002c6b640618d321bac0158d69000200146b88003017e1abc6bd8d790bc2018415640058ade357c00180c5087a10ec06e8d7b000a35da031c2df0605002e0d782348003002c2b78d5f018a34fc031836500021a5c03386c71ac205840a889e88003000c05f80c51a7e099404c800100c9019e1b98d6a80c7002c2b78d5f0006018c03380648133000c2b78d5f00cf05840334065800602fc0628d3f00a21be489d406380e6447a015c0df0005002e2b78d5f000602fc0628d3f1ada059c06b8fdb000602fc0628d3f0ade357c6b6816701ae15bc6af8d6d02ce031469f8051000602fc00586f90d22018c6b78099005600c46b181b5000602b405480c51a7e0194104855f00522ddc1c58d73061e35c204cc56f1abe35b40b380c51a7e014400180bf00163c42031c0c51a7e00cc04c400b9ada15bc6af80010016018c6b180990d223ca40fd91111ac9026600180bf018a099469f4063800635b4031806781ba3582031c0c51a7e01d46b980010ade357c0b38003017e0194006836700c602840a486910d2e04fc66386ed0d8e0c846bb818f09e20d1a008c5230839000e09180671ae2017c00180111aca09ec0628d3f223201440068443013202f414c8d6700e6047c7b089a919460f5c6b7411f8132019c6b8805f0886003405e829f023e35b204cc011001a000c6bd81691ada359413d80c51a7e44640328127013105a60338d710886048c06286db1a7d048e0338d7100be000c0088d6504f6031469f9119001a10cc2b780991ada3bc46b381231af60f5c6b7803304ca1a446bc8f290ac626aa091c1231aee000c0088d6504f644640628d3f0ade02646b680671ae2017c61f4123800600446b2827b2232031469f856f013235b40338d7100be003421f84371af635cc14f8f4080cf019400681230146049c0334123818a34fc00191190022359413d91290d19019e00180111aca09ec0628d3f2232357c033855f024635ec346830f087635cc6bb8005024b149420e4123818a34fc00180111aca09ec88c877880cf000c0088d6504f6031469f911900a2048c6bd856b087a1cf403341239abe000c0088d6504f6031469f9119001a35e42b3873d1e7e0c3c3898d731aee0014157906b192e008423087908023048c14a8d67053a35ec0019119018a34fc6bc85e12222358c39080110b2e1b9c6b989a91762328c6b7412380ba00347a08d73024a048c6b8412580ba00343b7412380ba003409186951aed048e02e8d790006031469f800d017a111c6bd856104fe05a41874061849a06f2008c2792241000e6b48d790366000c00685630ace35ec6b882930ecd000e0628d3f0006016c02e805f1abe01846b28d7102461dac1868d6d1ad6085c6b1803104ca1a4400881251af5048e6b580030246017c02e857f1ae2016c6af812586e222ea091c0c51a7e01746b2805b00c235b41438098800706cc0918d7b018a00340928f3d017a359c00189ab1e521a440629134824b0a240628d3f001a02ec21981250d1a1c1c6b84125818a34fc2b780608247003404e40c5a24e445c0628d7b00b203640068123088602f46b182151af2178413b91190ef635842b181ad14922bcc698824f0dce359c38882971ad9031602c80d9001a048c22180bd22320a8c3bd8d6100ca0a7414c829f1aca359c6b68367222e358c329833b018a0c34889412381b21dec6b08059001a35c409181251af6111c05e829d05320a7c6b28d671ada26ac69886e7206e44c2092cd711af2178488b83e31169048e06c8d7900b200342b385611aca35ec14e8f5a80233ca478f8fe300223ae204ccd5f02ce3ba2030cd5f223235a4006806100061c1c6b880c71ac202fc04c8c5b1175026688c8d69018e) (ReplayFast.packedGroup 6 0x7c15e80a9002a016c3c1805b016a02c413586a102ba10bc332405b816a017c059826b0336151c3dc84d500b5151e059826b0336151a05ac01f01660af405886230c4e0e7c16587430e821c9439b902d0e4d02c676a87c080bf02cc13580b50162154402f8cbd199a151c2558d230336434c2898cfb09c5017e2a880b300be016418b8ccd07d1154631280b3003e0af416586a107760edc2db426b8e86005400e826b0226007c05982bd00be016439287230e563a0c261873307d227041cf8ea90e6109ae059831704d60c1402e805f05fe40f40e487b9003e02cc16587410e6e313439d426b84d61d0a1e1c385074509ae00e8015022a02cc00f82cb1ed2130c3a087bb0e6e1634590405b8d42017c02c83e918e2286200fc743194638542a3805f00b20fa402e82230042005422f801f0792188c2a98fbc803f11ac02f805907d20e7c02e822303921a8400e8015003e18941dd804d1f7a09ac607805b0226345c2568ccf0aa2399c7928e090f021e8c1f887b280b702cc058805f00ba066c8698f91078615fc02d84fd1fe63f5202dc5511e4a016c3db4cc388fe3e12651c0b300ba016418b8226992f168c63c4c8b8b260c0a2edc10f0bb5303e05a80210b561022590c74320ca1caa3ddc05f00b23e62399c4c70e651d2616f8b208e6b043c258472d9c1e133c80b464d8bae19da2edccd70b27187425840b38b2602cc2a3831b0bb61d0a059c5db0166134c3a1462d83c6335a2edc0b309863a0c39540b3816618bc316864e816702cc2ed8c971f961d0a316c05f00b2131c26487330e6a33841f440b381661cea2edc0b30bb6374439d45db8b26176c3a4846b0e6a02cc02f805d0e7615fc2d788f70e85176e235831b0a8d02ce31680b308d61932059c7bb0e6e18b47e580b301620d842af80b50bb61cb43a087490e56161c2dc833f1cc518b631687428f7718b43a187bb00b2017c1f483b9015202d423990cd0c1a164c059805d06364294168822303921cac68d87268f7718b423587430c9b330c167405b8abe02d405987bb0bb616e402d462d8c5a303c3a0858b0c99303e792862d00be016432783e919461cdc1dd873297470cdc5d18e7c8f83017c02c83e880b7017c02d8e0b191612dc25c8dce8f63303c6e445518f8215443d847b79e4a1eda667c6190c1e017c02e8580995b02342d582748e7f07ac112459380be0164667873319b213341f485930e86333c399839f07761cdc792873b195a374439f4cad999e1ccc66c84cd0e9232b43954ce1873e0eec39b846b0e7f1d04706873e99b31cd42c98ec6999f164c3a18f670e5533362668546995b1cb405980b1067e0d846564cc79de636f265ec10f096232d630e82fe995b016c6568dbb097638ba656c05f00ba016c65645939f0619642c98734995b38b46e24ca58b4a3d4a651c4cb08d61cd2645c05f00b6322a64bc0b5016617646c44c8b9cda12fc6ea4c87981e371a512c4cb144931be62283488f430a5c3d04c6b87d60e7262fc1c906e1317630784d1199d316e7208e37097e370262acf1d04dd314e03d8000989319dc1b14c41899a12ca61bce810961106e1d0841a981f303c25f84b91c9d303e72884bb1cb12fc61e8822c97df126401e83a696f3197430f8b77891a122c014468f8cf61a3c2944b2f898e21ca196c177065a43f2591c4f717f52c861a7833295e7016402090be95e339147a48e0295a71f7407e8812958f207c263882c958b36840004a77985a30d42c38c2094af12ec6fd4653805e06da328c6530ca1256e2d4895b12663eb2524c61d090e122449b8cd6948b12dc25c8dc4889705e42258ee1004a3c523c2ccdd081206ac3c24a3b815e02e40cf49e9899a3d8c259848902251bf631986fc8f2b079c1608795195e09d24dccc9304d9256e4ad8554935703d4359497d8c5e19324adccdf03e615724acc1d703ca00a2404c86901fa202247ace69033e14a2467c3351cc922ee43a87df01fa205245acad70b162b4a42cc337186d20c650d88cb030a2782045c08b02250a1e0bb82b885070a1c1418df08de71bcc44547db94760bba3decfd309d11eb65638af08f530ce473247a18c22182430b861d22791e4631a863d157d1dee5b18bf08d1f03743474779880643923b7c16113d11db62d08f5c8ed7197c5bc47678a8225f238ec71d0d710fe621a83f88ebf16ac6f046a78aee3152002c0df00091a1e1628ff8805b00b482d40cf82b6033a13cc15504f1001e309860b0af60f742be865b0cbe3e4c32e84610816020c645846b0a12001c1ed86a709721a1a390c2e51c691c766e887a88e2f2cbc113411f89ca047a38ac113022e012c691407d84a201f2389c1771de10436086810712751c3e2638ec08dff3f1c19d86b88de71f6c42846f18b4a31e2377c69901111bb67e0860f1db1178e7ac85e28dcf0b240cb83808dc313c480a46db8a0a31aa36bc6410da608347f646d1888a02ac28846bf837e088a077c0e501de12b21fbcfd907ee12b2358c4530bb11abe2dc85e28d47348c5d88cdc8d3316ac7e446958c46351a347c44700191a3614e82268cff16a415e908a8ceb160c35483328ca7194c61485bb185d194e2d985b9184919466168c350b6230ca218c5a708060ecc21845bf80f609722c8c46b09a902fe2dc80be8b070a6c104457582ee0d822b7c40319b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c2f48a71145208ac79a82ed149e0b4c1a583328bd3073c1798e7f01ea130c68b881d00f628a42f48f0307e220822f4c597082d13d623084f50bd2232445c86b91f8e0cd40bf8f3f08d642a44ed48b9926a20444f689bf141a3e344e688b919d611ac79e48b980f60b2c1a58cd506f90d2e1a6834b163922ce52c8ecf14f517a627a88b909ea17a4418cd1b103d17a60e78e13128d13d62f487c90bd2118427a86b91f8e0cd40bf8f3f08d61c3c41883a113b23b3c4f8483190620dac4f044f58bd2203427a84610bd2204481a880489eb17a426384f50a923b022f4c7bf08c217a468d84610f7e384c2f4c8d311ae236c2f488b29e7f0d4458e48c381fa230c2c24f3d941a276c28b8a009c270b5470982ee9e5f0b547ca8f2988ea07423cac5a50f293c9e693826e9e4303f42514bff9d062aba3dec60d0f792ede7418aa292472edc4918bfe9e37078439f4f179c6a345a28bcffd067e145c1b54f1589fa0cb433d405d846213ac02e4bdd89da2f724b1c33f12c53c4652f88d71d9e2a5a787c94d11ae3aa45364f098c46169c7594f0799fa04bc27e82b89e0b2ff41b1416b9cfe07240b54eff873e23ba779c11700013bc60238bde82d705ac4774eed87ae15fa775ca0d215e27321fdc34918de2c6c1fd4ee983223d32773cf8d15d93b5e7418aa69dab066c0444ecb927615f25c3c0b7170d1ef630c84fd0f7a02ca486c90d04453b1e14982269d7f0ecc8154a1381d204524fac811142a162c4fa83f114253af61dd84cd1d013a560f58e6c9d033a0474a84aa9d5f07247404e998b4e25c447f4e95890e122474849d78c3614ac2cd823111e6275a50ac9f910220fc450a49238f2e248a748c1ed03b600a2744c37b0f0214a2740c5590c3212aa736c55903f614dc29c8dba960b02b405d8472851f36ec147496592ca01ec5824e3b92f638ea586c4c9098e2c32735c7d9030a2222693d0ad04e123fe1e08d27211111a62768c0288b311a422c80bc8e77197c39d48cb91fe232a734c4c710dd2f565ea8c109ccf221c265886c9cb3005c0494e418cde3e1c71bcb231791001e312819106fa17b400385ee9c6b121485c4e2d8e7e187a709cfd1039e442a707c2bb216a02f2706c6250cba121430f4e0b8afa15fc30c853d0a7636ec705410d8c32043404c4e0b98720f5c2574e09818e327258ec45d08de02f2081cb2902062c726f0c48d1e1936ee0888dba9bab05e42884dd388e202f26e8d0770959373e26388069b93131c43b4dc7899222426e2c3eb19b93706264888c9b7b27545104dbb821200a26d0c4c710d9366e29485030e8136260e48e7e835b01bc0d64d7b92762de26bcc4770b0935de48d8baf0f2e28aa0cec19d07f535d60f48b8d1ae7039c08a4d7194462f0a6b7c2df062e34d26b6c6370dc135ae19889971ad305c477381a092c70dac0c089629acb043c6b2496392c614a26b3c2310efd359652484ac9ac7070c1244d618c4a2eca6afc6f10111356e32d86f09a8f415c33c4c8b827613f447a468f8e7e12b20f7c68f0ced07762588c8b0912121c0f781dd00510afe15882bf017934fe11d826c98c7318c33e4d319476175a134c26902ae3fca696cd17095a122402d4d138a06175c33e4cfd9716051c281867a99f716b475948b79a363d7c0e480f5116d33c61188d0e99c318fc34785f4916f39ec45b8cac99bf08147f44cdb833234b405e4cd9868a0c0a61bc4450cf902a627e80a893273f1c281899281a3034404a4015802a30da3b9c0150ee5274600a89d098df00546374b79802a2de25bbc01516ed148e00a85228d1f00543474a49802a29224acc01512b1256e00a895a821b00540864713802a1c4a1a4c015069116d600a85b4851f0054147422f802a08ba49dc01512750c3e00a830e883b005420e4ccf802a3d02666c0151dd5027600a809c801b00540064cb9802a43fa654c01521c5328e00a8cde992b00547354c71802a33f2623c01520f9311600a90a6987f00547b24c0f802a41aa5e1c0151d950ace00a82b2964300546224b1b802a32e2589c0151e2d2b5600a8ff69537005464a41ff802a07fa52ac0151635181600a8604944700545114993802a264a50cc01515a91c6e00a871a84b3005412c498b802a2a6a3cec0150f3924de00a893685cf005417348b1802a33c23e0c0151f591eee00a8f068f6f005477847b3802a3a4215ac0150569066600a81988f4700546544799802a29523c1c015187d1e0600a8c468577005415d4743802a3a5205ec01501791d0600a8e8880530054014473f802a3a0239dcfff0ecd1cde34c85fc8bd717ac332473399b602ca398c2310b3511262d784488e57005432183731cd51c9e2618ec0852f092c73782970cf11c9632d8ca48e4708ac66546a18b463d4a2a9c3371ded154615e8cac8a8f16ac759442f8c4e3a3a139c5ab011a09ca191c0230f3109ae1d08ca0816b005427e868f016713f433b40b1802a262a054cb7f0c02183c1a782cd0cfa1d6c2748eb31162168c891405f89fa14a202ec643059a19dc19a85af064617ec2cd405b9786057202cc16d02aa067a010c3b10955007e00a810b1625007606f8efe802b02cc00a831d19b200542698ea1002b02c400a805f004200741e4801f1ff61a84638401d8166005402f801d003e046418b805d00b21cfa00fc0b304d6) (ReplayFast.packedGroup 6 0x15fc61c857d07ae2792003c461000d09c60898029075a0052003c0a50eaa169423789150eda09c46ef855f0d0e05dc0034687858216943438739179909c60528647122a0b043aa85a504e2021c3ed862f03ae1cfc04c810712b20eb44b88c3e84e32454052846f0eaa191c49881e5215a075c39f846f058216941388f271e3a15fc61c83d7095524c616085a50fb524560528d610ea924362788e368edb169416081e317a61db478e83dd0afe34347a948e182062c8477448d39166162450d84cb140508566a286a904dd021e04382148feb05b47a647a7858216943d38bd28fd7324c11147db98aa35123d3c6a903c624323b6cc55044509c616085a504ea09c40eb8bcc8e7300640eb8dcc8d0f1694693868686970d5c09bc025002e2f0c11e813701790ad626390fa8207169415a8a9b0be103161a58dde814b1d54081846b018a16841dd81ff08de11741008e97017a04dc31789d512e2029407a864f0fb62f5a062c0c50dd3275444385891111198e18f87168c570a6c6a242518a0e33720c1c0c51ed236842c48e6882cf2b4453e8bad12fe402c587410388d6040c331862b02ce188c2d08fc90c5e191c230846f03fe005c04982510c9e2674374873903921db41ad831f1666060c5c983688c57168470c83bb17ce18646978ca282cf11ac33181030b42059c3f581c504a307ac52a416788c2198c31181030b423f24062862f0c8e33ac7cf816708de07fc4a2801702660924049862b06b60c7c540866d1b1a385c2b1825104a637dc712820b1bd118ae80d876d0b5e072432387a70c56208c68d8341139d049e27b81268fd7186c17082e30f8236d2331c46b0206198c06280891ed2130c2308fcd08de1fac08788d28fd71fac49889148fd716243fa90bb101d1bfe18b87568cc70314331846b018a1fac675468fa1222ec41f4410388d6040a331c8a30b12226a081c62f0206371c32741038d1e33ac26181030a2f0eec740434b8bba2d5405b834a820733ac062868f0dfe3f3447085890a2e3b7c33185bb07d613ac8338cdd02052386427833f1cd60daa37fc0c519d63f3437f868f11c21624498c80d1e5e2252470cfcd11c224562648bf291c31bfc4a5880e8fd7059c2c48e668a2f145c3f58b36917307ac07380629167435450247e79532132c53f45179e222fd428b8b368f4f132c7b846ff932e0c5c19881711ee61756165841d8452089c2ea829b06f10d2e0d0841c821b0cb40bb811d05fd0316062875506961ebc45c85c50c861bfc086857c869711ac06287551ed2130c6b287551ed203146c1834b1b8e0224261864917ae1e9c3598f3501ea345c25684751bce15143d68e408f4f20e445990bb0fcd0d2e3aa8f690986118406280890696371c46980f517ae1acc3d348d389663ce469647a797ae360c41c87a708ea22cc68d854518c922ce2648a4a8f4f07443d387e48eaf043c65e82ff0dab0ef41d68a188217042c0f481d90da90d762bf909106b91d56235868e8e732a2468d8a248dd32a842658a8682170bf4182810b14311b5600f8a1905fd1a3e32380d71ed1157e70785c71a210dbe16590c7070205c41b185c9040e3ee21aec4e90c1e0d721a5c0ad015602bc0cb8363083903161a590f70696157c062836f1f8e1ae40bf864312122c721b7c46b0b8a3f1c27586430c8e1bfc70580d70a32137a062c46b018a0dbc4ea891486df0dbc32380c519d6130c06b86d50f950dbe2af87cd018b11ac32380c506de130c06b8dc708c21b544118cc10b1f3f3c40e436f99d6404444840c58abe031440d86310c9e130c58684610696157c1b780f500c607640f4868e86df05444ea8964818b157c2c780c506de3a0c26186d50db2002c1b546d59ffa13ac3518a6a86df163c2af800b1d9e208a062c58f0abe1b54741836f018a060c767874d1751060e19b90fb09962b9a062c6310bbe3ff419f85170cda3e9421f827f0196060c23080c50eae1d5437440c58c8e0314435903320fd0dbe474836906de0cdc0c28ae68dab3da436a874d11651b5654090fb09962a822c7c55f0daa206c318800b0c9e163c76884c309d61a8c4bd46d58daa18c4586864e8dab299c52e908314b1163e5668a6712d6437c5a545758aea0b7c3558cc90665157e1a58997066205c4235846f034113d605b8245069912061708cd8869b0d343da434b86960bc4806839f090213d42af846b0c6240341cf8c711b06193c3878f3c8abf0d2c240900d075e0efc22e84db08de406c2e48cc91ae2360c63882f1201a0e7c27a901b0b5e1c3c77544f5937a2314754893089030d2c26d81c918e2360c2408d1b11aa41b447044818696136c0e4900d073e0bc46c18d1b039230f44a38ea914d10d2e1a584810c62193c2358bd6890311ac4ea89c286970d2c23589d50fa90d2e27a834b090211ac46981d089df13245fa448189ea11ac1a582d50c6211842af85df1296163c32786d505de130c07a80f701f601541768d17113612040e587f28903217c44a88870e7221ec277868b09023a4a4a5c2d50c620bb42a288db9e5217fa469c6b91f8e05fc7f784850ed30f4c285434b869611843b48a6d129a297c03d814f030a11ac54b47698ed22754235894a8ed313d40e78e7f05e60bb426180f50bf61da42a748b98d720d4c79f434b89ea11ac230834b0bd3275454b434b8fca)) (q (ReplayFast.packedGroup 6 0x235230ac6150f7e2a1a30ac647158e33aa0f2c00703ba079427fc74d1411079674181e50943131c48241e58e9621ca0eec9c915061efc46e41d183ba16340eb81d108be079439c82999d06130c38a41e595562a5c27f8aa483a3075c04581dd0b1a074440889c513e628bc4658b2d082e13ac1f881e5142107460eb8299099a0774045858d0942074424288f689433c3c5558aa5073e16cc691907315150a660eb81dd0b1a001c78581e505323a0c2648bf517f62f245918b2c85332aac54b8a6d154a128454541dd85320774003845f076e18bc3ad8615148228843cb8cf48c2b185416a8d1b11d643e23adca9d157a22d467a46158eda3b5a14cc1dd000e18bc0458299128220444fc8a2b11a22904754807b0a92105c5148a150b2e341c0f24299800e022c0ee862f05323a0c7af8d1b098603d468b8615073e1524620876c8c2b185485d89b112ea22f44c7461596f61d6c48d429992a62a9c46e8a73156a2af40e7807b1452105c2cb83f10cd62a4427581e483bb001c045810308be0772081c103053225044fc8a2b0c2a282214cc2d51a360a640e78549117e428c4c24103954e254c08188dd206629ca3adcea913451c564b789c08c2b40cc46842959a0a0df2045c29511ae022a09bca23026d0a665d78c6912350a5630a845b011611b40eb87151642238414a82bd06fa065429287410cf619f414e82990c1e088c3ad81c90f5a162c2c68ae91e6a289a3d6d0f101ea001c3d689ef14551c5630a81d7099a117c38a88e30b1a23de44a885f113640c443d48e383ae18bc003882b11b7236c40947159a2e039c38a48db85aa229444b852f11b5238622d846d16421cac2818d290e811856045861511af27ac65788e291a73da40038dc0916b132454e434f960a0d3c5bf87a3088a3c8c1be47f5800e021a3aac58d0dd11d4e222844718911ba674186e88e73204450d8a2f09ff16cc47b408b81161d4c27f84d90e1f16a487a44d98f9e1d5422f80070c8e2e0414a870f073e13642c5858d17aa105226cc0070c5e133426c85890e7227ba3e7c4cd0c8607bc28187410ba234a414d855f0afe18641eb8f628e73308c5f08739155d13665bd8a2b182e2a9c5ec847f07e213640e884eb0c1e07ba3aac45f09fa079227fc4ff0ebe1d4c27f87550b1a170426189c101ea13244b08a1a8b8327542e04755800e1d5227fc75309fe1d4c3e7858d0696130c2648a1b152e2db45fa82d505de03d468b8f5517911f3e00387530eab1d5432487858eda1e143cbc4c914411e1626184c9153a30147af87ab01ea11fc68b8bce8edb13245fb4755800e193c3188a63153a404446e47538ea6117c3af8007010e08523a9c08b000e191c0eb8d3913d642940f38caf0c1a1d4c1588c8f0eaa1d046a3817f0ced1d56647860d000e3c8c2228676820f001c083473988fe1eaa374ca9714fa27143cb88d68d1f28842658a08842b08541a5c58d0c9e18c454b8a5f2022235a10ac0070c9e18c408189c9153a1e5c46e41dd800e021c7b4408b83ba085422f834b076e022c70a81c1090e3f0a315c5b31829022e1f3808a86971d7c3178647000e193c46990c11246162439c4215842a0d2c27fc3bb13d50d2e0ee82150dd2133414a868f0e1e0e7c1de83ad09fe001c3238b810696105227fc4cd0c8e121466e8d1709fe039c85c874112b232a4158862a8e1f13347e184871ec50d2e003834b13ea2f542c68b4118561f3c557434b8b12162c1a58a2a842b077432381d703ce27ac1cf8caf042a1d4c15180070e1e1d523a9c26d0d523512387c70f116a43ec19c8a5a842b1d4c22d846d03ae27ac0ee89330f8216a40f38647026e085419a82a30eab001c1b487550b161d3458a4755968a41b4588475383ae27ac0ee8bb10b52079c49986230c8e001c7858b050412351479180b91f92320239ccd7717ed077669c873903b9022e1db85ab0382270469284870912022c3a9473988be185631780070e72193a0eec1dd0eaa0a543aa845b1ed2130c69c800703ba1e141e883d71ec6310469180f50c2a1db42c6881305de1acc16a8a508c2b12244ac861d0c2a1894323831f044a08a400e910304c619923edc89b104a0cfc4264785800e191c3c2857f17fa027418f82268f0b1e140ee8f6909860fa41de868f0eaa34e400382050e7e43c407a90b90eda163440987ad8d660744528476d8f5a1db23c2c1dd1ed2130c1f483ad077a1d5422d80070f0a15fc82a901f17851e160ee83bd0eaa116c2368d39000e081c102874104e204ec09b83350eda1634415881310a61f3c456476d913641e443d4755800e3da469c87399b8217662c684c9110d0d2e59c8aa70f9e307a14ac06d07c627a20f2ccdd08821e120eecd3903af001c7b481079b42163459741039506163453e40c587ce089a052c4470bb1021e742858d1ccd001e0528755010e001c08781dd077a0eb40f1898a800f0294003808708c21e9a043c0a508d6001c3aa85a508c211bc22e8087052a377c03c80c511c231e45aa8082818b031459087f50205021e05282c1000e1d542d2864703ca021c10a81d70e7e0264083831f12b20eb461f83e7196231e20f2c755014a191c2d280070582118439c821503ca075c39f846f08ba3c9c3548ae11cde040c1a58959075a43cc11383e7022612ba39cd0ed01491a1e2d285f08abf) (ReplayFast.packedGroup 6 0x162c2c680070026224c44a87cf1136239469984eb067e434c4264007816a040c043858b0b1a224c22f8007112a064c266864300ba07bc275858d10f61af442f4007816a16340438103000e162c44981c1062e076c41c8f7b1135064e44a884d164e226a083c53b07a20eac245905c8207021c0838e82810f040c043864701ae3a0a081c3bb1d8a3a02074cbc115b62c6480589888117190c0814087810e004c04586311d7a193c2618d390c8e373c7af8d1b01ea07244778ef1143e258c0e58dc881173af40744087811609c40f58267060604140e2822f0f82328c771864701d208140e380871d06130c50f8dc91ffa13ac2948193181e3bb2074c0b50b1639a4741408b84e2099c77181eb0c4602d43238e83053214d469c808b0da61984181811501d222e450f8a0f0c86130c3188963056a3bda14cc0b50b1639a2138c3bb1a163d8c7368109090e1d0a0facbbd178a26147c68ad681ef307c2c48c2a816b001c05a80f68363043c2ed84b103ea3c6a05ac0071056001c05a8299036209c431788da85333af405a4271899a3592133c61b05c20b8c3e083ca83a3099c74e41b18362001c0e8801304e22cbc741427187763a520fcc31703b5079649d8e0c83a3001c415800703a207e2077c0ef0251074605a88d3000e13340e8885303ca1f3c45641e59ffa13dc27586a3110107460098317016a001c46981c1042a07940e88a9103b6143c55e41e5800e004c05a88d30382145418b81e4842b13346918d25090a13ec78b83ad081107960f28f7b107d070626683170c4e3f246b786ab0b5a07640f4873f038107e6862889681ef370407b41ed804a10220f2c897111a22b42c4889f03b7190c1b983fa836707d40d941d7847e071a0d8c0071055040e2e8857c81f7163c00040b5800e2cbc7b4408b83da06ca02ec643016901562648822802701540098ebd01f61364009405580ba0154045858b101d022e0038dbc80ab0174009808b0206130c32481d70b16076c1dd8e991a4606c446c8a6f129e2ab402a8a8c83b7162c2c680070c8e2a8c48b899f05323d7c5c080f5216e345c5ea41d78206130c009808b000e075c1dd8d2303b607762d388fe83b706c44a988dd14e62ad402a8a9083af001c0eb810380ba004c081858b03b60eec0d8882683b716342c58bb68207017400386cd17fd0176003805d05e2040c7b487970b1a132450d4103800e017417880130206076c2c682990bd1076e14c88b48207017417880f70b1a170202ec013000e040c02e87970b1a076c261851683b7275450d405d81f6190c00986250cb601741dd853511de07b40ed801501d209c2081c0130206130c28b808b0026040c0ee858d1fce130c0f283bb11de07244ef84b283cb17a42618f5f01ea345c0f284ef09922db402a8bc883cb13244ca41dd8206001c00981dd077606c445a41dd8206001c0ebc6490f0a004a081c0130206017607b858d0116001c07d864306960d3c741894d154a2a5c526805d0a31040e1dd8d8911dd03de0038e831055021e47783e10395004e003801308be040c07b80871166162c34740f78206004c231845f08aa03ec00380f713de075c2c58a27143a233428c83b920564044275860d192a278a0ebc0071edd040e009845f0c8e040c04381d70b1616345d5837103920c520ebc00703ca317c3fa408788be001c17880868207004c22f80f70206162c2c68e83062a317c5514103800e2ffc0f28e830b1207241b88aa681ef004c22a846308be001c178821501f6190c64a84eb0dd23a0c28c87a4802703dc00988c91ece2312009c0f70026040c2c58f6903ae131c50241d7898603ec04588e103ae072c0e484c713da24d44ed82a50b7d03de081858b1ed203dc0ee84c71201077607d80131ed203dc0ee84c303ae42ac0e541dd898e235207bcf690206162c7348f69098603ec009808b0c86075c05a81cb039230f468d80f6839714d432188ef07ae07bc2bd850302d717443a040f79052251c5348a7900ab01ec7f840138026015426484c714010156009803b9d061ffa009c103011603ec0b581dd0026132447e40138b160b1c16a86490b1a3d7c68d803b01ee072402a81f90e7a26045da8b59039642dc75483ef002507e61638649000e190c3fa853511de06cc1d783d71fda15ec0fc81bd088e0c447918473066a03745e1837d10660cdc42342c7899229ea0eec16b1d06207a0b5c4c7020642540ee858b1d0605ac46c41dd8eaa040e04580070206150427f862f03ba3a0c16a8d1b1ebe015401d84a10e960b645ae89850f3601ec75481cb082e0e1c009c0130dbe0e9a0e8caa70b122aba081c08b000e040a07dc1d101f6169c1638e1511fd0b1e0e880fb077240ac29b852b06e20724003845f05e2118c22a808b03da0b1c2c58315102228dc49e8c7f20e224b411589d31ae2278a18acd1b11b229fc3f388c2858f07240f28941102229045198c7f13ad07960f2890512223d1c46e41e59a362a7454184cb118503ee0e880fb0c5e0eec4b88e8083633a0c16a84c31d5e0bb207dc0fb0e9a201a07dc1e50b16022c0e8862f0c2a03ec74184c70fa103ee16a8e831ebe31a407d80f71a36072418a81b1176a2d6c1638982862b26245b08bbb058f3bfc75441b1965a16cc69982c706860b5402a84b50972319418a81b10a662b7230ac6150e9a))) (q (q (ReplayFast.packedGroup 6 0x301c2d98f02872f30d47c38c0a869b053408481d9062e0a6470a80b187a20eb40eb831701620fa41078b050d1d06861bf87b50342091216ec557174230045ca402b829a078c0158089029a00ac37f820b03d60c5c094834d1a6e035c71e875b025e0b74663882d1056163441242678322099a1a6c317029a00ac37f84d51da6182c0f181eb056e189c13386ff09aa06440bb895086632f8c7a18bb88057053401580e7126d0abe15782f10b0e13c45ee42f1824e13b45f242af82be161c71b415f824e300a080c3a110e900ae0a6821905f207a43138025022a075c1d6802b1a6e04041f4402b829a0adc0af814d03d2009408a84d1056e075c31382f90432040418b84c303d6078c015865f069a099e332815b8f3a16b2080c3d11fca0e5c32281010c3d00ae0128115075a082c15b821901ea1a3c322815b014a38d4157818104ce001c328802a855f2dc419a8267000e19445618a7684cf14243258651047239d2109c5e71155056e1cd8cb10c3d053618b86270d560c1417e86170c22186c17082f115e6053416583310442160c1b785c517e105363138317060a0bf430b86110c360b841788af300de099c30e86ab042605341a4835118de0e041e7873902b63d4c35285ad07560ffc1ce414d84260c5c18282fd07e6053465682ae847308e4276877a829b0c5c0a643f38426189c18b830505fa185c308861b05c20bc4579806f0d56143c11083f30eda160c641837e8edb187410383d1045a04bc05e818f08a613a21f9c3170426143c37f82fd0c223b4c06b84d505e2099c3b683170d5608843c38627060a0bf430b86110c360b845798ed307a208b433081c106fe0fcc5cb87fa8a1f0c5c109814d8d560ec2015c02b029a24ba015c6350055084e3138317060a0bf430b86110c360b841788af300de18741098c6f0a1e1e16202850509d1143e1e7850f07c60e7229ccbbf184a09ac60c450f87fe01e2109c5390dfe0c5c17e82f10c4e0c1430b86110c360b8457982131da6135406b8e3d000e143a3b6c0d709aa174c284878501ae13542e9876c8a730c5c17e86110a720cb41a44539862e0bc403682fd060a310c36a861d0a7212aa3c2c0070ca229dc5b18e708edb39cc32586508a730c5c17e86111da60bc4036830518861b5431386170c360b84579821304ce18741ef839d07d614e4003865114ee229c7818edf182514e618b82fd05e2189c18286170c22186c1708af304263b4c26185d30c9614e2109c3d104250bc618b82f104511d6e2848e3a8eab26dc6178aff15763e3461a42f1862e0bf43088ed305920adc18b82fd0c2213d43aa8c6f05e20f4c1164755862e1b8635581c1108222bc416888f08c61b82352d13d04d91a7e4d18aa7183e3b9c60b410181061a94080869e8a73194472244f585fa08941708208838715640fd85390a6e007a050c0a10cbe189c0e1834d0519028627a828c813f396c050809e852b2c8414a474d848a092405680b701762b523a1c88309ee22ba157c3790702033c157826c8e7b06841bf47399d620e0239accb5095d084e109903c8acf183c1ce45638e6a158c2b38e388e6b37ec2b08e0486330c641c0471b8096284a38ac0250036045237ecc430609004e31380f505ee004a0d0c0ad016e0682374c62705be2de2366c6650d4709642d6468f8a7615fc812839c81230244056913c8cc30a7c7824649844e160c1bc43b1870235a41bc41b5888a14a2058c1d7095612b41d88109036a02c2318c4bf1c7117a631382df171a19242f441238c62048a327c61b0739192630d853b0a7a36ec17f4123981a13dc091463189da048a033c0bb1df500260bf800900cd078614985d683670eec0d988ef05f6078230ace391c0a159c722450f8ca2143a2f4c4a70c3d07c668c81f1069f0d3c18245db81ea3c622ecc65d0d29173e012813e87830a7433c41e183c200520efcca70782077c0f98014867b184473782af0cf10c4e23f90d882430cf409083128b830fbc30f458f89fa3f12172c2e5047e440c14643b5876a28622c0cab9108d155e53d8a7f150e1bf453c4533982e30448048c1a89df1684277451795a621ca287c5d31c7d13fe3138fc8838b16a42ab861b038913be45c81fe89b3168474b41c5838a2952053c0a712b5132e0f584c784ce0bf225aca490e69100620087c8836307ac0d8428f8b522fb4499855d078e0a3a250c7d720fe21320dac61d0369122632f8d5e88c718bc3c8407d818201f21fdc32b116106c638d81b087df184478a432b8a6e3afa157c32b0f4100c601882ae877b032c89743a79cd222821a7c04b188504a61fa812905c60bfa043d103010d087e10382b1043d0d2e1ce860f0b01071e10281c68687440c463431584e632b4158824a823b38d420480b902390c4638c804b07910ad6321865b05690bc62e78c6e85b3072c7b142c781ba06820fac1f515050ad649d8e2c853336ec49b8304836b0b846dd81b51431046e32186270f6a0b3408d867884e335d435541db86ae05e416641d7862e187424484870161072e1de83ad1b761cfc87841c1800e25f20c9c0e717bd040e33080f30c3d02d657a858915d9021e48c833280ab08140eb4013a162187a003c0070026015475e8f690c8e2b1a02ac00700aa3da2009c0b50b1a2094003c6310c9e02d404385d90206021c2668631016a) (ReplayFast.packedGroup 6 0x2cec6108a39182508a60e08651147a0dbc7728c33178e03dc2708b8e844b43ec52d8339067e291a078c22901e208921b7c1c10ca230b45a1906715610d8e5df909717110d3e11c85091c42355c58f426795de2aa460c82db04cd0c967c68c1884cf2bbc79889a48487099c4c34127824e09c4121865900120d3c69a82d3001607041928840869f00240ce43479156417c45041f98382174c0fc40f781ee29da18cc8a7108222ac3fd8e8b115d0be61a387fc84870c6412182f903d2049c6b942dd85ba2eea1a4c54d00ce355a1a3cf890fe10c6618c81271aea0be218cc3190012049c005835b02810cc62c388aa85f3049c17e834f05f10cb641b8f8910850c6609384d485f3186c1e580090d560d6c30881a305f2249c00580d71bda391c6ee8e5b0a92128217cc611058f3b4c26a414181ae38ba093c2c703b207a409381298e7e0b62093c2c7024e07640f4814105fe1cfc09441418c3a0be4256412787ce050416381d905be197c004812703c6189c2f782270cea081c2ba4141858e134400481e3033904a66dd83ad0955049e09382c703d2076409482ff021236ec39f8021075a348c0a0831781561032094c2f90daa1cd2093c31705fe042400482c703d6078c0ec8627024e197c3328dbb0b5a15d405b80bb0a2215bc0a04127862e0bfc084800909a20b1c0f481eb03c607643138319024e070451e823902510c660a185b6862f1b5416382f90b250b2e16085a515c90b26447818510a90b1e17e82c70daa27f2163c4cd09a21b8215bc2c117a63c7411042af838228f444788af08c63e1a086c0b7021a1c5a150ce571c3e165c72e4267977e3cc456c42198012002a0fcc6511c65072e0e081728343223c4738854833b07040a6c841105a0b6c0e0800b0ff6210479888a6821b02dc05582d080130c5c004810d033a072c0fc845b029905ce4538883108222644328f570ff505365908379056e05ca086c317001205340f181eb0cb6189c08686e70396068410c835106a61e720e5d0c708ba2c82086c31700120434321814d03c607640f586270396175432d86650b5a192415b82c902e602e43ce4173964202f40f0837b02e619f2086c009062e0d241a98351029a078c0ec874d0e920434373875318dd0866004814d03c607ac109c65b0c4e16da086c317029a00240f181d90e9a1d24086834883af223c43a8899127221920e5c06f04321ce4590837883430dec1bc82b704cd065e77e8f03073e31aa0c8cd33211d056e61085b31831049e3bc802881ef03dc2c5858d1829019e157812280572e6c2b58b5e801300ac235800880570c5c004862700561ee47cd82ff0c2e2662015c06703d6078c18b80090c4e049c7b582b7005604b40ad8fc883070e9c19841299aae22ba093c06703d200240ec8d730396075c7b1406780120c5c3138ebb0d56187430b86110c360b8416c802b142601b403383170451019e004831700ce049c1ba8e88824f0adc1bd81950e81019e18b80090d56189c75d861b0c3a0b8416c86110c2e00ac509806d056e0a8c27a83171d76184476983db098608b42d78f69042500ae67b8fab1ed5002618b814d03b2078c0f581e900560bfc5c686111da6002423082cb19ca431c6b58197066a3b243ab836f012617541f380d71c7a060c5cc899b12aa26ec31e8f8680130c5c01582ff0c223b4c171814d03d2286430e8b8d03b2049c03380090252160c0c8875709aa035c163822700de2e2c274840308e50646093831700560cb417f412980ce186c30883d119c5049e18b802b02520bfc3088ed305c605340f181e9143218745c681eb03b2049c3ab84d501ae06841508393079e0b1c1bf81910a2213a471d42c7856e0b2405e812f0eb50a8626a82c706fe06440cb82490ba60c64150820f07d20eac5824319817a1e74049805b080a15cc27442c784160c620d0c61b0c220f44116844719c5049e18b802b02520bfc3088ed305c605340f48a190c3a2e340f581d9024e0684163820906c60c641a383cf095e3c8c06b87790eb50d8e786837e863308641f483ad01ae331c8868e3c858f186c30883d1207a338c105873883430c5c01582ff0c223b4c30e84d50daa12c2093c2b70e7902866198b8f178e40d4610402b862e00ac6728155062e00ac8638ce502e20b1a015c14d03c60284044814d03b2028400f81a100560be40f483170c4e049c32e8b7719060dfc18c80090c8a3f742744127862e028408781271a6e035c3ad4127862e0284087814d03b2007c0d0802b03d6072426184d51da60c6432483790c1e1834314818107ca0f7c19a839d07d60ec41b181271136146c62682f086c70e5c1b18ae718122ea455084770a5e43ba1d8c1230a3622321cbcbfb173e2f244869100824f19bc639812686c731cc5e58ba1024e44021aec53917110d362d8862a8343053405081e301120534050879900560c5c0d0812f020e05541bf80090cc20d8c14d835c8343028437f83171f02035c26a875a814305340f480a11ae502c6113857907d102860a681d9062e075c0848299075a12ac05884d10c8a04240a681d9062e0a640eb802b05f2078c0508e0d073638d4274813b0ae5028605083b0816304240a681d9062e0a641d681d7005607ac0f181e91f0224ec1e8839d07d602c41a683b10cbe17a40d08629066a0e5c4578f8717f2)) (q (ReplayFast.packedGroup 6 0x10c13a85ab027621d41b0878d0486130447a424389aa035c12188af04520e84334426387a60f7405881e305be018c15086270446098c7e442a1a20635cc15f806c833b07045a48a6512d23e3456540e9977e261c56c8a8520162c5a058c003063602c4001819d05ea083418d8009054203a42bf83d1126e04f40e088af0c6a07d43a1866a814307d405042a199920d0a058c1c1016108960e08b0116a22afc58f8e7c833b0024001831b014a0672058c1f5016101b6036822282b707040ad8aa91842419c59d40a580120b7c124822507ba15fc07480a4844b002416f822484cf0d14116cd7300da088c618822d0665089611282228493081c0de8342846f04bc05e422d93ba31da114ca7516120cfc5c7422581be31dc5c182d0841f08ac1074219a0b22d220adc15b1839083e0e081f884171994290841f09d107e645381f50efe22620fac8a7115616cc457419191563bdc42a416785921f7a0afc5f10d1a1c5a0a0c1110251049e1e383b48247036438b410d914e219444c903510e9024e0b38ace80f3024c02d4003800611ac0048079000619640e08347105a22bc19f88548127024c055814680f3049c004807905be042c69a8575040e03a41e8857e81d302ec82a876480f3002437281c1147a01e417e8d35172233441ad83190b5e02c645388411132359c3fd4079824e042c1e8861d045a40f414e8bfd0d624094274807881432b0c457407985c6051a001c12700060b7c69a808880df3a8406b4037817641d2001c1270216000c01b81e3056d00de001806f024e1d5c004815f006e3a8476984c30c2218a417f80f51e3203a47c3886a80df0ebc26c4037824e00241ad81410006009c124815f0162070423782f9006e0e7c1c6838b07563ce403c806f014214b42a5854f0ac2393470e8d930b2e094c4d9407986b6398c7118e55163e048c2b2866c806f049c0048141000607043ab835b02be009c12480b108de0e0c00d846106b60be4049810d00de01e4050852d02ce0e842a58e1b0a9e36440e4803682cf2c2453a897720162e22086ce4b1c4640bc7728b1e816307043ab83d10162035c26a810c82bf049c00481c10eae28f47508ed3098618441d382fe8247028457b410d8542229a050c9ad184a30b47c68ab080f32efc5dc85bb178d01be54a8b0080cf3efc612400380de0eac0a0806f024e009c050832b00f2002410c80670006043434f4003801205040378127004e02841ad8237043201e403381c10ca2000c1ed8ea080070cac20881670a12048c7288e5f1c92388488485610a92150c38083490e122f9460180031cf1048e091815f0b6231cc5f5406786560d6c731816700ce142473041678806122c58184e8821b0d3459b8533154902860f1831480f301bc0a081270a760eac1e88229193202c2037c02700120d6c0378079043204340f180a103f10436037807900120f740868b050e0e1c5a050c2fd0c2203c41ef892680f30f44037c0270282049c03780790142059c69a81e30c2203c41f2892682cf01bc03c800907c607d2050c025004e1f043ab800903820d6c51e8651044a078c07883e504cd01e6012802700de1f041c881270eae00240e0814119322fc42bd8a3d1a6a0bf4314875503920644050406f824e1d5c037814100f20bf40f582290416059c107892682cf049c037807905fa002469a814104521d5c0f5820b05fe03d40e484c30762059c633839c83eb2c141bc871682cf009c00d847516ee127416e8167189a07d2114c53b0ace15ea107c60f0c1a0e72105c0090382194451e802706b601e47258d35220e09243aa8e2318e62c7a03cc61d0c9d01be0a0839b04163264107806f00f21014239420f88823c8c58287168417049c1c68cbd07360fac00481c102820d6c51e83cb016219441148e4b1cc6078c88380f71bde3b7c2a48c1881630e3465e839b0afe2fc42bd82fd09aa083c10580b084cf035c72e42298382089651e822904cd0506093810b024e05041128451004e255c15783251d423b4c32085dd07be3b1a192c0271cde2f4c00481c1072a0d6c51e83f3069d0abe0a083d10ba508961c9810a828300241ad8225055e020c350814085f32bbc6108aa9064a2692163c4a3092e126a0a0c1410dca174a0a0c00906b607045fe8a3d0282049c157810b004a0e3c1f981468283049c65e84d502810abe1128461024e042c201802517fa051a112c5af00120d6c09382c7055e3a8476984c30c1e18443068d3505fa0bfc0ec80f5021e0924085839d073e08941f9832d079e0be21f9c4e908a637521e7c6291d5625ec3368e21046222a2112c22508ee127a1d3c0f507610abe00482ae869714ec1a542c7858e049c08580271cde2f4c69a86111fa6113467185d2858f049c085838d197a11347e980090c4e0b1c17e82ff03d603d41cb83cf1d4218a40e485af074d0f3e31485af09860ec43368f1901d303a454343b19e3208921d3c1c1014228f433643978036009c5bc840a858f049c085838d089a189c30b82c70bd611cc03783e8858f1844093810b071a32f416342f18e3e1dcc199415f85e2057a1bfc43b1c110de606f82d086c7438413742439bda391c2a48e5a83a73bf41b1403783822c7c0388a3d06b60bac17e8deb05a6151401b8253035e090c3ae895503a618dc36485ff08fa1a021bacaef183a) (q (ReplayFast.packedGroup 6 0xb2403381410306012c0eb82f703c6007c313813b047a0154199835504a236ec33a81ad044602f4202821884a3009c3ba84850cb6337410c86730d7d08f624281e3003e1aa411e823f035a02f43c28dba843333741288505057d060e0e0810d0636050400f865b0122075c08687a70592050403381e31c6a0474013840503062c14125418385023c8c136414180ce0b2417b810d03c6007c00480e7028204ec0c18481022a19d4020822305621d020c1cc8b027613f466e83e70eea110401382bf0cea088a0a0c01f0f4e078c004821509021c5413a87750c1e42e2033c31b0382019c11240cf8432223a033c2c901ea04343d3831b03820a3c06788ab1132060c2c38066819f0b2408680cf05ca0502067c01f059204343d381e30012033c0a08d2b0502140c2808741057e34fa067c3211476033c2eb8c630a061eec05e826d01aa3be2147c10d0592012e0f185a9051e3a5c0258d72859304340f1801f06360704181861b214a0b241f781d70daa3452164c31b021a078c0e083030c3642941698899105a2284441863b19850abe19e805484eb0a5c02a824304460ac46a383590172140c32642438412160c1e041fb8fd61a92086c009021a03d40e0831b03f611ac133410d84860c6c0e0827500c60724086831b03820abc15bc86511063d5445342af9a2a0eb4124427583820c6c12181fb0012007c13a81cb03f207b60f6859100bd07b627e8a3b1bc213a40f68f0c84eb070418d8243001221543ef814d1d9e223c10a81ca8487007c5b781fb83f609d41a283f505ee0c6c0e08243001222ac3fd882d10aa21944508875114e1f7c0ce82a50a6211dc7ca807b0cea0da418483071af909d60e0831b03f609d4150c8ab10ca228443a826b113109d618d81c1001207ac031819c83f7007c3138cfb03f6044408482fb077608ba133c15310a9098e0e0831b04bf00240ce41538ff621943ef8153111d07ee00f862703f633ea124c063027a24da121c8fb01a23d4404a8097044602b400c820883f707ac0fd812719e5019e1ae8067211a441a116c86510ea426c44c42298986366a033cca100cd02c65a68b3b01622d0a112c88f043b219444182199eea229a107d097162d07e642a81b3911e1f7c0a68ece833b21043fd882d10aa402c453418d829a3bda0adc1790cf505364208337105903de6c08d8b1a82361c6bf900f1b2903ce5628d9e816b1c6480e40a795d202d2050c485021e42e2036c4b5021e0eb436a89370605007e036801f00060c6c05081c1014e078c2d2884119a620b2053c0030636070403680090299021e0e0884080db01b400f865f194901b600f87af003e01b416f80030636002423581c1115e03dc45088f3156e1bcc7d2406d8cbe007c3138fff003e1ebc00f806d03c60b042d2806304ea11bc230825e80db007c87b82df0cbe000c18d80090492021c2e485c706863324115824500da009c64b840908d6070405380f319ba04ec36882f081e7070411c88af0c6a056a043c01f21ee11ac00482df049215fc1e881c100060c6c0c682fb126e04f40798099115e035c31a8086831b0024001831b0382007c16f82490afe029c1e983d108de018c0368fb71b760444765893b038e1c84314822b02f211842048cdd0472056e0e088af0cde0864114893f16ad029e5fc8aa9184242f459d406d80c60b7c24080a51ae616d403640a5816e09148814087847221543378519067e2a7a00fc0030636070445580090382007c001831b010e28f405285d30ca20634048815b044902460f583710c4e16a405389eb214a24cc1df86190c1a3e2c048836282b7070451e81f8814b021c00f80030636002469c81c1147a08940ce80a51dee25748578954814b07040fa408780120704001831b003e07ac16f80a102b60dc405380a50ca2021c6168c33137614c47538ef6810f07040438ee504320cfc1148135138e2a4a052c01f03d6029c052415b803e07ac0ad83bb1cd9056e0d9801f03d6018c16f84811ae619d41df815a8367007c0f5806305be000c0048d39036609241334207838222820fccc7306dd056e00f81eb0902018c16f80091d2e16a411640a18012000c0e0831b10a9007e00480030636007c0e08651014228f40ad8c291dca30d20adc01f00120704001831b0ca202841ad8a3d0ba607e40ad836e83f307041ba415b8b0e398a050c01f00120704001831b0ca202840fc822b02b630bc3bf8c1c82b70024001831b003e02840fc822b038219440ad8c330efe30820adc00900060c6c00f80a103f208ac16f81c10ca2056c103820f038240243bf8ab6841f1dfc612420798322c9c55441f983c6018c16f8009068602b415883d504da056412f415b838203de5a488f3168502860e08651014230a45a68abb200e30d2050c15b0382028407b8c33185a26ec8098b508143070432881c10142161c0588fbb087902c65a485e512d102865a18c29010f2ac448789ac80ab08744dc401f8012000c18d81c1003e28f4050401f8162078c00481c100060c6c16f806300aa081c00f83d1010e08ac0fc42078162078c16f80550006018c004831b040e36ec1e8820e840f000c16f80090636081c107c20f010d015629e8054840f0f4405881e300c603d400182df0cbe00240e0831b0c4e22641318211040e1a9c2bc857107521c6c50984751d4a) (ReplayFast.packedGroup 6 0x184453806d021600ac43a8d09060a22640e49035020e2192030c02b0006190c036865d00aa004c0e080090c4e084c0f18d351f36187462180430082087c35287df10aa223c0a682a306d900ae00987570382004c036802b1132000c03081e31a6a3e6c7db82e101420a641f588a71e0616bc5f8406180da05cc313806d0cba121400186431ac600240e0805501ea0424088806114321de4133406d83820154001801300da01e408588a70a76012c07a830505fe07240f5861d11320f445f885af032d01e600481c100aa07e2036c0130eae00240e0805500da070402a81b280db2cc47cb8b2480ab015400f865b085e0704004846b00f10186001893b0c86196c31382b50c3e076466f40558006004c0e0821303c634d47cd8d3905a603d402a8a8f1132229c297887508ee3c642ff863d158d015600182131a7201540e080131a6a007c0048f9b0c3a078c1b986430cb6189c37e88990086010410f86a505460afc28182cd066a0da403040558026072c109402b800607ac668812711dd004e00481c1003e004c3138eb30b560672009c02b0382000c02a801305ea0b8c03680d710ea219423b849b1efa0e7c4778898802700ac001801f0c86189c03d8013060604cc0ec81e91af5004e0e0802b00aa01ec05880d710ea000c00f86430cb60c3c00940b1826601b203dc1c100aa000c00f86430cb601ec06b88750162226407483030392074c1d0886481d3070443a80d70bb502c6001862703d61b4c29a88ef020602d203dc1c10056000c00f86430cb6189c52481b1096a335c30f8899073e0724295854e80ab00ac001801f0c860024074805480c32c2450f820e80ab070400f802b0cb6015434a81e30c5a02c418140558012000c00f802b0c8603a40158003003e11ac3138eb30b5a06c40f588ef0a6a190c32d83030206086405a402b801207040fc801f0cb60704004802b085e0672015c0090006007c02a83ef05ea0b8430d861d0382189c03d819d055e018444c80f100560fa408e850302d6043208ec6430cb60b347e283350ba215dc0fd82a306d22152015c4c3114e1484015410d8c86108c19d857c805714bc7e285af131a00aa078c1c100aa000c00f8009033a0b8419e8caf07ae3e74108903c80c3015417b861d21e101560e0800903f20704004846b00aa078c0ce40558382015400f865b085e097a02ac01f0006190c00480f100120704001801f00f606743138643060601841a2829700aa1c5432d83111d4a04341f4856d07523f1433c87810445043600f80030c86018400481c1033a0c0c1a28297038222ac00f8003050214847ce8fc5054623e2030c6270006007c00481c1033a0dcc321865b1f6e018449d82b51b1e08140e381ef0476140c0d680bc81e313f414382cc80f7000c0e080091a720672001c00306363e0c00f4003800603c431389f701e2000c03d85ab09fd01ee078807b0bfa000a03dc10d0c4e01ec00f410d821a117c001404b81ae012a086c00903821fec3ef885511561f0c44740f1803e000c3138547042502464838d3d122501ee2a3800280f322ac3fd818d10a9012e78c88748007012c001804b00f60b7c69a86ab03d601e4313808912e63aca03dc04b000613cc03c804b00f63e6c0f18a8f0cb6070404880b181ea08b2049cd3b0bad01ee04980f103d6072405881c1001201e402588990eae035c03d40f1816207040258079151e035c0e2810c8163189c75980b103d625ca074c2e3030502c6025807900120c1417e8105028101e602580030162012c1388078816313cc0258079171a0b7c69a80f503820024133804b00f21aac0f481d9025101e602580790005024e0258f8280f7074c04983a101d101e6279807b0096070400480f100f2047405881e3059504760e0804b001202c40f882a0816303d4133407980f6002407881c101ea01e4392826680f30704025807b00f20024078811d004e38d426584050162078c69a86110486088415f81e10a0e19da058c0f502a602c2078c07b00f2012c07382150e2a24dc078407b89e601e40e0807b02e6035c086804b1a1105ce242809880f7012c03c81c100120fbc18081eb042a07b41504079809601e47c181c1044901e60258f83038201e40e1804b03ae0d140b981e300f61bf20ebc1c10386012c7cd817280f3012c03c81cb9a6a187417082d880f3012c03c81c30395071602584c68387012c26540f1868a039c08a807b808203c203cc4cf1d3d019e4c38b5f00f6241a025c31b0382012c03382fb021e08f403c81d7038a022203cc23d0096019c08782fb063607043138079038a2ecc150407988d601e411e804b026a012c03382fb047a070c08784ef003e041407a831b0382002412888ab1efe287c3e08ef704f20cd411482410f6909464558f1917362efc5af9027177108f618d804b00ce043c0e080f505f6098c0e2822c821b043444c4219803e070c0aa83e100bd019e025831b0382019c0f181c506060b8c10c806d03ad0866025806703c60c0c171861100c6007c0048183830633f2033c04b00ce04d41314213801207040ce4183826605063088f0680cf0c6c0e0806704490436432909710e9019e235806700c607ac03cc213003d019e025806703b207ac0f4821b00f2009409483c91342149c7e14067803e0c0c30882e319f9012e18d81c1021a))))) (q (q (q (ReplayFast.packedGroup 6 0x5546ec83770d863ddc03f841108263a6c6fe4007800e06746fc804302fa052402984110842361401c8c591a960f9c1ee8041020e37fa029c04308820364239800719ce33a40b783e71c21010e0ce8df9000e37f402980e50082352c701806f022a010c02481e71b0901be0ce8df9000e014c0208d4b006637f40a4806f1b0a00b4060841318ad01be02980e5000e000c0e640539b6e37f4029806f1bfd079e6f185490749014e1ed8dfb086a0f9c6a58075033a37e400384bf1c0211140298dd903ce07f2029c44500a6036406381610d061a44036c6f904ee01b2037c4c3000e01ba0cec00707c205be0378dfe823305bc6db404181ca010408c417d800e07a2064c9a90d0500860108dfe809b01348688898809b1624198400d9bf612dc6ff4007819201346fe80071a4637fc6fc800d03e63a7c0be8d8508262174264886482fb003406480071a4607cc6ff80d90086347c2558d5b08e6120c221810794ae36da003c0c91bf201346fe8387001a12441f384d11a96380c0188de3020e37f4673800710ca229c20983f11b0a220c66e85050089041e0f9810719b90136006877502fa37fc1f38d4b092203246fc800d01b2110470183db1bf60e140188de308e606742538ce9004e000c378804c83e714244bd8e0082fb003422080c90986348c5b384aa819312a41eb8dff1bf6008625d84b71b6e3ea4700400d819205f46fd83d7088600846fc84ab1a4618641ee82471a96157c3078657001a07e46ec400d81b20c2c0068e010cf6070411c417d819237fc1db8d23096e380422a850b02fa12ec6db40c98822124467483e70952352c6fc803303e60f6c6fd83c30dbe1a6c01682651b0a032463e8df283e737e41f38d4b03e637620fcc411092200cc0db86930d960e8c1c390811bf907ce063803307b609946fd86930d960f0a0f8c4bf1bf507be2928e011bfe07b61ee84b71bf507ae25c8dfe83d3000c08b4119800604620f3cf8309a9079675a8db681b3036406f822683c705940b18e011e9637da0edc63f0bea312c33c41278406090a088c74f147d016e02d8e7b01ce079c1fd405b811a16a431181110006049c012801b076610c46ae86650a4e0e6432f8fe100b5049e088808d0b52188c22b86650dba2daa088c1db065604440938fdf0266103a0f0c65f064e3b820edc3b91ab9076619a867b0cf213ac2d7851d06ce179a0ebc9ab20c639ea0e9ce430c62370a0e8c1c11175072e10b8ea0838f237c07e8a848283050464341c589fa1804059867b02ee0a7c12c41c389a61344445887107c2118422e81c310c207140e588a910a2071c7c482bb074220a444a8341201a16846da883d0be2186c15641c389a221c42618ec108c221841f084d110e2134c44584c30742225480681d10386040a0e8cc4519ea22a20e5c1c31152134c4458f89067e20a20e1c1c30389071e268872710e1071626888710986118423788611536311484b8894838718fc26984d110e211dc26181c306ae20f441482db0c7a0f8423088611efa225479d8db48387222c2618c890cf506fe0018810828b00fc0a28664817f203440b80bf102506e6262880a83673bdc3f141b1901a203c2c38812821710043c540f3821606c2000c00101e506c6001880c835b01cc62841a189ae14220cecdb50a6e1dd20cbc05700ea10d47b0419382ba039c81d418d80060c7a0c1c6950c2642920b9c7fb04622102022c045085a1d8a0b5c0c904f6414a0a9c3230371051e4488823067e212a0a0ca450f6104b62f68c4682530a447664127857a079c656411da1961fea08dc023002e07da049c0930be90446499802903e60fea087c95904d902563fd8865022e22ec04a8c530fbd01360fb804d11d904362788635212632fc337400180022b1412a8da6821728fc2c38a34821301240fb410782f215ca082c23f210d040e05b80b90bb903a60748e7a81e310a4215876b0cc903a60738ba680f301e40a340b58d2601a2058c625090a1ef42e040a58cb631e2010c4870041028662e8ed88123000c4b340858b9e1dd203dc4fb046d01e672c8193028d01b60bc80bc80cb0c8c0df401f8b8a007a031c777110501862238c3680ab08c47988f8f0b3500ae02281d0803f190c7e286790af605fc3b440158c7a18e4558401386a604fa004c0b701720d4c6894003803e13cc009802b026a189c009865f0006007c32182df002a00ac187861f020a043c00480b5091e31d402a81e31a6a018426a90e907d10186096864306e60afc1e280bd033202141368ead0cf614846cd405580260224313801305be000c321812d13263acc1e2805503d61a8a02ac01305be000c32183c50c4e3acc4c9812d11de1a8a015c0090382000c00f8643002a00ac02a806101ea068404840618006190c00982df078a076c3a0405580260b7c001806502120792015c013002a000c00f81db05190056001801f0c86004c16f865f0c4e2e3403181d9041a00ac00a8131126e333463a8fdd069500ae009806303d2076400186e90a76092200ac0090382005401580d70fbe21544479051110500ae0e0801300c6000c00f81e30012264c08d83350be5005631380130cbe000c00f864305be018c0f181d9014a3a1c30f852b038207ac0f481c9002a0e7c2a788988027000c372801f0382015401580d710ea176c0e080130006) (ReplayFast.packedGroup 6 0xf142b9406d91763bca034cc4900f2015e307807a80a703340c94051900600ee35d8921007500e640180391001012601d8802808714d42aa804187b21b5a01fc1c1102900f64058cf5102d00ee405878b007220044038401007a1e3a01cc80b100e00ec3e288171f9600e43c5403d901606e44da403ba08600c201cc8070802130c0c087c5102e196c78c8ec101ea00e440283a1101a1a543f1881120161ffa01cc4c300621f1440b863f1cf61f8c23088130067076477b403180762052017c72304e500ae013801b03ed008686d80f2802314c42dd8730801f13f4059829f0cf500360108f490c29001e007802b000e36940108d4b005e02d40038da5006637fc24c80211a9600446fe8387005e380c0188de3001a376406c86cb074610442098d8502ae42b2019c3db001d00861ee800f801a37640958dfb1b6e003c010402d865e2dd2010c0071b4a352c01780211b6e00446fe8dfb001a376425f8e010616135c1fc870b135201a2010cdb7002237f46fd800d1bb203646738411004237e42098d85001e12fc70084450a4a1e8c23981a9008a28b2007c3e7001d00866db8dfb07c2003e25d8dfe801b003c0b280111bfa001c6d280211bf200f4006802d07ce0f6c6a58dfb018e09944d48196805b37fc0088dfd00ea00846fc800f086e0594006803303da352a006c02d1a96003c1ee83e7001900b604d8277004237e40088dfd001e10dc01c8dfb193a12fc6db802d02ea380c6f9809d0ac500e606c83db088637fc25c8db702ea02f2016c0d904fa09fc6fb86851c090086010802d02ea00e40088dfd001e10dc0b280071b4a0364028802f018e099434886971e3e1bd40ea86c704ee062c05e8447088638146fd8389079a13b42de83fc805b003c6db84bf00a500860038da50292052c6578d84801f00446fe800f086a37ec010802b87ae37e2010ce01004200446fe800f087238146ff80071b4a00ac6a5802f036e1a5c36386930d961a4479580a30866036424c83870746104420983ed1b0a05e43b980bd013a37c40218df302923b748568de2805700446fe800f086a01ba007c00f1c0a01246fb81631c0200446fe8075000e369406c802b1a9600bc063803f008100ae0078e05009237dc70080d9005a015c015803f850605e43b9402d99ce33a406180cb1b0a05146f9402b9c02003c7028453009237dc0b180211bfe00446fe807501b23e8c53086f91eee1bac360806d1b0a00fc0158149011e09340bc80bd05260d7c6f9402b82c600446fe80751f463ddc37c86c100da36147b086fb005a37cc1f18e03005637e2036c163000e36940a58b73005a06241268df306ca0012020c0510081003e0248df70516058c0088dfd00ea001c6d2800f1a9601440178f2c80831a240db400f808201246fb828b02c600446fe80750066352c007805780ae01ba007c0111bfa01d40108dff009237dc0b1828b0066352c00780c3019636146f98e0300561bdc78f910900dd00ae0088dfd070e001c6d28499007a2fbc1d18549082200ac6f1400f802237f403a8163051600cc6a58387000e369424c803d1ec23e8c65986b70df63db436083a30822104c6c2803f192603340a4824d005a290c6f9800f04c205ec6f8403380a2031c34480328093380406c817f088a1edc6f880491bf201b46a58051018e00cc4d487831c0a06b40b090451b6d01b670080d900da1e0c702406d809238040bf80d9088a1edc3c08df31be20a140088dfd0b2e37e470185e100da01be1ee8dfa80db44242b085c2809338040bf80d9088a1edc6f880111bfa0f5c6fd83891c061e0c3c08e051f4237d42b18df31d7217842e140358e220ef437140219c020f840088dfd07b637ec21a805700ea03646fc844507ce352c70180c7193a1a0c2b1869103c601b2008c03507b601f46c280111bb2001c6d2814b00de37e401e8035009210440108c591a9501f621080111bb200d41ed8048802300d40958db7002238040f883db006901be1f08035806a361403e806f1c0101f62728168806b37fc0038da500ee00d403e8dd90186052c0378e0109ca14346fc849900fe36dc0718515023d01fe0ae80ec80fb01bc0928e0080df37fc25c81e480a70f5c6fd402187ba00840bc84e501c100860108dfa809301241f38d4a809337ec0038da5018e012434886971e3e1b1c02981490296361420384e5004300847004053888203641f08df900de11cc70191091c0a17b40f180431be6333c016805280df1454290818b02ca3802024c0070ca63692021c293053e37cc6fb802d81961df2010c4bf03c9001e0f2802d000e008407584ab008500b60168e01000e07aa016c021000e00b43c690290956045c08a80490d5500ce01981b680a705dc6fb402187ae37ec0108007800e1334021c1e9005b00b40ac8d8480730f8c6a5402d80a637640218d4b007237e4003802d07c237fa016c0c10292145406c802d0d261a5c7bb86c70316389c0b18e011bee111438987811be201f46f94053800e0464292852703d63802021c03900830f8c6fc4039800e00e406080c31a9637641f381ee8073001c01c8dff008236dc1f381490a2a352c2938dd900860dda020c0391bfe001c0a4851501ca3e9c70080411a96149c6ec81650316010e06486c480831334020403983ca00e40a480070a2a12ec25c8dfb1c02)) (q (ReplayFast.packedGroup 6 0x9441c8477007213142c28a070a2a00e441e89eb103224ac01e4025907a20cc00180390eb22062010c3691e6a0a8c0e48c3b04dd003e19f88e906d60aa4007401d8cba078200ac62f0029004e31e8120801f0b548338ffd1a363b0c21f81651bad003633584eb1b8a1662004c1cf054a0974179814b2031001e3208ed30d5a1684020900c8003117c010801d001e000c27e8007059a0cd42c785d106e6190c7e380090cba02c40bb8ead038202f415c80df027a009427486070916034c08786cd1d2200340098000804b001c27e82cd0c86008400481770572070432e80b10f7a0fbc00e800f0006139c45d895f19210086003801d0b1e174427e82cd06e605dc66d401d804213f40738003000e190c0048cdd003a045a010c003000e163c2e884fd059a190c00481770572096409a8020803b04d4783400f800e134c02e400789fa001c31f81a51a76003c23881771971003e27e8007001e024a006c9551286261c3a588c0800f0024001801d001a001c02f84fd063e009414e8ff5041200640118d2b08d61d041f083e707b608bc026812f03a1009600e800f004a02dc23585d6809b36cc6d88d431b5a36bc6cc804d06fd009600e809d0006002418f8007018a017a00ec00f001213f42fa80b30cfa000c30784e91fca05dc18f801d00f2081a00ec01d0536048c667401391e23bdc088400f89fa11042238732801b001c02f865d001a119422b800f0c1e1804105400f801e175c059400d801a009405984470025009627e860f09d2000c010c1ab0ee9004e27e867b001e02cc0bb8dd30bad0036003805f09fa1974006860f0c0213a40018441041610246959060801b13f433d800902ee04d415c400789fa001c2938ce0800f002400681c109fa000c450801302e2009405980210c1e13a40278fe506b20a6c18f8f49000d009600981710006002400685cb053e2a6c3d980d50cc50086001800909fa02cc30784e91fca3ad418f81d28027000c00684fd0cf619f430785cb0b9a13a40cc804f1e1a0094161400d8026002427e800d034a19ec33e860f0b5e13a41f58eb502da03740c781c11142008402681c1114238c44148ef50b3100860d2818c801b01fc27e800d015a02bc06a809300c100360b88009001a0a7c02b8358801b05c4009807f00d20a6c1aa84fd001217d4001831f044e13f42fa800300120c7c059860f1d6a13a47f28221001a316c0e488a100423cd4053406989fa002403480bc80ff002406d807f1e0205c402b407f81b613f433d867d0c1e0a4c274844d13a1004e235800909fa004c274816d0c1e0ae400780b3026a34c2009c4fd002619f42fa81c1114211ac32e8b1306aa1a543fd8841114e33c44554069817628ec09a8c62802711ac22680130bad018600180090cc5004e22680ad001e13f469d80090c1a02dc2d783eb1e12279c0098057826a067a009c1c11142000c2ac81c91f6201fa004c01309fa00240cd80a9032a320458d867b1e1a009420486010cba27fa004c01309fa02a402b80090cfa0d4c0308b208013015c05484fd001202ac030c46701090026004801316420df2004c4fd0bda037c04e872b0011015e27e80611f2219ec33e829301be015a030c01308da2c82009c01309fa02a405d80af0172110422b8061088e01a4640401389fa02a4060801309d2110406080c90185030609780c106a21d02064c1c50a8d030e27e80a9002613a42048025027e3c34055872b0529004e307848d002619ea060cf9100c20aca05fc4d11c2a133444780c108c208741f080be8183385426888ab099a223c06088990192030c27584f119ba22bc1f588a71e0616bc2d88fc51141030e70a84d1099a030c44740c99c2a13444418e1509a2133426e888e8187130c28c40c19c2a1344266888f098603044da888281830eec05fce1509a2345407a8051905a000c024cf5f007100f601e8089007f20ec6dc8818807b1f646dc87ca8077000c01cc031007a20340e088151db6200c01c8813018200ec0d84039806200f440681c1102a3f2c02884d1007100f60e088150142070440a803d00623e0c18e8048807b433c018c03f006203344098817019200c405080c28063033440b8031101a070440a80c3007900c601884c3017e34dc01f40bf9006033440988170ffe0cfc0d98803102e1ffc06688131a72402440740318062205c07090a50c1a433405f40e180621f8c066881301c2200c152881711d21ffa070c81701b202fa066c0cd01c2205a06cc4d31a6d033640b803f0142134406180cd01b1038623580be807300e405f8816807318844058edb100600e4715810a817f201c40581b919e900f62a08667017e00f440740d98c6a199c820866e819b070440a87ff067e34dc40140c983822054333904120061aec407403d8d5a130c333803c81872484406880f00a2205c235881303621aba028cedb00a103060e088151db601440e088150c7e0b3c40581c1102a18fc26185e280a30304028880e8183433c7928814810b021464040b58aba155429b8e908147395c7148d511c9e381c21a816a8137372c72984bb1cb5023e418880680c7018c453407f8382204479a8afa80fb071c4e5407b90ca412c3ef40798ac62bc201ac075086a00d2037c5a300de197427286650c4e013a037c5a30cba199430384e902761804304846508b2) (ReplayFast.packedGroup 6 0x11bc4ad80230be2117409b8e6e80bb0144115800d114e32ec687809d113101460048855001a21d402881c900ba226415e83d504da219403b841a80bb002442a867f001901460068051001219fc42a4051801221540068899057a229c43a8003007240d443282f31f5e22ea006c001114e000c01c87fb001a01740b9825300a101764538003000221d4037805d023a167c2fc8531114223bc06b8a0680bb000c01c806900b901be00180390002072402881c900dd01b665d8898801b1fec453800d039201b40b9825a80db0724034c00300720004028c08911760bca006c00300721fec00088a7001a02240b98071198a2264784805103ea1672028c0030072229c3fd8001011205cc66288990b460ee403987fa801b1fec00188bb022e01b40068051012a025c06880af003610246d1824f1b55014600188bb00d21094028906f02390036001806d0ff600340348427084a01ce12d88a70006313c08e40698006045c45d8da306e20472006c003022e22ec04a8097015a02bc00c801b048a10246d4400180d201cc006807b0002018c038c41710c90036039800111062194034800910aa229c006870f113214bc03885a5115601d447088a10b6215aa038c14318f1003603487df000600e443a874b10590006000846b1155000600088af0cba01cc43280690fbe000c01c88a70b6601c434a88990a5e118c84e800d10e901c6034807300f61fec43287df000600e4824815110ea03d424284b1073e3aa2034c07100d217643fd80030072229c09a8b7d004901a6038846b115601cc03488a700c601fc7d988ef114101fe0398063010a2192038c071001221544538003007201fc24284fb025e04d40128b7d0ff60acc4678f9080ff01cc15b4071913201cc4328875074201c407a909880e3229c44c852f00e6219403f808700e221d40538fd71105029e0128001115e21d4001803908ee18d46f34071801221545ef807700e601c4053848521e1029e43280630831021e004885517be01cc43288a70cbe04d44418fd710ea31e4134807480ff002442a8bdf00ee229c44c807310ca000c01c87fb16fa021c09a876700c6130c20c8ef109660402039c06900122154001803900e615443fd807f113217f4027407f8012215403480730336188c30185a70c2603c42ad4073800600e40398f5f105901ce07a800300fd01c61cf8c4080d3000c038803880a3000c1798038801301a444188a7001222642978003007211fc4d3882c80130144004875f10c900260348883001222ac23580ce80a301a4039886500c6014403d841680a3014400487af11550146034807300c6229c00488ab000600e4012817300a23cd43b888990392136c4504073914e1fec00488ab000600e42d180731132188c7e4802505ae05347984073914e1fec00180390a5e073c02885fd0fbe427c179854f10ea03d41cf80bf096501463fd80030072013e67780248013229c0018039009e226403980510ff604741528009174a1f7c2fe808680e7013c44c85df114e01a4441886500c63c0c2d781f50b6222848278fc480a3014407a800300e601fe04988ba80e7000c0548038809f000c039807f014e013c001803900e601fc45380a705de17dc16985fb0b52188c75988af20e23a8c69940a780b603d40ef88ba80ff01cc453806900c63ecc04e4073914e01cc01281731cfa20b2039c7fb054a177c001803906ca01fc4328c5f0322095c19a822b00e60bb203fc7fb114e01a444183f11f66228403f81c911de02161cf841480ff000c01c85df06ca064419a82ed1cee08ac039c2d3066501c60e480a680df0094001808480d301bc457806900e202c443a807f010e000c01c80ab1af21f7a038c06900e6226424280bf211101a603788af00d20004001807080d3000c01c806f115e000403f808700e6226441685d900d102c600080d680ff01cc44c88a700fe17643fd407f80062df401c407380fe01bc4578001000600e42a0807280ff01fc05f8d2480ff1504001803900fe02ac0128b65039200bc08e40ab80de22bc000800300720224054c8b7105901fe001806f115e00041b2818d00fd01be03788ab114e2c9c416409d9a722282037c09d010e01bc432846b111e02a43fd87af12da1f7a054c0a90f2a04cc4ad40a9813a021c03788650cba000c01c889901521fec09a87df213a1bc443a40a99132000c01c81cf014f346c416409d8672000c732803880ff045c0d1816700fd024e05f89c080eb229c43288830e861af2039c88f10ca2264039893910e901ce1758071911e02fc10e84851a2e374407a80e7022600b609a804e803b07043a2801d0286024a00ec745013a024c03a807100e6197c32e802d18da007463d402d8466197432f808d014e00b412580830176102a053ceef00ea01cc6558cff0e06112c680409d80ea01c403980930d6a33e463640938006024a00ecac90039024e3948b4e810b3cd401c407f9176366200fc535003d01e6082808880d3022445d8f5e80c31e346e880810959017e227870c80bb3cd4012405784560ca2027c0390d66009200bc01700361024823404d924a03f45dd4041852604a201fc5b3155900f60c2878a804b021c0128003007202fc7e58ea11032210c18e800b20f220d44b78d16804b000c01c8025106e20f44198477010e248401f40259066))) (q (q (ReplayFast.packedGroup 6 0x11bc58e8a9b1d9a0a6c111811b027d017602e804a808b196c042400d801a012a00bc04b002e190c32a40178b8a02ac8758687015602a435c83351f8e13ac32180630b8a029c001865b088a2c74484829b1206022c61c83dd07a2017c30c853d170e088c0478109002e01140ae818106d6147405240ab8d721e047e340a98b461c72053d0cf009502960e08b3081471214000409f89d2000204ecba31e69025e09a800080db123c03b402f839200ba00ac06d0029025603689fe812701b40a9404580da0112048c06d072d023e0368090811b01b439d408780da3ffa042c06d1d1d01fe0368bb280fb01b47e4407b80da17ba03bc06d0c3d016e376804a803f01b4377401b8032006c29f4001803e012c00080771a6e134c025800710f2220457e887e8003016c025800109a634dc42440019042012c03b8d3709a221ec00f8879009634dc2618869000235b4012400180da11dc00087371efa216a03bc84900b700ec00f805b0fde01dc0e78d1b104101de43f804b10f620840038b271101016e00f805b00961ea464d802480b71694440800f10410006000888108d601da000c003000200e4424882100b6003c442407780b62084442807712f63ff2033c067003901de000884880eb01b434c4051806a148a000c1c1000234dc26884d3003e199c284800300a2045c18e887909e236c2039c00313c101c60018a2e80df21ac630803880db18840254069955616e45534013867e3b0c00983691ffa419c14480cb09f201ba033c6330a5a408c5a98065897a3ff2021c1af0085015681f804a801f402400740478006204475b800310223d7c41440438d9e01a201ac63f0095005632d80650485002676d804a800f11ac0c1801500e23b6c7e584c3000e002200ac01508d615cc0bc80158b42188c00a8d21173900562d08015006a085c769860d030d00d60e58d1c802b00d41f3803507b616844a287f702be0c742f884470306191c23586230a82177c021855d0aaa340c30c853708c241ec00a8fc90376011c5aa800b12f6019a023c183006a134423584c30011005601a84d10b421fdc0af831d030611ac26180470013002400a40478b421fdc0af80430aba07242f8818308c241ec2238b55016a011c01a846b063a130c2d085f10b5e051c02a851e808f000c23586470a82177c03380391e6a25ec09e802480870f8401ac5a10be2111c2358d1d0d5a0b3c7e581c90c1a36d41eb8b5502063d3c01a80031a6e3f2c0508141011e13140a340358b421ab4167860d1b6a0f5c7508d1d043617c47e581031e9e28c42358b0b1a6e069c5d8844716aa060c023820d0c8e15042ef80f70086027c2ca8d4d1a92356401a8d5480cf365c6a985951cbd015657186d88087028c72d401da0ce3ff421f833f05aa0da41b58d1b1d86032c0b2806c8013168410080030c7e19c47e58f830c8e0074021846f030e14ac01c886f00e60c4c004401d9f96070c00180390b42080431f8671003a11bc039401d9f96130c31f85a100ce07242ae8b9d073e14ac79090210fde01543e94015802a3f2c038846b030e14ac2308003007220a43f2863f003a015604480550049007600190dd022e40e407d40158382000c23580711142007454289cb156e14c400a84771e32379c03e808914a500762d0801d1d820e7c2ae81c900cf000c68d8038803b01c400181c108d621ac00e8a0b130e2efc58b8b9d0a62183402a8ad9011211844838067198101ce0ff8139017901c62d080a4803b072400187051415003e00e800e80df0074575406d803a375a034c01d0d15018e11a8fc680bb05dc0bc81a480b7199c00f40218c423a3200fc021003e220202bc1cf058d007e44281c116de015c2d180010c7e3b6416784c3003d015e44281c116de015c5ed805b08d62fa4001846116d201742f885af142e018c0e481cf132237943bf4063910a17c42378a9b0b5e11ac0318adf00063cd450b406397a214bc44284891216018c5928f030a9e0614209814e80c705b47f9405d97d2000c50b82a3058226440e78ba50b7e2b7c244890a80b711ac5e88b9b098a3b041d0846116d1015e31f8ed9059e130c230801f90f6216c84b8868801311ac004860d0c7e36d470c8ac117a20e7c3c48b9a8013007c004405585ae015200fc003007221fc2358ed9003e21f443484770c7214c48118820801300245924021910a0084025c1c1000100b603c860480431d8431f86551092008401d887b10d2208423b863d0f5621fa010c003007218fc7e584c3000600b40128821066e3bdc3f785a9004100b686689fb0096014401681310f81014640487d280973c64434402d93d60222011c02307ce34da011cf81057a1072006c5a51f690006001800d0002008c1f58cdd017e345c03080f50059008e0118865001a000420a839f017e348a000c0010d3a223a011c8a7000600e4006800910aa008c4bc802505ae2df43fd8f35058a072402b83d48047229c4558023115e000457e888e804700340118003001a18942a3811d00720bcc07a8092804702fc0ee400d8006003445d80010095003600688a7000202240b980250006332c01c400d801a008c02d85d900c5008e0118003011a00341f58c8d01d20604000888f01ae147a011c89910ca000443a8939111d0036006805d1156014411588a700da002442a82c50b4a) (ReplayFast.packedGroup 6 0x29c26180390042008c78c80fd00de00d401987c68053000401084770006437431e80390f56011a011c0010042020c05a8d3c802b0004001801b007200542618097004a0b5c01180a300a618f423b802901263df479a849b0bfe1d440484029800600e402280511e6a07240e783710121008e00c801b002a025c01280030072130c053803510b201a441140198002000c00d8039002a130c0538873111a022c41584771a7a145c00c8863012e00947be8897002e016200cc08b014e20ac0018039008a007c03240158036130c0538015010a146444640158036130c0538015136a020a00ac001000600e400a80a70032208c7af806f008a007c3f88553004900860008022802b005400c80010006029c01c886b08f2006c26184df1112208c31d82d50bfe346c3a890208033137400d4017940e27aa00ac01b0986005405389b5000221ac23c8f7d10b9005605389b5110d000601580210002029c01f8529002e05e400a40178056000401f852900060182000c03b00d602fc25583ad095a374400d80010042005c05c8037005a010200bc06b017e12ac1d684ad1ba2006c02d806d000200840738029002e0c5c23982ab0166006200bc0bf00d6374425680e70002008424482ab016e005c02f8080802f008403f865f037a332403d82228003000400b802100f2197c018809500ba000c0d5840880bb01ac5d884b0800300c4010800100ba144203cc097004101ae30780bf015901960128059813a1fe2010c05d004100ee05f83e3007500860058020805702fc0154021813e02fc07780bf015a183c25583d70042026a01dc03b0955012649480488097012c2dd88288097012c2dd81be8097016402585bb0b7216bc03590ed00a1012e85d85bb00b2029402c85b90b76012a02cc2d50c66247c2b48b5300ca17fa025c00700d500ae01584ad0077183c056402b81ba0162006c617005600345b540279046247440f4015802a025a00cc027003200ec03e807908ce16b2003c0070095004600887da806f004401b40b58022160202cc01100b1002e008800a816700444ee40b19242012a057c4d3009502b6167804a8157190402540a980222caa052c011166d028e008884681430044583409f80220d6a04cc0110345024e008884481230044426408f80221f32045c01110a5020e008884a80ef004442840718022215a035c011168d0156008884e80a7004440d405180221fa201fc4cf009500f6356804a8047008c3e8403b85ce08fc1994031817202bc05d84450105008e01180310022211c43590bd103d00c6008804b004621dc423803d10d5008e02590cf00462a1c0018a0d05aa321417740238022012c4238023000e00ec40f806710d9008e001803910e6207c008800f108d0046025831d00a200fc008803b00461f543a588228047014402a8023007611dc018882f11460b5403840318096014402a80111a6e130c001807700620c3478c4031a09a00c2028c03100ee00fc02a802310d621bc8268876806300c403b805110e500c60258d3707ce00c2028c03f0022000c03b85171a7a2232011cf83009500460258edb0096008c0088ed500a1004600880510336022a008c04b004601440cd803b08ee014c01282d700d600446b680719f2a22a2008c7f111220044445406b809601440cd8d37098620bc086882280a7012c7c080510336009444488271ada228a028c381057a012c047809700ee014475a80d901220524001836500a606840388d4f1bb636fc063806b19da1dba047c37b07020a44047409180960dec1c0829101b2007c047c04b1f063cca045c04b00ee34dc261886b021a21da018c04b207e00c2042c4ed1119020e667801680ef012c2688d3680e71f940e7882480e313dc276889080db028402540138026021a034c51900d2179c275844906d101a628f83671cc9018e27b846880bf0b7c88182aa80930a940244015802a14a2024c2a71ced00560da80148083039c155403f81b2012a015cf1301050086010804b07c21ab2010c04b00421294001809901ea0122010c02b105600841f18031863a1752010c0211046001476c8629006220bc40d87cb09e2327a018c005091220bc0058f868057008401584d10062161c7e58a99156600fc571403189a23f2c01585df00420eec5518a97155601a4571402b80420f5c1cf805b07c20eec7e5802b0b0e00c45c28003146e309c20a8f5f07e203d405184ac80633f2c2ef8d3700b60c5c5828361006216cc59f833f1ffa13ac1fb81408063161c8338d3715c62caa015cfcb1a6e00ac0188b29167a413459a40319f9600c400e8c1480633f2c804889a805701cc00180712012289a010c021009600ac8678003006100ae025896f0e5900861dd846b104e20942c3882a802f028c04f401589ae144a000c13b0001004e32e8000801b0e6c0484009867e004c1b54005800a00d44848b1d06ae056a002c04b0042017c025863f0cb6000c00b8007001a017401580150012088c020800503b500ae049802b02360ba429f806c80bf012c31f83e7059d01763b0804a80373f2c025400d809618fc32a804b0c7e0b3c1f380170096001c31f800d00be017415c86db0b6a006c0318223024e2c72031c65b09c6023a00dc1330006196c00c801b05d2138c03b405f809618fc001800d00ba0b3c003812d07ce)) (q (ReplayFast.packedGroup 5 0x119404385c7001900ce03380268057005c01c800f003a00aa000c001009900c6000886a805f0004437402b800229f2014c0011311009e0008946804b00045dd4023800221b200cc001148d005e00484610002024400b80a3001e006401180a1127202a2011c00101461c9c01e40198002024405183a10125005e0078028802b0014004400f802e00542968039001e006423b84c518ca0024002846b112100660008009002a003c002803910ee00042968018802f000400a852d001e00240028039002e21dc00ccd1b18ca073c23f80130fd9005e00484770a5a319423b800509360e842308866802b003c0048005000e226c048804b20cd003e0078001103d003e004846b0012002c48e8822801700144174007800e0026001801500160024000887708ee00e441782d511523e5405888a28013000c00b8019001200e401185b3125a003c3f24023801e20a2004c1830011002e0058019802a22b400b8003007220ac19f88a51e6e0072005c001002a000c004801700160064126874710ee00e42a0882f13d634e416a839f114622a48508d0f1f2a03fc07c847b0086346a00cc039105e00043fe8877013a1d2c01280890fc1002e00b8015000600e400c800f0fca208c77b87c3001602243e54019800600e400b80190b66003c57188228033002469c889d1116012c57140178012005400c85a900fa01c4029800b1a7218dc00b80548033000c00a8071001200e4029800100a2028c3a5808f00ee3e34012865f0c06025c81880928013000c01c80230122002402881cf1a36014a004c0090032000c01c8027004a00bc79a40238046002400c8015000600e401580250016075a015c023004f01d40044023804600540018039004e00940158031113642ec4174031801e01cc024402b8fe61ff403387e4804f00e479a8073001e02743fe40098046006400a8003007200ac01380310012003c41240098a2a0524019881d0e5e0b5400440338002003c40f826b0162209a018c00110ee20bc44d802d8c7a11dc3d588a8804f0054013889b1122000443b893910cd009e00080030072008c015800f004d00ae00080a30122024c1d0802b0f3e020a015c001014609ac014c0b100a9008e00a8003007222b4415889700ce022a00cc003004600640008021007203f408b80291ebe2092014c02101fa428c22f8099187a3d7c2a48053104606146ce40238fba00543f0808f000600e400787ca803300840018039002a006404787cb0fc2003c3ee4019800600e485180fd1e32124c7af8825092a207200bc04b0cd90056000801b0986000c00c801500423c6423b80291fa2005c00080030036) (q (ReplayFast.packedGroup 3 0x4444891d005d000600780030072006400a80250036000478c401b801200e400c801b002a007c2358c02803f00540128515004e26bc0e780571e6a0e8457c801f1709009e28a801300c6146200dc007002a305200cc01b001211ac00c401b8986006a00cc4c3007a00942628c028023001c00c80af0012000c01c8005003a221c0088948803b0024002801d123a00b4417401d80120014057889100ce208a00cc0070006005a007c003001d003600480ab015a130c01c8017001e00ac006803100661d9c013801d039e3cd400c4033996e004a013c039001e0074013400d815602b42618009011a027c027803321da) (ReplayFast.packedGroup 2 0x3800100120014001800b001e0034010400b8022002c004400f800e003c0008003002e00e400e803c8023002400288a90c7a000c01c82d5001e002400287ab0f2611fc23b80130051003e0038001007a00440114001800211ac0044001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31745 : (runProg 6 (evenMask 217) (s31745,get4 s31745 0) p31745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31745 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4785 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5375,Z943,Z943⟩,⟨Z1899,Z5845,Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,(R (R Z4880 u12 12) u76 76),Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z6100,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R Z461 u12 12),Z5016,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1338,Z5586,Z1338,Z1338⟩,⟨Z2435,Z6484,Z2435,Z2435⟩,Z3644⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),Z5744,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),Z6942,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5400,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),Z5862,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7657,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4896 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1177,(R Z5493 u91 91),Z1177,Z1177⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6166,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨(R u43 Z512 43),(R Z5047 u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1447,(R Z5628 u117 117),Z1447,Z1447⟩,⟨(R u104 Z2485 104),Z6576,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3868⟩,⟨⟨(R Z806 u76 76),(R Z5299 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,Z5769,Z1729,Z1729⟩,⟨(R u126 Z2809 126),Z7084,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4622⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4824 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z5416,Z1060,Z1060⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5972,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3046 121),(R (R Z7766 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5511,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6304,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3469⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5205,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1566,Z5644,Z1566,Z1566⟩,⟨Z2560,Z6727,Z2560,Z2560⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5319 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5785 u117 117),Z1755,Z1755⟩,⟨Z2840,(R (R Z7255 u28 28) u116 116),Z2840,Z2840⟩,Z4698⟩⟩,⟨⟨⟨Z141,(R (R (R Z4855 u12 12) u76 76) u117 117),Z141,Z141⟩,⟨Z1105,(R (R Z5439 u91 91) u117 117),Z1105,Z1105⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6034,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u126 Z3197 126),Z7795,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4965 u91 91),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5565,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),Z6400,(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),Z5237,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u91 91),Z5716,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2619,Z6886,Z2619,Z2619⟩,Z4282⟩,⟨⟨Z899,Z5346,Z899,Z899⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5829,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2885,Z7487,Z2885,Z2885⟩,(R (R Z4750 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4791 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z969 u91 91),Z5379,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5849 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),Z7612,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R (R Z4884 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5481 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨Z476,Z5020,Z476,Z476⟩,⟨Z1353,Z5606,Z1353,Z1353⟩,⟨(R Z2448 u107 107),Z6500,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3663⟩,⟨⟨(R Z779 u12 12),Z5276,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6978,Z2668,Z2668⟩,Z4546⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5404 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1962 104),Z5866,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3018,Z7701,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R Z5497 u91 91),Z1202,Z1202⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,Z3384⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5052 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5632,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6600,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5303 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1738 u36 36),Z5773,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2816 126),Z7112,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4830 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5423 u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),Z5984,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3079,Z7773,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z340 7),Z4942,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z5517 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2248 43),Z6324,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3488⟩,⟨⟨Z652,(R Z5214 u91 91),Z652,Z652⟩,⟨Z1579,(R Z5648 u117 117),Z1579,Z1579⟩,⟨Z2576,Z6789,Z2576,Z2576⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5324 u91 91),Z864,Z864⟩,⟨Z1763,Z5817,Z1763,Z1763⟩,⟨Z2858,Z7262,Z2858,Z2858⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4860 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1118,(R Z5454 u91 91),Z1118,Z1118⟩,⟨(R u104 Z2072 104),Z6050,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3231,(R Z7821 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4978,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z5572,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2342 u110 110),(R Z6412 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3548⟩,⟨⟨(R u7 Z723 7),Z5245,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5730,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,Z6890,Z2626,Z2626⟩,(R Z4338 u91 91)⟩,⟨⟨(R u84 Z904 84),Z5350,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5833 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7522 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),Z5391,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,(R Z5853 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z7627,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4888 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1163 71),(R Z5485 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,Z3351⟩,⟨⟨Z486,Z5039,Z486,Z486⟩,⟨(R (R Z1363 u28 28) u155 155),Z5612,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2452 u107 107),Z6524,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3795⟩,⟨⟨Z787,Z5290,Z787,Z787⟩,⟨(R u65 Z1695 65),Z5761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7001,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4561⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4813 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5408 u117 117),Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R Z5870 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4921,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R Z5501 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2187 u110 110),Z6200,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390⟩,⟨⟨(R u77 Z631 77),(R Z5193 u91 91),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u77 Z1490 77),Z5636,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u57 Z2518 57),(R Z6648 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u1 Z821 1),(R Z5307 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨Z2826,(R Z7134 u28 28),Z2826,Z2826⟩,Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5428 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5996,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7779,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z363 71),Z4949,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5545,Z1232,Z1232⟩,⟨(R u100 Z2282 100),Z6348,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3498⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R Z5218 u91 91) u117 117),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1588,Z5652,Z1588,Z1588⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6852,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4211⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨(R u100 Z1794 100),Z5821,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2869,Z7287,Z2869,Z2869⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5460 u91 91) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2076 104),(R Z6064 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7850,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4989,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5576,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2407 43),Z6440,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3610⟩,⟨⟨(R u71 Z739 71),Z5263,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5735,Z1637,Z1637⟩,⟨Z2655,Z6894,Z2655,Z2655⟩,Z4379⟩,⟨⟨Z908,Z5366,Z908,Z908⟩,⟨Z1879,Z5837,Z1879,Z1879⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7568 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),Z5396,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5858 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7648 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4892 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5489 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,Z3357⟩,⟨⟨(R Z490 u76 76),(R Z5043 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1433,Z5616,Z1433,Z1433⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6544 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3824⟩,⟨⟨Z799,Z5295,Z799,Z799⟩,⟨(R u65 Z1703 65),Z5765,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7072 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4820 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5412 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5958,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7753 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R (R Z5505 u91 91) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2196 43),(R Z6228 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3422⟩,⟨⟨(R u77 Z638 77),Z5201,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1557,Z5640,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5311,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),Z5781,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2830,Z7224,Z2830,Z2830⟩,Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4849 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5433 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),Z6020,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7791,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4961 u91 91),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1245 57),Z5549,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6368,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R u77 Z683 77),Z5227,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R Z1600 u91 91),Z5712,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2610 u116 116),Z6870,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4231⟩,⟨⟨(R u84 Z892 84),Z5341,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1846 100),Z5825,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2875 u117 117),(R Z7413 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,(R (R Z4876 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1132 7),(R Z5465 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3259 u128 128)⟩,⟨⟨Z450,Z5010,Z450,Z450⟩,⟨Z1322,Z5580,Z1322,Z1322⟩,⟨(R u43 Z2418 43),(R Z6456 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3633⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5267,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5739 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2659,(R Z6899 u116 116),Z2659,Z2659⟩,Z4447⟩,⟨⟨Z917,Z5370,Z917,Z917⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z7589 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4786 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),Z5376,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,Z5846,Z1902,Z1902⟩,⟨(R u121 Z2950 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z272,(R (R Z4881 u12 12) u76 76),Z272,Z272⟩,⟨(R u7 Z1143 7),(R Z5470 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z6104,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨(R Z462 u12 12),(R Z5017 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1339 u94 94),Z5598,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2437,(R Z6488 u116 116),Z2437,Z2437⟩,Z3645⟩,⟨⟨Z761,(R Z5273 u117 117),Z761,Z761⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨(R Z2664 u116 116),Z6955,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5401,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1956,(R Z5863 u117 117),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7659,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4897 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5494 u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6168,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R Z514 u12 12),Z5048,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5629,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2487,Z6580,Z2487,Z2487⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z5300,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1734 u36 36),(R Z5770 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2812 126),Z7089,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4626⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4825 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u69 69),(R Z5418 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5976,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3055 121),(R Z7767 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4936,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5513,Z1222,Z1222⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,Z3470⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5206,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1571,Z5645,Z1571,Z1571⟩,⟨Z2563,(R Z6738 u28 28),Z2563,Z2563⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5320 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨Z2848,(R Z7256 u28 28),Z2848,Z2848⟩,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4856 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1106,(R Z5440 u91 91),Z1106,Z1106⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6036,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u126 Z3204 126),(R Z7796 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4973,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5566,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u77 Z2334 77),Z6404,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3545⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u91 91),Z5725,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,Z4290⟩,⟨⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5830,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7491 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4792 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5850,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),Z7615,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R (R (R Z4885 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5482 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨Z483,Z5034,Z483,Z483⟩,⟨Z1355,Z5609,Z1355,Z1355⟩,⟨(R Z2449 u107 107),Z6504,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3665⟩,⟨⟨(R Z780 u12 12),Z5285,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5749 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6988,Z2671,Z2671⟩,Z4550⟩⟩,⟨⟨⟨Z35,(R (R (R Z4810 u12 12) u76 76) u91 91),Z35,Z35⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨(R u104 Z1963 104),Z5867,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3019 57),(R Z7728 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4901 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R Z5498 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u110 110),Z6188,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3385⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5053 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1484,Z5633,Z1484,Z1484⟩,⟨Z2507,Z6620,Z2507,Z2507⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z811,Z5304,Z811,Z811⟩,⟨(R u100 Z1739 100),Z5774,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2818 126),Z7122,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4831 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5424 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z5988,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7775,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),Z4946,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),Z5519,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,Z3489⟩,⟨⟨Z663,(R Z5215 u91 91),Z663,Z663⟩,⟨Z1581,(R Z5649 u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6808 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4062 u91 91)⟩,⟨⟨Z869,(R Z5325 u91 91),Z869,Z869⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨Z2859,(R Z7263 u116 116),Z2859,Z2859⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4861 u12 12) u76 76),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1121,(R Z5457 u91 91),Z1121,Z1121⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6052,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7822,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z422 65),Z4981,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5573 u117 117),Z1288,Z1288⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u7 Z725 7),Z5246,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5731,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩,(R Z4350 u91 91)⟩,⟨⟨(R u84 Z905 84),Z5351,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R Z5834 u117 117),Z1871,Z1871⟩,⟨(R u104 Z2907 104),Z7531,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4796 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),Z5392,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z7628 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4889 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1165 71),(R Z5486 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,(R Z6132 u28 28),Z2138,Z2138⟩,Z3352⟩,⟨⟨(R Z487 u76 76),Z5040,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5613 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2453 u107 107),(R Z6528 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3799⟩,⟨⟨Z788,Z5291,Z788,Z788⟩,⟨(R u65 Z1698 65),Z5762,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7002,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4816 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5409,Z1038,Z1038⟩,⟨Z1977,(R Z5871 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z7740 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4922 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5502 u91 91),Z1210,Z1210⟩,⟨(R Z2188 u110 110),Z6208,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3412⟩,⟨⟨(R u77 Z632 77),Z5197,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R Z1495 u94 94),Z5637,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2524 57),Z6652,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5308 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5778,Z1744,Z1744⟩,⟨Z2827,(R (R Z7135 u28 28) u116 116),Z2827,Z2827⟩,(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4835 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5429 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7780 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4955 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,Z5546,Z1235,Z1235⟩,⟨(R u100 Z2285 100),Z6356,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3500⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5219 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1589,Z5709,Z1589,Z1589⟩,⟨Z2605,Z6853,Z2605,Z2605⟩,Z4221⟩,⟨⟨(R Z885 u20 20),Z5335,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1797 100),Z5822,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2872 u117 117),(R Z7288 u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4865 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5461 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2080 104),Z6066,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3256,(R Z7851 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5006,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5577 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2409,(R Z6444 u116 116),Z2409,Z2409⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R Z5264 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5736,Z1638,Z1638⟩,⟨Z2656,Z6895,Z2656,Z2656⟩,Z4399⟩,⟨⟨Z909,Z5367,Z909,Z909⟩,⟨Z1883,Z5838,Z1883,Z1883⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),Z5397,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5859 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z7652,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4893 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z5490 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6142,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨Z491,Z5044,Z491,Z491⟩,⟨(R u84 Z1435 84),Z5625,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6548 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3825⟩,⟨⟨Z800,Z5296,Z800,Z800⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7078,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4579⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4821 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1050,(R Z5413 u117 117),Z1050,Z1050⟩,⟨(R u7 Z1995 7),Z5960,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7763 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4932,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R Z5506 u91 91),Z1217,Z1217⟩,⟨(R u43 Z2198 43),Z6232,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3425⟩,⟨⟨(R u77 Z641 77),Z5202,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1558,Z5641,Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R Z6704 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5312,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),Z5782,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2836,(R Z7248 u28 28),Z2836,Z2836⟩,Z4690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4851 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5435 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6028,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7792 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4962 u91 91) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5550,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6376,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z689,(R Z5231 u117 117),Z689,Z689⟩,⟨(R Z1601 u91 91),(R Z5713 u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2611,Z6878,Z2611,Z2611⟩,(R Z4239 u117 117)⟩,⟨⟨(R u84 Z894 84),Z5342,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5826,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2876,(R Z7450 u28 28),Z2876,Z2876⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z4877 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5466 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z6080,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3260 u128 128)⟩,⟨⟨Z457,Z5011,Z457,Z457⟩,⟨Z1328,(R Z5582 u117 117),Z1328,Z1328⟩,⟨Z2429,Z6460,Z2429,Z2429⟩,Z3635⟩,⟨⟨(R u71 Z748 71),Z5269,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5740,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),Z6900,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4453 u117 117)⟩,⟨⟨(R Z938 u20 20),Z5371,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z5842,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z7590 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4788 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),Z5377,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R Z5847 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2951 121),(R Z7596 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R (R Z4882 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5471 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6110,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨Z472,Z5018,Z472,Z472⟩,⟨(R Z1340 u94 94),Z5601,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2441,Z6492,Z2441,Z2441⟩,Z3649⟩,⟨⟨Z774,Z5274,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5746,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5402,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,(R Z5864 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7688 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R (R Z5495 u91 91) u117 117),Z1197,Z1197⟩,⟨Z2164,Z6176,Z2164,Z2164⟩,Z3378⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5050,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5630,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),Z6592,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z808,Z5301,Z808,Z808⟩,⟨(R Z1735 u36 36),Z5771,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7097 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4827 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5420 u91 91),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5978,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z7768 u28 28) u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4937 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5514,Z1223,Z1223⟩,⟨(R u43 Z2243 43),(R Z6312 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3471⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5211 u91 91),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1574,Z5646,Z1574,Z1574⟩,⟨Z2564,Z6757,Z2564,Z2564⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5321 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5787,Z1757,Z1757⟩,⟨Z2856,Z7258,Z2856,Z2856⟩,(R Z4718 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4857 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1108,(R Z5441 u91 91),Z1108,Z1108⟩,⟨(R u104 Z2070 104),Z6044,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7812,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4975 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5568 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u77 Z2336 77),Z6408,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3546⟩,⟨⟨(R u7 Z714 7),Z5240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5727,Z1606,Z1606⟩,⟨Z2621,Z6888,Z2621,Z2621⟩,(R Z4298 u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z5348 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1859 100),Z5831,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7508,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4793 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5381,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5851,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),(R Z7621 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4886 u12 12) u76 76),Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5483 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨Z484,Z5036,Z484,Z484⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨(R Z2450 u107 107),Z6508,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3670⟩,⟨⟨Z782,(R Z5288 u117 117),Z782,Z782⟩,⟨(R u65 Z1692 65),Z5750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6992 u28 28),Z2677,Z2677⟩,Z4551⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5406,Z1025,Z1025⟩,⟨(R u104 Z1966 104),Z5868,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3020 57),(R Z7734 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4902 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R (R Z5499 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2185 u110 110),Z6192,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3386⟩,⟨⟨(R u77 Z628 77),Z5054,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u77 Z1485 77),(R Z5634 u117 117),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 Z2509 57),Z6632,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R Z5775 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2821 u117 117),(R Z7129 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4832 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5425 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z5992 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7776,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z361 71),Z4947,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z5520,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2279 100),Z6340,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3491⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z5216 u91 91),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1582,Z5650,Z1582,Z1582⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6835,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4098⟩,⟨⟨Z881,Z5330,Z881,Z881⟩,⟨(R Z1788 u36 36),(R Z5819 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,Z7275,Z2860,Z2860⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4862 u12 12) u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1123 u94 94),(R Z5458 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6056,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7829,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4985,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5574,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2402 43),Z6424,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3606⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5261,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5732,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2651,Z6892,Z2651,Z2651⟩,(R Z4367 u91 91)⟩,⟨⟨(R u84 Z906 84),Z5363,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,Z5835,Z1874,Z1874⟩,⟨(R u104 Z2914 104),Z7535,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4797 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),Z5394,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5856,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),Z7639,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1167 71),(R Z5487 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,Z6134,Z2140,Z2140⟩,Z3353⟩,⟨⟨(R Z488 u76 76),Z5041,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5614,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,Z3800⟩,⟨⟨Z794,Z5292,Z794,Z794⟩,⟨(R u65 Z1700 65),Z5763,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7005,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4818 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5410,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5872,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7751 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4926,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R Z5503 u91 91) u117 117),Z1212,Z1212⟩,⟨(R u43 Z2190 43),Z6212,(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3413⟩,⟨⟨(R u77 Z635 77),Z5198,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5309 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z5779 u117 117),Z1746,Z1746⟩,⟨Z2828,Z7199,Z2828,Z2828⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4836 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5430 u91 91),Z1088,Z1088⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6008,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7781,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4956 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5547 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6360,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3501⟩,⟨⟨(R u77 Z679 77),(R Z5220 u91 91),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1594,Z5710,Z1594,Z1594⟩,⟨(R Z2607 u116 116),Z6865,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4225⟩,⟨⟨(R Z887 u20 20),(R Z5336 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),Z5823,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2873 u117 117),Z7289,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5462 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3257,(R Z7852 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z440,Z5007,Z440,Z440⟩,⟨Z1316,Z5578,Z1316,Z1316⟩,⟨Z2411,Z6448,Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5265,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1640,Z5737,Z1640,Z1640⟩,⟨Z2657,Z6897,Z2657,Z2657⟩,Z4427⟩,⟨⟨Z910,Z5368,Z910,Z910⟩,⟨Z1885,(R Z5839 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2940 57),Z7587,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),Z5398,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z5860,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z7653,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5491 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6148,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨(R Z492 u76 76),Z5045,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1438 84),Z5626,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6560 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3854⟩,⟨⟨Z804,Z5297,Z804,Z804⟩,⟨Z1706,Z5767,Z1706,Z1706⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7080 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z5414 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7764 u28 28) u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4933 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1219 84),(R Z5507 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2202 43),Z6296,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3427⟩,⟨⟨(R u77 Z644 77),Z5203,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1559,Z5642,Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5316 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R Z5783 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2838,(R Z7253 u28 28),Z2838,Z2838⟩,Z4691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4852 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5436 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6030,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7793,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4963 u91 91),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1254 57),(R Z5562 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6380,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5233,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1602 u91 91),Z5714,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2612 u116 116),(R Z6879 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4245⟩,⟨⟨Z895,Z5344,Z895,Z895⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5827,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2877 u117 117),Z7457,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R Z4878 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5467 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z6092,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3261 u128 128)⟩,⟨⟨Z459,Z5014,Z459,Z459⟩,⟨(R Z1336 u94 94),(R Z5583 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2430,Z6468,Z2430,Z2430⟩,Z3641⟩,⟨⟨(R u71 Z749 71),Z5270,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5741,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),Z6904,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4467⟩,⟨⟨(R Z940 u20 20),Z5372,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5843 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4783 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4789 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R Z5378 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1919 u69 69),(R Z5848 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2952 121),Z7601,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R (R Z4883 u12 12) u76 76),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5472 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨Z473,Z5019,Z473,Z473⟩,⟨Z1352,Z5603,Z1352,Z1352⟩,⟨Z2443,(R Z6496 u28 28),Z2443,Z2443⟩,Z3661⟩,⟨⟨Z778,Z5275,Z778,Z778⟩,⟨(R u1 Z1666 1),(R Z5747 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z6967,Z2667,Z2667⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5403,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,(R Z5865 u117 117),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,(R Z5496 u91 91),Z1198,Z1198⟩,⟨Z2166,Z6180,Z2166,Z2166⟩,Z3382⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5051 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5631,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2498 104),(R Z6596 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z5302,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1736 u36 36),Z5772,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2815 126),Z7107,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4828 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5421 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5980,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3071,Z7772,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),Z4941,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5515,Z1224,Z1224⟩,⟨(R u43 Z2245 43),Z6316,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3472⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5212 u91 91),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1577,(R Z5647 u117 117),Z1577,Z1577⟩,⟨Z2570,Z6761,Z2570,Z2570⟩,(R (R Z4045 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z5323 u91 91) u117 117),Z859,Z859⟩,⟨Z1758,Z5788,Z1758,Z1758⟩,⟨Z2857,Z7261,Z2857,Z2857⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4858 u12 12) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1114,(R Z5442 u91 91),Z1114,Z1114⟩,⟨(R u104 Z2071 104),Z6048,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3211,Z7814,Z3211,Z3211⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4976,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1280 121),Z5571,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2339 77),(R Z6410 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R Z5243 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5728 u117 117),Z1614,Z1614⟩,⟨Z2623,Z6889,Z2623,Z2623⟩,(R Z4319 u91 91)⟩,⟨⟨(R u84 Z903 84),Z5349,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5832 u117 117),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7518,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4794 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5390,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5852,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2956 121),Z7622,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4887 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1161 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),Z6128,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3327⟩,⟨⟨Z485,(R Z5038 u117 117),Z485,Z485⟩,⟨Z1360,Z5611,Z1360,Z1360⟩,⟨Z2451,Z6512,Z2451,Z2451⟩,Z3756⟩,⟨⟨(R Z783 u12 12),Z5289,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6997 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4558⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z5407,Z1027,Z1027⟩,⟨Z1969,(R Z5869 u117 117),Z1969,Z1969⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7737 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4903 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R Z5500 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2186,(R Z6196 u28 28),Z2186,Z2186⟩,Z3388⟩,⟨⟨(R u77 Z629 77),Z5056,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u77 Z1487 77),Z5635,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 Z2512 57),Z6644,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4005 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5306,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z5776,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩,Z4669⟩⟩,⟨⟨⟨Z88,(R (R Z4833 u12 12) u76 76),Z88,Z88⟩,⟨Z1077,(R (R Z5427 u91 91) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5994,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7778,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4948 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5540,Z1228,Z1228⟩,⟨Z2280,(R Z6344 u116 116),Z2280,Z2280⟩,Z3495⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5217 u91 91),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1583,Z5651,Z1583,Z1583⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6845 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4106 u117 117)⟩,⟨⟨Z882,Z5333,Z882,Z882⟩,⟨(R u100 Z1792 100),Z5820,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2868,Z7277,Z2868,Z2868⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4863 u12 12) u76 76),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1124 u94 94),(R Z5459 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6060,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7842 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4987 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5575,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2404,Z6428,Z2404,Z2404⟩,Z3609⟩,⟨⟨(R u71 Z736 71),Z5262,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5734 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6893,Z2652,Z2652⟩,Z4371⟩,⟨⟨Z907,Z5365,Z907,Z907⟩,⟨Z1877,Z5836,Z1877,Z1877⟩,⟨(R u104 Z2920 104),Z7538,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4798 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z5395,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5857 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z7643 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4891 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5488 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,Z3355⟩,⟨⟨(R Z489 u76 76),Z5042,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1431 84),Z5615,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,(R Z6536 u28 28),Z2461,Z2461⟩,Z3823⟩,⟨⟨Z798,(R Z5294 u117 117),Z798,Z798⟩,⟨(R u65 Z1701 65),(R Z5764 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7006,Z2735,Z2735⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4819 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5411,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R (R Z7752 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2194 43),Z6224,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3415⟩,⟨⟨(R u77 Z637 77),Z5200,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1554,(R Z5639 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z6668 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),Z5780,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2829,(R Z7217 u28 28),Z2829,Z2829⟩,Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4837 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5432 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2058 104),Z6016,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3120 u128 128),Z7783,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4960 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6364 u28 28),Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u77 Z680 77),(R Z5221 u91 91),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1595,Z5711,Z1595,Z1595⟩,⟨(R Z2608 u116 116),Z6866,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4227⟩,⟨⟨(R u84 Z891 84),Z5337,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5824 u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2874 u117 117),(R Z7290 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4867 u12 12) u76 76),Z247,Z247⟩,⟨Z1129,(R Z5463 u91 91),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6072,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R Z3258 u128 128)⟩,⟨⟨Z446,(R Z5008 u117 117),Z446,Z446⟩,⟨Z1317,Z5579,Z1317,Z1317⟩,⟨(R u43 Z2413 43),Z6452,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3632⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5266,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1649,Z5738,Z1649,Z1649⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,Z4437⟩,⟨⟨Z915,(R Z5369 u117 117),Z915,Z915⟩,⟨Z1888,Z5840,Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5399 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),Z5861,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2964 121),Z7656,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4895 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5492 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6158,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3373⟩,⟨⟨(R u43 Z509 43),Z5046,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5627,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6568 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3866⟩,⟨⟨(R Z805 u76 76),Z5298,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1712,Z5768,Z1712,Z1712⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7083,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4586⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4823 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z5415,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z7765 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,Z4934,Z334,Z334⟩,⟨(R u84 Z1220 84),(R Z5508 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2207 43),Z6300,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3428⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5204 u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1560,(R Z5643 u117 117),Z1560,Z1560⟩,⟨(R Z2556 u117 117),Z6713,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5317 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R Z5784 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2839,(R Z7254 u28 28),Z2839,Z2839⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4853 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5437 u91 91),Z1103,Z1103⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6032,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4964 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1268 121),Z5564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6392,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3519⟩,⟨⟨Z705,Z5234,Z705,Z705⟩,⟨Z1603,Z5715,Z1603,Z1603⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,Z4249⟩,⟨⟨Z897,Z5345,Z897,Z897⟩,⟨(R u100 Z1853 100),(R Z5828 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2878,(R Z7484 u116 116),Z2878,Z2878⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4879 u12 12) u76 76) u117 117),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5468 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6096 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3263⟩,⟨⟨Z460,Z5015,Z460,Z460⟩,⟨(R Z1337 u94 94),Z5584,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2431,Z6472,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u71 Z751 71),Z5271,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u128 128),Z5742,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2662 u116 116),Z6913,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4526⟩,⟨⟨(R Z942 u20 20),Z5374,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,Z5844,Z1898,Z1898⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7593 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R (R Z4784 u12 12) u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31745 ok31745)
