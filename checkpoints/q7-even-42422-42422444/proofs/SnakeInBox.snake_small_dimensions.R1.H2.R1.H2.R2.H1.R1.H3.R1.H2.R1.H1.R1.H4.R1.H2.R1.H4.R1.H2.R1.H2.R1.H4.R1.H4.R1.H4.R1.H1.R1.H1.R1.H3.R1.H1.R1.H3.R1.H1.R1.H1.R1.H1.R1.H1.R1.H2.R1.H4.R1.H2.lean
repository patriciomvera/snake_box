import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s27281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548355612) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1103486372243030036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336164282380) (lf 999906875724562464) (lf 42336164282380) (lf 42336164282380)) (lf 2039929)) (node (node (lf 614411) (lf 9150539918246993887276) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 134704670769240) (lf 95119232770189) (lf 95119232770189)) (lf 14967054487) (lf 3211553)) (node (node (lf 12013756563) (lf 1117004865827602486) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 972878683709308936) (lf 1466531) (lf 1466531)) (lf 7181475939) (lf 918833285130780683)) (node (node (lf 972878684850667668) (lf 1026932872340865100) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15235342531) (lf 101165002719252) (lf 15235342531) (lf 15235342531)) (lf 15906676909) (lf 8412526029114077249560))) (node (node (node (lf 1335431) (lf 8412670146501176623132) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 134703462531104) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 828755801064947750) (lf 7449731143) (lf 7449731143)) (lf 7919747166)) (node (node (lf 918828892453732493) (lf 1080962874132054068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154468903) (lf 8191020976244990836744) (lf 3154468903) (lf 3154468903)) (lf 66526426865737) (lf 3178801)) (node (node (lf 117108525670547) (lf 954868679756546112) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 8781623031379431981064) (lf 34638307581975) (lf 34638307581975)) (lf 130307497435301) (lf 125353386082376)) (node (node (lf 18143888236557) (lf 1026940568922259546) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 891795194289324054) (lf 125907840311491) (lf 125907840311491)) (lf 131957436235950) (lf 1026904284635660312))) (node (node (node (lf 4630814725) (lf 9150666010240467468316) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 134701315325990) (lf 11208532105) (lf 11208532105)) (node (lf 1679505) (lf 882802290967740464) (lf 1679505) (lf 1679505)) (lf 3178761)) (node (node (lf 1695879) (lf 8486421107193269551156) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 6272586614173472079880) (lf 1450033) (lf 1450033)) (lf 16711884953) (lf 3195211)) (node (node (lf 7822230220957885309060) (lf 1026932871938015304) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819194011) (lf 8191020978444014092300) (lf 12819194011) (lf 12819194011)) (lf 135805726941383) (lf 1035953267681312868)) (node (node (lf 2080595991) (lf 1103463281693196296) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 7305793441184017317910) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 974947) (lf 9150566928849641881624))) (node (node (node (lf 1122439) (lf 7822284272944942678060) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616842) (lf 134706147819630) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933972369477) (lf 7969885260326791331908) (lf 48933972369477) (lf 48933972369477)) (lf 3326223)) (node (node (lf 1187977) (lf 1080962874132480052) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 738665112659066888) (lf 16174686381) (lf 16174686381)) (lf 6376087631) (lf 3219847)) (node (node (lf 48929945346057) (lf 125351439925320) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362469408) (lf 7453376395475658784780) (lf 4362469408) (lf 4362469408)) (lf 66528037642341) (lf 7822122132363240767512)) (node (node (lf 10625612834976808796176) (lf 134699569905676) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 891802890870751264) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 8855211860285916020764)))) (node (node (node (node (lf 155659) (lf 9150449837458353291292) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 134700107366420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980237) (lf 111057654333472) (lf 13758980237) (lf 13758980237)) (lf 8121139288)) (node (node (lf 80999653353768227677749252) (lf 1026915280154820652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 5460866824533992112136) (lf 130304007577741) (lf 130304007577741)) (lf 14161600663) (lf 3195173)) (node (node (lf 29139004465171) (lf 1080980466318344246) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179428) (lf 7305793433487435923464) (lf 3557179428) (lf 3557179428)) (lf 15369789635) (lf 1116991672695062580)) (node (node (lf 10404098780955983101962) (lf 1117004865827848268) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1613893) (lf 882786897804951572) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 9150395792063801491480))) (node (node (node (lf 1597603) (lf 9150539909450900865052) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 16442523680) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 882806693175001126) (lf 1827023) (lf 1827023)) (lf 2105593)) (node (node (lf 647185) (lf 8412580087702768582708) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 6051207670890045292552) (lf 7449468967) (lf 7449468967)) (lf 1549287205720621080) (lf 3309873)) (node (node (lf 99516071190661) (lf 1080969471201968192) (lf 99516071190661) (lf 99516071190661)) (node (lf 531458844581478422) (lf 5682263784414951669772) (lf 531458844581478422) (lf 531458844581478422)) (lf 9003074083391570215076) (lf 9060565064)) (node (node (lf 17594132365324) (lf 1080983764853407834) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311429) (lf 7305649325995941199894) (lf 125907840311429) (lf 125907840311429)) (lf 131407076245678) (lf 1116976278525247512))) (node (node (node (lf 13221568645) (lf 8412526040109193527340) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 134702523875376) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 104465953521726) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 927837191354318982) (lf 8412670159695316156468) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672337) (lf 7969687068957837836296) (lf 62125695672337) (lf 62125695672337)) (lf 51683154083914) (lf 3342681)) (node (node (lf 10256632912558071889926) (lf 981901273039798344) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12752076954) (lf 675616916899020812) (lf 12752076954) (lf 12752076954)) (lf 1108016365720846534) (lf 1117018060974129252)) (node (node (lf 6375858207) (lf 1103473177297993736) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 891795196571336726) (lf 15503843527) (lf 15503843527)) (lf 811059) (lf 9150611964845915668504))) (node (node (node (lf 1122313) (lf 1035922479140896812) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 1103490773510832196) (lf 11745452195) (lf 11745452195)) (node (lf 48384216547396) (lf 999906876395864132) (lf 48384216547396) (lf 48384216547396)) (lf 3326229)) (node (node (lf 1812111379) (lf 1116998268757737526) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 7231871349203642138632) (lf 16174817457) (lf 16174817457)) (lf 14967070927) (lf 954846692946640920)) (node (node (lf 48930482233353) (lf 1080990361923141704) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750441922736) (lf 1071933684510949388) (lf 140750441922736) (lf 140750441922736)) (lf 13282196226605860044900) (lf 8855139800492854706200)) (node (node (lf 2617548835) (lf 134702523580428) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 891806189405683744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007253) (lf 7822230220953321111580)))) (node (node (node (node (lf 548883) (lf 85769021095964) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 1103500666028621846) (lf 15369281699) (lf 15369281699)) (node (lf 13758931085) (lf 828753601907441700) (lf 13758931085) (lf 13758931085)) (lf 9445854497302812229816)) (node (node (lf 112710479126669) (lf 1080958476085968940) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 7453115184498247565320) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16577519767) (lf 3227943)) (node (node (lf 46732801155093) (lf 125351439925302) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 7453376393276635529224) (lf 101716973740181) (lf 101716973740181)) (lf 1876069) (lf 126450682740747)) (node (node (lf 10537361555) (lf 1026937270387376212) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 972858890352525332) (lf 46734412161093) (lf 46734412161093)) (lf 7449960527) (lf 1035911484024471576))) (node (node (node (lf 1409359877) (lf 1026906484061798428) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1103490771363348516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714443) (lf 999900283486847014) (lf 16040714443) (lf 16040714443)) (lf 2105537)) (node (node (lf 647215) (lf 981883680853655604) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 7010438362724686807048) (lf 12819243183) (lf 12819243183)) (lf 16711885013) (lf 3342661)) (node (node (lf 117108525670533) (lf 8855392024062220468288) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 6272559594774731063308) (lf 12416622745) (lf 12416622745)) (lf 61029942616103) (lf 1026932874287022156)) (node (node (lf 10537353356) (lf 9150621013826612281444) (lf 10537353356) (lf 10537353356)) (node (lf 1026932878448541828) (lf 7969759134248457289750) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129789796400) (lf 8043735262827291246616))) (node (node (node (lf 11074183301) (lf 94562832269356) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 1103503966308384816) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916739) (lf 999907981276201030) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 3288473613) (lf 9150539922645040398388) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 882780298318970888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 122610245001371) (lf 3228009)) (node (node (lf 10671562903) (lf 1080980466318344264) (lf 10671562903) (lf 10671562903)) (node (lf 4362592311) (lf 7969732107153134878732) (lf 4362592311) (lf 4362592311)) (lf 1108016365720617126) (lf 1117019160485757030)) (node (node (lf 12819095703) (lf 1103489669972656136) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 999881587628425238) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 1116976278525526040))) (node (node (node (lf 9740205143286557491204) (lf 7822338316140471222316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 134703328591940) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 999907975907491910) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 5570224147) (lf 125351037042742) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 7305676339897124077576) (lf 1466419) (lf 1466419)) (lf 14967070927) (lf 1080947482513244184)) (node (node (lf 101715094462601) (lf 1117024657037197384) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033730115) (lf 882786895388737556) (lf 5033730115) (lf 5033730115)) (lf 60480320979018) (lf 8412490000317058220056)) (node (node (lf 11476967587) (lf 1103500665357533196) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 108863999754272) (lf 981897982156300482) (lf 981897982156300482)) (lf 8121147495) (lf 810733701947621404)))) (node (node (node (node (lf 1204357) (lf 8486421093999130017820) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1103489671180615706) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 101166076461092) (lf 5302214727) (lf 5302214727)) (lf 2105581)) (node (node (lf 112711552966797) (lf 918833285130797108) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 666607513789169672) (lf 3288719403) (lf 3288719403)) (lf 1108004269683425430) (lf 3162411)) (node (node (lf 86321931657363) (lf 1117019159478976566) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319124) (lf 8781541966586139164680) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 57181383442468) (lf 116553870278663)) (node (node (lf 14698111123) (lf 9150621005030519259220) (lf 14698111123) (lf 14698111123)) (node (lf 46734412128261) (lf 7969687076654419230742) (lf 46734412128261) (lf 46734412128261)) (lf 110620845065368920025317422) (lf 9150449835259330035736))) (node (node (node (lf 2483134469) (lf 8855473069064303984668) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 134702523793446) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 1071947978162110502) (lf 1695949) (lf 1695949)) (lf 3252619)) (node (node (lf 1433745) (lf 1080962874132201524) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 7969669054559328321544) (lf 16040452267) (lf 16040452267)) (lf 16711884953) (lf 3260743)) (node (node (lf 7822122132367603810436) (lf 9150620994035402981440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184537) (lf 7231790286609372577804) (lf 136902151184537) (lf 136902151184537)) (lf 65427854647335) (lf 1026937272333533268)) (node (node (lf 2214846491) (lf 1117019159479009382) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 972878684648833046) (lf 1630279) (lf 1630279)) (lf 16175194289) (lf 8855392002071987912728))) (node (node (node (lf 73735) (lf 94565113970732) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 134703463465030) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728659) (lf 118759604682840) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 9731940489) (lf 8855464075059188760628) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 1071931485487104008) (lf 16174686383) (lf 16174686383)) (lf 122060489179290) (lf 3309935)) (node (node (lf 13745439023113) (lf 119853881704520) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 972878683977744396) (lf 1581121) (lf 1581121)) (lf 57731273498697) (lf 1117024657037197323)) (node (node (lf 35736342732825) (lf 134699302060040) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745221) (lf 7305793443383040573466) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 7527046286976412385308))) (node (node (node (lf 684626317392527492) (lf 8412670155297269645356) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26391299309580) (lf 134703462809670) (lf 26391299309580) (lf 26391299309580)) (lf 1098995421161226388) (lf 3195163)) (node (node (lf 14161191059) (lf 136347495497782) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 7969786148149640167432) (lf 3691405331) (lf 3691405331)) (lf 2105561) (lf 94567060275244)) (node (node (lf 119307280490633) (lf 8855392030659290234956) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 7453223277486374420500) (lf 14161584323) (lf 14161584323)) (lf 16175177957) (lf 9150359763266782461976)) (node (node (lf 12013854883) (lf 1103472078591655956) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 130854232637472) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 918820090991263772))))) (node (node (node (node (node (lf 155653) (lf 864776895194464284) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1103489670777962516) (lf 1351717) (lf 1351717)) (node (lf 5167939596) (lf 107759119400992) (lf 5167939596) (lf 5167939596)) (lf 66528440295513)) (node (node (lf 1155085) (lf 8855419034664868462636) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 1103512765085892696) (lf 130303739125925) (lf 130303739125925)) (lf 16577667271) (lf 3244321)) (node (node (lf 14161240211) (lf 1026937269984591926) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 999900281473581064) (lf 1466515) (lf 1466515)) (lf 6778806339) (lf 1026919677798285323)) (node (node (lf 972878684850667656) (lf 9150611993433217990732) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 14161633475) (lf 1071957876316946452) (lf 14161633475) (lf 14161633475)) (lf 15906480301) (lf 8486313005409049673752))) (node (node (node (lf 1597575) (lf 8486457122796149047324) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 134703730999328) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 828759099599880230) (lf 7449862223) (lf 7449862223)) (lf 7919747134)) (node (node (lf 918828892453707908) (lf 1116991671687888948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 666607518621007880) (lf 4228243499) (lf 4228243499)) (lf 48933972287513) (lf 3211569)) (node (node (lf 117110136283283) (lf 1026926274868215872) (lf 117110136283283) (lf 117110136283283)) (node (lf 279253416822489110) (lf 999873891047030792) (lf 279253416822489110) (lf 279253416822489110)) (lf 1099008066820260036) (lf 125351037042699)) (node (node (lf 15944730714125) (lf 8855464095949909688410) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 972859988789952534) (lf 125908377182403) (lf 125908377182403)) (lf 1080995317645164718) (lf 1035911484024619032))) (node (node (node (lf 9463472261) (lf 810742495758942252) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 1103512761730449446) (lf 12416589991) (lf 12416589991)) (node (lf 16174915729) (lf 8781560002974881234992) (lf 16174915729) (lf 16174915729)) (lf 3211529)) (node (node (lf 1433759) (lf 918833287144243252) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 6493947543058389352456) (lf 35737416622125) (lf 35737416622125)) (lf 1794139) (lf 3178841)) (node (node (lf 1237015) (lf 1035940071326974024) (lf 1237015) (lf 1237015)) (node (lf 12013887643) (lf 666609717644263436) (lf 12013887643) (lf 12013887643)) (lf 135805726941351) (lf 1035953265466703883)) (node (node (lf 6375596059) (lf 1103464381204840456) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8191237156723686408214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974931) (lf 8486529178191163850776))) (node (node (node (lf 1237127) (lf 9150449846254446313516) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 1103489673596534846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369429) (lf 8191246189211708604484) (lf 48933972369429) (lf 48933972369429)) (lf 3178773)) (node (node (lf 1450129) (lf 1116991671688314932) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 8781388844198808289288) (lf 132504104607917) (lf 132504104607917)) (lf 6376087583) (lf 136348502523915)) (node (node (lf 18143619751945) (lf 1080989262411497544) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389105) (lf 891789699013197836) (lf 106115691389105) (lf 106115691389105)) (lf 62129454227529) (lf 8043483061248158040088)) (node (node (lf 10625612834976808763408) (lf 1103472078054785036) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829174317131) (lf 972867685371379744) (lf 58829174317131) (lf 58829174317131)) (lf 1108019663920054450) (lf 9150359765465805717532)))) (node (node (node (node (lf 286731) (lf 954848888547246108) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 134702523662358) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 118754235842592) (lf 130305886871749) (lf 130305886871749)) (lf 8121024600)) (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 630578716770140168) (lf 130303739076749) (lf 130303739076749)) (lf 16577716423) (lf 3227941)) (node (node (lf 46732801122323) (lf 1117009263874179126) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557179412) (lf 7969876220142187741192) (lf 3557179412) (lf 3557179412)) (lf 15369789603) (lf 4832280583)) (node (node (lf 85232590831888008332066826) (lf 9150666036628746534988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 7969885233938512265236) (lf 42336097181763) (lf 42336097181763)) (lf 7584211051) (lf 83567715991576))) (node (node (node (lf 873787397950718084) (lf 8486484144393913319452) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 1103475378200330276) (lf 56628540137507) (lf 56628540137507)) (node (lf 1958095) (lf 891813892429758502) (lf 1958095) (lf 1958095)) (lf 17249018049)) (node (node (lf 385031) (lf 9150449850652492824628) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 6272568599774962565128) (lf 7449600047) (lf 7449600047)) (lf 1549304248486494232) (lf 3350935)) (node (node (lf 117108257235077) (lf 1116998268757803072) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 666609712812425228) (lf 12953526453) (lf 12953526453)) (lf 1099008066820014244) (lf 131950455947336)) (node (node (lf 86322065875085) (lf 1117012562409242714) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 7969732112650693017622) (lf 125908377182341) (lf 125908377182341)) (lf 1974385) (lf 8412634115505134338072))) (node (node (node (lf 10000375941) (lf 810742498040643628) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1103489672657010736) (lf 11879620745) (lf 11879620745)) (node (lf 6107603027) (lf 891820490707484740) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 1187857) (lf 8486457135990288580660) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 693629116385280008) (lf 62126769446929) (lf 62126769446929)) (lf 51683154083866) (lf 3211615)) (node (node (lf 10256632915856673923078) (lf 1026937269984591944) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11946770586) (lf 7305604284502109274124) (lf 11946770586) (lf 11946770586)) (lf 1108016365720846502) (lf 1117018059967332363)) (node (node (lf 10671579287) (lf 1103478674856214536) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 909809595080851478) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 679987) (lf 8855473066865280729112))) (node (node (node (lf 9739988966106397196292) (lf 94565114118188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95669055742114) (lf 1103492972534120516) (lf 95669055742114) (lf 95669055742114)) (node (lf 48384216547348) (lf 1071964470836527172) (lf 48384216547348) (lf 48384216547348)) (lf 3162391)) (node (node (lf 5570207763) (lf 112155286896694) (lf 5570207763) (lf 5570207763)) (node (lf 16174686353) (lf 7305658325498614562824) (lf 16174686353) (lf 16174686353)) (lf 14967070879) (lf 981868290710913048)) (node (node (lf 84122774184073) (lf 1117019159478976584) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441873584) (lf 675621310113693716) (lf 140750441873584) (lf 140750441873584)) (lf 13282160193960349040712) (lf 9150287705672744402968)) (node (node (lf 2885984291) (lf 1103489670241091596) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 891809487940616224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007221) (lf 8043591149838238384156)))) (node (node (node (node (lf 548899) (lf 1080949679992668188) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1103503964563554326) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480269) (lf 7969759141945038684196) (lf 15906480269) (lf 15906480269)) (lf 1121531563521802424)) (node (node (lf 95118293049477) (lf 1116987273641803820) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7969624018563054534664) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108007568621060294) (lf 3260711)) (node (node (lf 46732801187861) (lf 1080989262411497526) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7969885227341442498568) (lf 99517816152213) (lf 99517816152213)) (lf 57731139264581) (lf 105562176553024)) (node (node (lf 120407060603027) (lf 8855464092651374805076) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 999880488116797460) (lf 55530505183301) (lf 55530505183301)) (lf 7449960495) (lf 1116976278525100056))) (node (node (node (lf 2483101701) (lf 8855464061865049227292) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1103500666968145956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 101166210678822) (lf 14966972615) (lf 14966972615)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 1026919677798449204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7231799291609604079624) (lf 16040468655) (lf 16040468655)) (lf 14564368537) (lf 3162439)) (node (node (lf 117110136348821) (lf 9150539929242110165056) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 6493920523659648335884) (lf 16711622837) (lf 16711622837)) (lf 57731273252903) (lf 1026932871938015243)) (node (node (lf 86321998758028) (lf 1080989262411546724) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276495052932) (lf 7305703369191469744150) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584202800) (lf 8412670144302153367576))) (node (node (node (lf 13221666949) (lf 918828887084285996) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 134701986414640) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916691) (lf 108864000032838) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 2214731785) (lf 9150566944242804670516) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 891787497707929608) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 3309929)) (node (node (lf 711652314142883974) (lf 1117009263874179144) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575599) (lf 828753600296828940) (lf 12953575599) (lf 12953575599)) (lf 9076870067985174806694) (lf 1117019159478976523)) (node (node (lf 14966579351) (lf 1103490769484300296) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 1071939182069088278) (lf 57730333745223) (lf 57730333745223)) (lf 2007251) (lf 9150666008041444212760))) (node (node (node (lf 9740205143287027277830) (lf 8412634126500250615852) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1103512763743715396) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1071965570348154950) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 10134659219) (lf 126450682888246) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7969759126551875895304) (lf 3691421747) (lf 3691421747)) (lf 14967070879) (lf 1116976279532273688)) (node (node (lf 119307280507017) (lf 8412670172889455689804) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033746499) (lf 891794094777696276) (lf 5033746499) (lf 5033746499)) (lf 60480320978986) (lf 8486276976612030644248)) (node (node (lf 12013838499) (lf 1103503963892465676) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532354) (lf 118759604551712) (lf 113263389532354) (lf 113263389532354)) (lf 8121147447) (lf 8855247889082935050268)))) (node (node (node (node (lf 1335429) (lf 918820093004709916) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1103490770692259866) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 8191246171619522560036) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 774704907479523460) (lf 954862082686631988) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719399) (lf 7231790284410349322248) (lf 3288719399) (lf 3288719399)) (lf 1108007568620961942) (lf 3195179)) (node (node (lf 99516071190675) (lf 131948912394294) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 7969903241739952013320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 55531914428452) (lf 116557292929096)) (node (node (lf 981871590655615122) (lf 1080980466318524500) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97926090784102505085681668) (lf 693636812966674454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132507192058063) (lf 918817891968155672))) (node (node (node (lf 4630618117) (lf 9150620974244193681436) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1103489671985922086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932173) (lf 7969786166841337839658) (lf 16174932173) (lf 16174932173)) (lf 3260675)) (node (node (lf 1695889) (lf 1116991671688036404) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 675614717875765256) (lf 12819226791) (lf 12819226791)) (lf 16711885013) (lf 3293511)) (node (node (lf 7822230220957885309074) (lf 1116998268758081600) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 7305577262904345001996) (lf 16711622809) (lf 16711622809)) (lf 131407143526599) (lf 1035944469373550603)) (node (node (lf 2214846487) (lf 9150666050922397696102) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 101165136936982) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175177905) (lf 9150539907251877609496))) (node (node (node (lf 188423) (lf 1080958476085542956) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 134703731900490) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1071975470918910040) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 11879456909) (lf 9150611980239078457396) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 6272631650169745866760) (lf 132504104607919) (lf 132504104607919)) (lf 120410617757850) (lf 3342703)) (node (node (lf 48929945346069) (lf 1080983764853276744) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 7305793435686459179020) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642343) (lf 6641530511643681980440)) (node (node (lf 87045020344130017658339344) (lf 1103512759717183496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166948361) (lf 882790196339834906) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 8486457131592242069548) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 1103512763877933126) (lf 24741830492172) (lf 24741830492172)) (lf 1098997070629994644) (lf 3244315)) (node (node (lf 10403111059) (lf 954875276826345526) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 792708308187611144) (lf 1482931) (lf 1482931)) (lf 17181688024) (lf 94565113888779)) (node (node (lf 119309428007061) (lf 9150539935839179931724) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235326147) (lf 828753600833699860) (lf 15235326147) (lf 15235326147)) (lf 16175177933) (lf 810731500642664472)) (node (node (lf 15235080355) (lf 1103475377126588436) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 891817184522125344) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 954848888547098652))))) (node (node (node (node (node (lf 286725) (lf 7822284264148849655836) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1103490770289606676) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980293) (lf 972886377069330464) (lf 13758980293) (lf 13758980293)) (lf 66528373178456)) (node (node (lf 42333143932933) (lf 9150566939844758159404) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 134705073422430) (lf 130303739125901) (lf 130303739125901)) (lf 14564253847) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 1035944469373550646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 101164197412872) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 1035926877187244043)) (node (node (lf 972878684850651272) (lf 8855473095452583051340) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15235375299) (lf 7305793440084505690132) (lf 15235375299) (lf 15235375299)) (lf 1080994217999302828) (lf 810731502924365848))) (node (node (node (lf 1335443) (lf 954848890023739420) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 134704670638112) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695947) (lf 8781442903887011250214) (lf 1695947) (lf 1695947)) (lf 7919616062)) (node (node (lf 253969) (lf 864790089333997620) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 5682272789415183171592) (lf 7449468971) (lf 7449468971)) (lf 66526426865689) (lf 3244337)) (node (node (lf 99516339658901) (lf 1035933474257174592) (lf 99516339658901) (lf 99516339658901)) (node (lf 531458844581576742) (lf 1071931485487693832) (lf 531458844581576742) (lf 531458844581576742)) (lf 1099008066820260004) (lf 126452897726536)) (node (node (lf 18143888187405) (lf 9150612001129799385178) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 82470351667222) (lf 125908377247941) (lf 125908377247941)) (lf 131957436039342) (lf 83569997840408))) (node (node (node (lf 10000343173) (lf 7527082324569524437036) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 1103478677137915946) (lf 11879637129) (lf 11879637129)) (node (lf 1974417) (lf 1071953475720249392) (lf 1974417) (lf 1974417)) (lf 3227913)) (node (node (lf 1695903) (lf 9150503893848021368884) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 7305604282303086018568) (lf 35737416605713) (lf 35737416605713)) (lf 52232909905995) (lf 3227993)) (node (node (lf 84022336846697872777953286) (lf 1080976068271767624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752142506) (lf 8781316788803793485836) (lf 12752142506) (lf 12752142506)) (lf 131407143297191) (lf 125351439925259)) (node (node (lf 4228112407) (lf 134699301470216) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 882787997316579350) (lf 13893165251) (lf 13893165251)) (lf 974899) (lf 1026904285038542872))) (node (node (node (lf 1368199) (lf 954857684640268332) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1103500668712976446) (lf 11745468587) (lf 11745468587)) (node (lf 46734814781461) (lf 891820485338775620) (lf 46734814781461) (lf 46734814781461)) (lf 3195157)) (node (node (lf 1204243) (lf 9150666023434607001652) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 6272640657369000624136) (lf 132503030833297) (lf 132503030833297)) (lf 1576312102422429726) (lf 702645113813434392)) (node (node (lf 48930482233365) (lf 1117018059967332424) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620231119024) (lf 7969903243938975268876) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66527500738633) (lf 8412417942723020161048)) (node (node (lf 10625612834976674545680) (lf 1103475376589717516) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 58829040083011) (lf 101166210138144) (lf 58829040083011) (lf 58829040083011)) (lf 2040053) (lf 810733699665920028)))) (node (node (node (node (lf 548875) (lf 1026906483658915868) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 1103489670912180246) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 1071975465952673824) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315284696)) (node (node (lf 81000834017446539126980612) (lf 8855473077860397006892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 6493884492663606050824) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966907031) (lf 3162407)) (node (node (lf 29139004497941) (lf 1117012562409111606) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140413874196) (lf 8191237149027105013768) (lf 29140413874196) (lf 29140413874196)) (lf 15504007363) (lf 9060286518)) (node (node (lf 10404368998033136959498) (lf 9150566961834990714964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412128323) (lf 8191246162823429537812) (lf 46734412128323) (lf 46734412128323)) (lf 7584211047) (lf 954846689523843096))) (node (node (node (lf 1089541) (lf 9150566931048665137180) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1103478676735262756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 909828290939273254) (lf 13893198023) (lf 13893198023)) (lf 2105585)) (node (node (lf 385055) (lf 918833285130944564) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 6493929528659879837704) (lf 11879702699) (lf 11879702699)) (lf 1549304248486395928) (lf 3195205)) (node (node (lf 117110136316053) (lf 9150503900445091135552) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703129) (lf 6051198665889813790732) (lf 106115288703129) (lf 106115288703129)) (lf 1892455) (lf 136348502523976)) (node (node (lf 86321998758028) (lf 9150666044325327929434) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964839618) (lf 828753600967917590) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856913457) (lf 8486421091800106762264))) (node (node (node (lf 11074117765) (lf 8855247897879028072492) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1103490772168654896) (lf 12416491657) (lf 12416491657)) (node (lf 1745107) (lf 107764488405060) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 1140957193) (lf 954862084163272756) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8781343808202534502408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51683154018330) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 1035944469373550664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104465551409306) (lf 891789696731185164) (lf 104465551409306) (lf 104465551409306)) (lf 1071983720075411622) (lf 126450951569419)) (node (node (lf 12819095707) (lf 134702523547656) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 972859989864153110) (lf 48933166964805) (lf 48933166964805)) (lf 64877763379250) (lf 9150620972045170425880))) (node (node (node (lf 79791760533807327459983364) (lf 1080958476085690412) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1103500669115629636) (lf 1417261) (lf 1417261)) (node (lf 46734747664404) (lf 8191327255104513048646) (lf 46734747664404) (lf 46734747664404)) (lf 3211543)) (node (node (lf 1812127763) (lf 116553870278710) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 747672311913824264) (lf 132504104607889) (lf 132504104607889)) (lf 1827023) (lf 1026904286984699928)) (node (node (lf 101715094462613) (lf 131948912394312) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 7969669061156398088212) (lf 1597507) (lf 1597507)) (lf 13282196222757368004680) (lf 774702703623634968)) (node (node (lf 2886000675) (lf 1103490769752735756) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 972874282441244704) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 8412526031313100505116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548503068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 134700241584150) (lf 12148121765) (lf 12148121765)) (node (lf 1062962225558880396) (lf 7969786163542802956324) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153058410180837560)) (node (node (lf 112710479093893) (lf 9150666019036560490540) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 630578721601978376) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 999917878626533526) (lf 3309863)) (node (node (lf 46732801122309) (lf 1117018059967332406) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 8191246156226359771144) (lf 101716973625493) (lf 101716973625493)) (lf 57731139018789) (lf 1035933474257109003)) (node (node (lf 14698127515) (lf 9150611997831264501844) (lf 14698127515) (lf 14698127515)) (node (lf 55531042054213) (lf 1071938082557460500) (lf 55531042054213) (lf 55531042054213)) (lf 7449927759) (lf 864774696171208728))) (node (node (node (lf 4630585349) (lf 9150611967044938924060) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 1103503965503078436) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 1071957877524906022) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 1187975) (lf 1035926877187407924) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 7305586267904576503816) (lf 11745452199) (lf 11745452199)) (lf 2040025) (lf 3211591)) (node (node (lf 117110136283269) (lf 9150566950839874437184) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 828743704692031500) (lf 12953526425) (lf 12953526425)) (lf 56631493189671) (lf 112157300195339)) (node (node (lf 10537304204) (lf 1117018059967381604) (lf 10537304204) (lf 10537304204)) (node (lf 8412670172895966150788) (lf 7969786155846221561878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194349) (lf 8486457120597125791768))) (node (node (node (lf 13221798021) (lf 954857684640120876) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 134702926594110) (lf 101166211170440) (lf 101166211170440)) (node (lf 1794259) (lf 1071965575314260038) (lf 1794259) (lf 1794259)) (lf 3326221)) (node (node (lf 3288473609) (lf 8486529193584326639668) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 972852292208558088) (lf 132503030849709) (lf 132503030849709)) (lf 122060489244874) (lf 3342697)) (node (node (lf 1253401) (lf 1026940568519524424) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 7969759128750899150860) (lf 12953575583) (lf 12953575583)) (lf 62129454243941) (lf 136347495776267)) (node (node (lf 14966841503) (lf 1103492968507588616) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 891797393312579610) (lf 48933166964745) (lf 48933166964745)) (lf 2007219) (lf 6641602571436743295004))) (node (node (node (lf 10268778629) (lf 8486421102795223040044) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 1103500669249847366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109380) (lf 999917871512141912) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326231)) (node (node (lf 10403094675) (lf 7114129462) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 765686710423339016) (lf 3557187619) (lf 3557187619)) (lf 1827033) (lf 85770967253020)) (node (node (lf 119309428007063) (lf 8486457149184428113996) (lf 119309428007063) (lf 119309428007063)) (node (lf 13356277955) (lf 972858889278324756) (lf 13356277955) (lf 13356277955)) (lf 60480320782378) (lf 774702705905336344)) (node (node (lf 15235063971) (lf 134699570495500) (lf 15235063971) (lf 15235063971)) (node (lf 119860593524939) (lf 122058139484192) (lf 119860593524939) (lf 119860593524939)) (lf 974951) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597573) (lf 9150503880653881835548) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 16443179040) (lf 15369412773) (lf 15369412773)) (node (lf 7449731147) (lf 891802893152731172) (lf 7449731147) (lf 7449731147)) (lf 17181868268)) (node (node (lf 918820095555379332) (lf 1026919677798301748) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228259887) (lf 7305577260705321746440) (lf 4228259887) (lf 4228259887)) (lf 1108007568218308758) (lf 3244331)) (node (node (lf 117108257235091) (lf 136347495776310) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 909801898499457032) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 57181383196708) (lf 119855827861576)) (node (node (lf 1286173) (lf 1117009263874359380) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 101165136347158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192058031) (lf 954846689523990552))) (node (node (node (lf 2483200005) (lf 1080949679992946716) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 1103490771497566246) (lf 11879637157) (lf 11879637157)) (node (lf 1974479) (lf 8781559999676346351658) (lf 1974479) (lf 1974479)) (lf 3293443)) (node (node (lf 1302663) (lf 7822338320538517733428) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 8781325793804024987656) (lf 16040452263) (lf 16040452263)) (lf 14564368537) (lf 3342663)) (node (node (lf 7822230218758660702340) (lf 9150666030031676768320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1116998273120764056) (lf 7453151215494289850380) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 131407143526567) (lf 1117009263874179079)) (node (node (lf 4228128799) (lf 1117024657037197418) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1071957876451164182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17248952497) (lf 8412697165899917639704))) (node (node (node (lf 319495) (lf 1116987273641377836) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 134704671424600) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569875) (lf 130854232637544) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1187981) (lf 8855473082258443518004) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 7305649318299359805448) (lf 12953460909) (lf 12953460909)) (lf 999919527894007962) (lf 3252619)) (node (node (lf 18143619768329) (lf 1117012562409111624) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362584112) (lf 7969876222341210996748) (lf 4362584112) (lf 4362584112)) (lf 62129454243913) (lf 702645109585575960)) (node (node (lf 10625473221738958618640) (lf 1103463281961631756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729259970569) (lf 7969885237237047148570) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 8412490002516081475612))) (node (node (node (lf 221195) (lf 954857686116761644) (lf 221195) (lf 221195)) (node (lf 26391299260428) (lf 134703731245130) (lf 26391299260428) (lf 26391299260428)) (lf 14564352199) (lf 3277083)) (node (node (lf 12013723795) (lf 1026932871938015286) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 882806691161735176) (lf 12148170915) (lf 12148170915)) (lf 1859683) (lf 1116987274648551468)) (node (node (lf 119309428007049) (lf 9150566957436944203852) (lf 119309428007049) (lf 119309428007049)) (node (lf 13624729795) (lf 7453250299084138692628) (lf 13624729795) (lf 13624729795)) (lf 16175177901) (lf 7822230218754297856024)) (node (node (lf 12013887651) (lf 1103478675661520916) (lf 12013887651) (lf 12013887651)) (node (lf 5167988804) (lf 891820483057057824) (lf 5167988804) (lf 5167988804)) (lf 2040055) (lf 1026906483658768412))))) (node (node (node (node (node (lf 548869) (lf 8412580074508629049372) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 1103500665894404116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906480331) (lf 108858631045152) (lf 15906480331) (lf 15906480331)) (lf 8121139304)) (node (node (lf 42334217805837) (lf 8486529189186280128556) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 134706147213416) (lf 97318390243469) (lf 97318390243469)) (lf 14967005383) (lf 3293473)) (node (node (lf 1220629) (lf 116555346772022) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1071957875511640072) (lf 29140480991253) (lf 29140480991253)) (lf 15504023779) (lf 98963160465419)) (node (node (lf 1269787) (lf 9150621000632472748108) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 7969876226739257507860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 8855247886883911794712))) (node (node (node (lf 1597587) (lf 8855392004271011168284) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 134705073340448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695943) (lf 855785095410728998) (lf 1695943) (lf 1695943)) (lf 17249018097)) (node (node (lf 385041) (lf 7527136372163099492404) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 675614713043927048) (lf 4228243495) (lf 4228243495)) (lf 66526426767385) (lf 3260721)) (node (node (lf 117108525703317) (lf 105560230395968) (lf 117108525703317) (lf 117108525703317)) (node (lf 531458844581576726) (lf 5534689831825006821388) (lf 531458844581576726) (lf 531458844581576726)) (lf 1099004218327990436) (lf 126450682888203)) (node (node (lf 15944663597068) (lf 9150621008329054142554) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289221) (lf 1071939182068498454) (lf 117111747289221) (lf 117111747289221)) (lf 1080995317645164718) (lf 1080947480969412632))) (node (node (node (lf 11074084997) (lf 7822230229749414133804) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 1103500667370799146) (lf 12416508041) (lf 12416508041)) (node (lf 131955221430416) (lf 891817192172601406) (lf 131955221430416) (lf 131955221430416)) (lf 3260681)) (node (node (lf 1695919) (lf 8043735278220454035508) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 7453178234893030866952) (lf 62126769446957) (lf 62126769446957)) (lf 52232909840411) (lf 3277145)) (node (node (lf 10256524826167014998022) (lf 1117004865827602504) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12752142490) (lf 7969669056758351577100) (lf 12752142490) (lf 12752142490)) (lf 135805189808295) (lf 1080989262411497483)) (node (node (lf 6375596055) (lf 1103472077786349576) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 8191246163922941165590) (lf 15503777987) (lf 15503777987)) (lf 811091) (lf 8855464059666025971736))) (node (node (node (lf 1630343) (lf 1026915279751938092) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 134702925938750) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 972885278631592004) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 1543675923) (lf 105557948629046) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 828753600028393480) (lf 12953460881) (lf 12953460881)) (lf 1827035) (lf 83571943997464)) (node (node (lf 48929945329673) (lf 126450951569480) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441922744) (lf 909804097522712588) (lf 140750441922744) (lf 140750441922744)) (lf 66528037642313) (lf 8486204919017992585240)) (node (node (lf 1335331) (lf 1103478675124649996) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 891803990382395424) (lf 58829979623499) (lf 58829979623499)) (lf 2007269) (lf 7527082315773431414812)))) (node (node (node (node (lf 286739) (lf 1035913683047874588) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 1103490770423824406) (lf 12148056227) (lf 12148056227)) (node (lf 15906480325) (lf 130849266532384) (lf 15906480325) (lf 15906480325)) (lf 1153058410315284664)) (node (node (lf 95118293082253) (lf 9150620983040286703660) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 7305541231908302716936) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16577716375) (lf 3211559)) (node (node (lf 46731190542357) (lf 1035953265466703926) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557064724) (lf 882780300735184904) (lf 3557064724) (lf 3557064724)) (lf 15504007331) (lf 4832280587)) (node (node (lf 10671595675) (lf 8486529211176512684116) (lf 10671595675) (lf 10671595675)) (node (lf 55530505150531) (lf 891794097059708948) (lf 55530505150531) (lf 55530505150531)) (lf 7449960551) (lf 1026904284635512856))) (node (node (node (lf 872488965) (lf 8486529180390187106332) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 134702523777060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 972878685722574886) (lf 14966972619) (lf 14966972619)) (lf 17248952513)) (node (node (lf 647199) (lf 954862082686779444) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 828744803935240200) (lf 11879702695) (lf 11879702695)) (lf 1777877) (lf 3227973)) (node (node (lf 99516339626117) (lf 8412670166292385923136) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 6124985642184786214924) (lf 136902151184565) (lf 136902151184565)) (lf 61029942616135) (lf 954875280248963148)) (node (node (lf 10537353364) (lf 8855473108646722584676) (lf 10537353364) (lf 10537353364)) (node (lf 954875284410613892) (lf 7305676347593705472022) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584202856) (lf 9150503878454858579992))) (node (node (node (lf 13221601413) (lf 9150395803058917769260) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 1103500667773452336) (lf 12416589961) (lf 12416589961)) (node (lf 14698586323) (lf 972886383511928902) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 2214731789) (lf 8855392017465150701620) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 101164196823048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50033282596890) (lf 3178857)) (node (node (lf 10268893331) (lf 116555346772040) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 972854491231813644) (lf 1564735) (lf 1564735)) (lf 1108012517094375590) (lf 1080990361923141643)) (node (node (lf 14966579355) (lf 1103486371437723656) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 8781623039076013375510) (lf 57729259987013) (lf 57729259987013)) (lf 2023669) (lf 1080947480969691160))) (node (node (node (lf 9740205138888510980100) (lf 1116987273641525292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1103503967650562116) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216432660) (lf 972886378143219782) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 3422740499) (lf 119852807815222) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 6494019600652427411464) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1826975) (lf 1035911486239457304)) (node (node (lf 119307280507029) (lf 136347495776328) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 675621314945531924) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 7822194189957278826520)) (node (node (lf 11208532131) (lf 1103492968776024076) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 107764488110112) (lf 120410282221763) (lf 120410282221763)) (lf 991351) (lf 8486313007608072929308)))) (node (node (node (node (lf 1106053) (lf 8412634117704157593628) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 134700509429786) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 972878685588357156) (lf 1695823) (lf 1695823)) (lf 2105589)) (node (node (lf 112711552835717) (lf 98960878780468) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 5534689829625983565832) (lf 1433647) (lf 1433647)) (lf 1108007568621060246) (lf 3326247)) (node (node (lf 83418980732527781374738436) (lf 1080990361923141686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 891787499989942280) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57181383442500) (lf 112159246352456)) (node (node (lf 14698143899) (lf 8855473099850629562452) (lf 14698143899) (lf 14698143899)) (node (lf 55531042086981) (lf 828747003898052630) (lf 55531042086981) (lf 55531042086981)) (lf 7449927727) (lf 8412580072309605793816))) (node (node (node (lf 1409392645) (lf 1035913683316555804) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 134701181108260) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 8781559997477323096102) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 1302673) (lf 98963160629300) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 7453160220494521352200) (lf 12819226795) (lf 12819226795)) (lf 1777817) (lf 3227975)) (node (node (lf 6641530511650192507012) (lf 9150611986836148224064) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 7010429357724455305228) (lf 16711688377) (lf 16711688377)) (lf 61029808136231) (lf 1080976068271767563)) (node (node (lf 1302559) (lf 9150666049822886068324) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839556) (lf 882806692101259286) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17248952559) (lf 954846691000483864))) (node (node (node (lf 1105927) (lf 1026915279751790636) (lf 1105927) (lf 1105927)) (node (lf 101166882275464) (lf 134703329247300) (lf 101166882275464) (lf 101166882275464)) (node (lf 1728707) (lf 972888582535184458) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 3288604689) (lf 1026919678201331764) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 74773770272776) (lf 12953460911) (lf 12953460911)) (lf 122060489244826) (lf 3285391)) (node (node (lf 18143619768341) (lf 1035947767908483144) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935485086) (lf 7969786150348663422988) (lf 105565935485086) (lf 105565935485086)) (lf 66527500755045) (lf 1117024658043895920)) (node (node (lf 18143888220177) (lf 1103500665089097736) (lf 18143888220177) (lf 18143888220177)) (node (lf 57729259986953) (lf 828753601236353050) (lf 57729259986953) (lf 57729259986953)) (lf 2023651) (lf 774704902646890524))) (node (node (node (lf 10268844169) (lf 9150503889449974857772) (lf 10268844169) (lf 10268844169)) (node (lf 26391299309604) (lf 1103503967784779846) (lf 26391299309604) (lf 26391299309604)) (node (lf 1098997070630109332) (lf 1071975465952804952) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162395)) (node (node (lf 12013707411) (lf 131948912115766) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 7305703361494888349704) (lf 3557187603) (lf 3557187603)) (lf 2105567) (lf 1035913683047514123)) (node (node (lf 101715094446217) (lf 954875278302806092) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 81370840039444) (lf 13624713411) (lf 13624713411)) (lf 58830449360938) (lf 8855211858086892765208)) (node (node (lf 11476983971) (lf 134700106776596) (lf 11476983971) (lf 11476983971)) (node (lf 119860593516738) (lf 12348882976) (lf 119860593516738) (lf 119860593516738)) (lf 974903) (lf 85766739247132)))) (node (node (node (node (lf 1204359) (lf 8043735265026314502172) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 134703328296992) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 1071946878650482724) (lf 6375989319) (lf 6375989319)) (lf 7449862207)) (node (node (lf 918828891648401540) (lf 98963160481844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 7969660047360073564168) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3309867)) (node (node (lf 99516339626131) (lf 1117024657037197366) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 972852293282758664) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 125909316706469) (lf 125351037042695)) (node (node (lf 18143888236565) (lf 9150666041026793046100) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 882787994900365334) (lf 117111747289283) (lf 117111747289283)) (lf 131957436235982) (lf 981868287690866712))) (node (node (node (lf 4630683653) (lf 1116978477548781596) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 1103500667102363686) (lf 12416508069) (lf 12416508069)) (node (lf 1974477) (lf 972878686393663536) (lf 1974477) (lf 1974477)) (lf 3318163)) (node (node (lf 1433735) (lf 8412634130898297126964) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 6051225685288554807304) (lf 16040583343) (lf 16040583343)) (lf 136903762026649) (lf 3162443)) (node (node (lf 7822230220957683957892) (lf 954875276826345544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819259547) (lf 7969660049559096819724) (lf 12819259547) (lf 12819259547)) (lf 127008828350631) (lf 1035947767908483083)) (node (node (lf 6375612447) (lf 1103458883646619656) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 7969849206241004863510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1153054011731837104) (lf 8486484142194890063896))) (node (node (node (lf 581639) (lf 864785691287486508) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 16443179112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1071961172301643838) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 11879456905) (lf 9150620987438333214772) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 7969732104954111623176) (lf 11879686289) (lf 11879686289)) (lf 1826911) (lf 3187075)) (node (node (lf 48930482233367) (lf 1035953265466703944) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362584096) (lf 882782499758440460) (lf 4362584096) (lf 4362584096)) (lf 66527500755017) (lf 7526974227183351070744)) (node (node (lf 10625612834976808796184) (lf 1103466580496564236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 57730333745161) (lf 891797395594592282) (lf 57730333745161) (lf 57730333745161)) (lf 1859763) (lf 774704904928591900))) (node (node (node (lf 352267) (lf 8855392013067104190508) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1103503968992739416) (lf 97318390292621) (lf 97318390292621)) (lf 14967054535) (lf 3178785)) (node (node (lf 14161207443) (lf 1080976068271767606) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 891813890416492552) (lf 12148170899) (lf 12148170899)) (lf 6913040483) (lf 98965106786356)) (node (node (lf 972861642219094152) (lf 8486529206778466173004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 7453277320681902964756) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 8043591147639215128600)) (node (node (lf 15235113123) (lf 134702523645972) (lf 15235113123) (lf 15235113123)) (node (lf 5167988748) (lf 972885277557686304) (lf 5167988748) (lf 5167988748)) (lf 2023655) (lf 1035913683047727132))))))
set_option maxRecDepth 524288 in
private def p27281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b602c806c831301f40c4422d80ba08b2046c07b0119097e03f825e831701f40c5418d80fa06321dfc05f077d0ef602f83bc811301ec04443e981020fa21ddc05f07750f0e02f83c28783017c1e0423380ba08ca118c05d0461053602d814c828f016c0a3414980b605220a5c05b0295051602d8144811701ec045426380fe098a1f5c08107d5098603f82608c6f1b7431b46d18dba1b42362c6dd0d891a2e36e868a8ccf1b7433346d58dbe352a35fc6df0d7d1aae35586da8da71aac36a46c98d561b22358c6ab0d611b3636686d88d8f1b3436946ad8dae1b1a342c6d70d0918d637086348d131b84356463d8dc21a2200ac63d002918ee31d80148c6f18dc00a46358c6a005269fc0d300b234fa6c8c1b91b2118462fe86108c2b179430a4c9d8bca3272292c5e70a490c6e2f5831a863b17ac18e4c8180ca320211dc065047511de2f484768797019c1e5415380c6054a291c5e70a4514ae2f3852a8a4f179c29345298bce14a223dc5e908f511d62f4847488f317a423c43198bd60c6218fc5eb063d0c5e2f583168c1f179430746138bca184a6ccc16d1a8118362fd860c994f17ac6534c7980ca31e26cbc2bf1a651a6634c825e9b2b15fc30e4d9382d2077269fcd3f00d5364603e80e9033e0622337c0d50cdd363e2c1828e8d470a7406b835b05991a6e351869a80f3010c03080d900f119de36f86769b1b01ec0688275007202226c5c1cf1af9362607a802a991701246454d878bee17326c2c2b90b5108be02e822e9b07018403c465d80c2360a059c65d0165360e25b80789b03038c6bfc427019135f60718d7b88520322690cd21011910d621a80c89af30b5c0644d7785b203226bac35b03b535ce03f86389ae31acc3204d6f8cf21ad26b6c26d059935ae06e809a9a9f0dcc6a74d079a0e02ca6b4c0e31ac9359e35a86c18dc21b026b2c2ad0191195e02c80b30cae1b7c320806f000a339a172c2e501911ade027809c8cb702cc32b865b0dbe1b7432086b700da001c1dd4d6380ca0abc0644d43857a350a6b0c04d01451a5619086949abf0c8431c4d5d884a0fda6adc02f01193566322869c9a9b035420c8d4c9aaf035420f85331a99355622180c88cc319840594d538166195c36f864100dd354602c815d028d353e2b783ea9a9b0f5c68ec0591a39352e32b80b299cf339c1174d4780b2351a6a4c6450d4901ce02c80729a8f00cc0354d4582ba034c14d86949a8715142d44d1180b200d41ee806c99eb0d6c168469580b234443668695045a003c0028cf49a23016432486731a21341e68382308d3f1b3434f46af8dba1aba6a0c0f31a5d1af635586bc9a43348405946598cb202ca69fcd2903b534f602c80cd011201b469dc6450ca1097603f825c9a73127c27d4d2781b60a1c6934d3788961294235465f8cbe02ca656c4b709f51a6634c8cad059934d61a8835c8ccb199437086429a6710ac0644d318582095a31fc0d90c7d34be03181d102a534b636f86988d231b743484d298d06191636e86448cdf0174694463980b602cc32d86390cde0532695c69b0d460b3a694c03100d5193e370864e9a4f013404d4d1580fe01740f68d1504be1a3c692c6e10d35341e68386909a47017468a4d138b16344a690c6570dbe1932682c0dd08221a36027809e8c7f010c04d46338d1a1a54319863f0c821aec6824d1f8cb602ca68ec0b30cae196c31986390c821adc682cd0500dd346e05983bd0cb6346636e86b69a2f1a5436686ba9a2b07b41174d13911a163c4484d1180d6000c0a24d0f81120b34686c64f0d471b843514d0b884a0322684c6dd0cdd341e36e865a8d5318fc3544d05800e0ef2335c6df0cd533e602d8cf89a07016c01980d302ba34060358ce38166338c320467d8dae19f2678ccf10d1933fe36f868c8cf31b8433c46b38dbe1aca67ec0b30cf21b8432c4cfb8cfe077267cc0ed19ef02cc32d86390cde051a338c6710dae1a4a67ac14500d633ce3358cf18dbe1902677c68119db1b843324ceb8c7e1a52674c5010ae1339e34a80b30c7e197a672c2cd01661a84671c6df0cad3386025809a99bf17d43114cdd843a32c266dc5ef0c0d18462f484b10c2107ee0fc81fb0bc53366173836a99af17c42af860499ab17bc3124cd38bca189c307460d8bca189c3064cd183e600aa667c44b099533362fb8624999717a422684b3024e11da664c5e905f604b418c4cc78bca1832176c34706920c0413542db85da0b6c0644cc583fe0ae41354091812206c2661c2b504d533062f38474997f17dc1a88324997b006401383ae99770d1c1a58cb983e232de15b826a996b1234243810489370df424d4cb3885a0df41fb4cb18bd60cac18b46158c521852657c2cf0d1a32b636f86a09957019c2ff83ca99531b5c3384ca785f60c5a652c0c1005507ce0f981f50bc5328e2fe860c994310dc0644c9f8bae177424b4c9d8bf6184a64dc0f3027132662f28614893710b41f844958936176424a4c9789ee187264ac5eb043a14aa649c6310c39324624b84950bfe323a644c3771911323e213806706ea0f2a646c061084e0f2a645c06101c201e2644c405084a0fc2264c3e70991321e2e98c858b061872641c3e7099d32062a28c788207040c0cd4c7f8be6182263ec45108a600aa63dc6090b8a0c2263cc1f7056a08ea13bc2c704ed) (q (ReplayFast.packedGroup 6 0x3c4e30c83689e2317bc30244658b8e119428d4f0f866e3bca786c1b1035e012c04f4f0b8a0e148a732c5250a4601547324f0985fe048c18e4f078b1214142b84f058b0602641484f0386a20d7a780c4bd1cc13bfe02780a29dfb2b9c61483d118553bee6108c2d0ade30d277cc215063d33c6678806e8bf317e428285cc9def041c2354ef58c5632626efc1b91bbd3bce315860e993312d464c4ef1840a0c32777c39708d13bb62bc861c9dd7044c1854ee98be6181a773c2f3021a0c2a772c2f306153b8e25787109dc3140428c4edf87ce15c276ec3e70aed3b6e19d8c989db300bc710c4191c413b5e28385e29dab17ac30e4ed3858216ca768c5610c093b3e2c78cde83fb07f40ff85e29d9b178c0ff834a9acf01fc14c865e87d710641b983c31ace0faa765c41d06e614dc1e14ec98a6e0f02763ce4707ed3b16040841b0da93b0e15381c91a3d2a2e06880d715153b060258ebf81b609fc04f440b8816187275ec56519b53aee2b2856112d13ae62f886069d6f156c2af855712c53ad62b18eb3872a1472758c5610a393abe25086089d47018c7514e2b895e11347154ead894e31fa398c5010a351c5e7568717072a1cc2756c39707221c82755c44b08d53aa6163835c9d1f17f47474ea79c2a0eea752cb3f02c22c9a364c4ad0d92192a751c06709290ca670e83c086470c8c2e283289d43014409e4e9f8a8a08ea0c4c1c101da0622747c4b51d1d132622584c89d3b34ec0444dc1807e370274dc2b701913a661ed8e9788ce12a2332c3db08ce19940364e9581ce03b459446658cca045a67bc05b19ed3a4e13881ed04b93a460f5827304b93a3e3148cc68d370a64166869b04b93a36210852f0779343668682ce9ce710b47394e8b810e100a744c5731d0f0d3c742c25b06893a0e25783ae85130a2406d809e9d0302640da4e7f8982185273cc125063139b610a8316828318ac30e413b8282006409d47538b16188a267c4cf0ea618a473c8e6c9cfb17742914e7b869e0d9a73cc4cf096a1d4a73bc2b706ad39d627483f29ce70df41e54e7189f639be1b58de906cd39b62fe84cf198e1d4a735c6270c3939a603d807f040a09ea1dbc5c90a350eb61d6801d076d399e06e809e9ccb0ddc1d74e6385e60c22730c44f08ed397e110831c9cbb0e9423c4cd58c5e0ba42df474d8bde39023a1c21d063d1cfe25286088e7718b430e472785e60d4419344cf8bde1c9c30484cf093e128439d8711889a11da382c4df19a91bde1d28528899f1c4439f810700fa020403d8e29099e069c39d85cb0e0a1bda388c7110e9a1d0a388c455020e01f403d81a70dee1c440ca8cd509be135a3a6c08100fe1d3272dc5610c0d1d363a687158b1615d2388c34f032a0d1c2ea861d0e2218c41a887149cb318c41b34e57832a135a72ac50b0055394e2f786089ca318bc174836a9b2b179c6ca4e4f88d6170c304470582660c2c3824e4d826211e26a8c50b1aa1392e22784d49c930654723c45509ad0b9616a82e49c8b173c30e4e43895e13ea720c49f0c1138fe099831c9c7b049c23b4e3b858e09e271cc113034d1d3e2f4861c8e871d0c3a74e3783e209aa71ac08100f60ffa719c08100fe38b2718c4291c5f11140644743810201fc2bc87430e9a38b628085769c5704cc23b4e298896133a713c05d0d7634646758d1f001608ba712c081083a1b52711c64f0d6938861b983d71c3f0ef470ecd7100dd386e0d280889c3300d406a83dd00dd385e01a83d1077a38566b8806c9c27010c04e4e118856168a707c5830829383605d80b90b49382e0448de103b938260e5816d02a505160e283210289381e22a84e709a934ae13781eb1a55381606384469c0713e430e4e01813206c22a0c53b0a82178a6ffc2b105dd37f61c0837f0bc533c6678822e9bf7109c1e54df9889a11d26dbc2891b6d37de03181d1019137d669d808a9be7074c0a94cfb8cd633ea2dec5bd0b7618726f8c0cd1bdf00bc0354ded898606326f5c355019137a615881d51af932860ea8ca09bcf04e40a080f7062d37961b783ba9b2f07440318d969bc707740458de18c9e1a026efc02f034234fa6e2c4371b89377614d85310b5a1662650c2bf1941376e33386509bb319c41184dd79a5207726eac6411ba719ac6d9463b828e32a431d4dd1851618726e7c2271b9b00a41d84dcb87be01ca657c29b0a6216b4657822e9b931b5467d4dc78a2a08226e2c2bf0b4d370e01282269b83119c08b4dbf866a0d5a6dec1f3044d36ee2f585e5067936e60238d829b6f104c04f4db581e6054a6d9c1c11b6303b40a34daf857e10d2695c2991a56097a6d6cca9028d36ae0e081469b5319140354da786ea0ec26d2c3750765368e320866b0db935666ac806a8d3309c414c807f1a1e001434c4da19a12051a6cfccf300d536761bd83790bc5366e15f83569b03190433581469ab7081c345869c9aaf034401c82751a1d3546284802a9a9f112c1c884689a9b1a4c654814c9a2f345c1de469985321a62687c07b1a1d348603d8d2099cf01746734d0780ba341a6a5c0451b0535160408d4c9a7b0a6c6ab463380be18ca681c1bb1a0533d614e8cf49a2b02046a74ca380f634f2370c5e519451b7e0338d808dbb06ec6a846db8376351236cc07b1ab51b5e1508d1480df0164037406b80b201aa038c05900e1) (ReplayFast.packedGroup 6 0x18401086e30b7615f42da8cf915ee09ac58c8b1105362bc421185310dad1b8e06080bf016a019c03080570042111c1fc8583080e09ac5888af108360a84690827104e62bdc1248adc81df319c25780ee8cc3186406080b508262e4c22340ef9e7a1bb457680610cc22a6c1e78717082603bc544466195d23cf463380f109be007c00b817b027a0c54330853306663d94293874100ce01942ff854e8cc33cf43768061161e319c0bd86ed01e22ba425a801f002e04f41888aed083e06fc24f80bf016a00841b78717087e160c20986e304d60d14577866106c60bba330c06100ae2bac3308a8b019e2a32575c29b15d52bbe20f80c1017e018435e83c30a5a14dc2d38b248e2f030405a84470af21c5a576cc670dda380c115c061003e005c2f585e9138205ec09e40ef9e7a1bb40308b0f019e01ec0788c671e7a1bb457481bf1566107c030805706de00ec576824915f60a6c33080ef0d7a08aa576c03b019e107c0df80c1017e02d4032806100ae00844ec825315c213e42de861d088e0fe42c1826b15ea0a841398d2095d70a845774ab380c6018455983cf15752ba63768f3d00ce01940308aeb15d20f3c5764b8586421b6a379c15d0ddf375c03546ed8dda0f745c486f30dde3d72379cf3d18991bc6320806a8ddf1bb401a83dd1712319c078806700c6007c00b817b1792071c60380d302ba01ac323868503ba06742578138811b09d404646ed80ce3cf45c48c4b18ce2e140bd80631782007c00b8bfd02ba319437686f309763d0a376c55f0ace159437786f10dda3c2e2bc8f0a98cb3cf45c4806718c92e261eb83d11e7a3d9c1e88f3d07ae2e240ae8c029eb305745e24c4d80ce31325c4cf3d00ce31346338f3d07a20f5c7ac817b17113d661eb8c67093e12d47ac4f6780c62f12371c60b0dc508ae1e1800f045618e27b2c06700c617742eb849c9ec716341a88cde9e7b1cbc6338c011c05348e2ed849c98cf03c4630c4df1d452f0e36a8cf70c82000c0354b8b87a60f645844b15962a31841ef8c64962b0f6c5c54a7587a20f5c1ea8c6681e32c5453a80f1178531be0f68ce698c708141874bc387a20f546378bc318c531be3978a6c98c70f541eb83d10c3a30046334a7581e22c545e1806718c629d463783dd18a23182638c5311e6131b61508d2298c72c541ef83db01e22f0c0338c6514f2314630e8c01818202d42078f55088d2f0e0338bc309ee31b41ef8c7097870f5c1ea84f718e92c560788ea3018202d40338061162a111c5e18c0107a60f644e98c51161114d6032853498032f0c600872f016a03042238c519eaa325a60dc4e719113006033806117eb2c5c1e68b0e978702d4060844709ee01844eb80671626187458f8f55079e2c2a5c9c0171cce2e3e2be861c962b03c40338061162a2e3c5c6cb8d16252e3e58a806700c22c8c58483d9162d2c8e03083cd07a62c3a58ac0f11d46103c3978c96961b0cd409b4b038d520b3256dc15f0376078a3a8c27104ea2b6a39cc27315dd1cbe01180170bd2179c1d940f18ea2019c0308023002e2e3c27a84f916062c540bd8b23079e03c458647178e2e1cbc1c98738971f2e3c1e883dd00ce13d46384b8f8ea213d45c74b918046005c1d9857f075d2e3e0118017171e13e46008b9101e311cc1d980f1075d2e460bd8bf481e315fc0784b8f971e019c031801f002e034c5c98c6318a22f1c239817b037604f409c8315033a2e4460d4b9387ae13e42578c690046005c1d98d95075d2e466eb8d46971f008c00b8b8f08e60ecc1d785e70afe380a5c7c06309ea2f0c0ae8c0095fb2c141e78afc971b2c2c1e78b1e97170f746374a9d8b8a0c2a3a8c75100c2019c54e8b8d171e0f7c27a8b8a8ea31d441eb83d5172213d45c94aa19b46351a3a8c061154201843a883d315451d4603084f5153d1d063a0875099af1bcc3048cd70c1617b437785651e793d8628385248e83157c2b287408a7317742eb84988a6b018412940f1803e005c76a813c81df0a6c02b86591e6e18d429c853501de03c42e64f5f854e1a522a8c62f0c3915362a885d70a992fbe0178d00976f2edc0ae8bee989b3134629c3dd07a2314a626cc4b07ae31326edc00d07852f560d28dda96972d2c5ea81a316992d2e0d2819f16953d760338b8e96e7019c0318ba102b22dca72ec44d1cb93d6e2f786209eb3182c3794f5783d23cda7aac023002e15ec2bc83b099f303040118f528e93070467c4709889611a237ec6fd0e1208143a44ddb8116376c08b4f538af60fca70fc013000a387a7a8c2e306d53d3e32086b307753d362c0861c9e9717f47874e1786de385a7a4c5fd1e912f8e5d58adf02ba2f8a7a4c06700c6113424c4f478b4a15427a2c5f50b1a1882557cb0102be2aba6a6cd4d04653d0e199813c999b0d446664f41832a06ba79fc2c104a53cf6376806700ca3cee283854e9e730eec003806c9e6f0a6c67346338c6608ba79ac5dd0bc20802799c36f079a0eea798c1e91e5f0aa41174f2d88ea04f2795c37707e13ca6263818c9e4f134424d4f25854208ca791c1c502991b5e040856f03da339c11786d70d2e0b2435585989e4307641af47818f023c843b2811110413c8608681130f651e063c087ed021e232278fc56119b53c7622883b09e370e5478cc5010a2d3c5e1c985650a2d3c5628c85c10c0d))) (q (q (ReplayFast.packedGroup 6 0x382e40a8561102538261ca8eb09baf171c2bb4db784320a5237ac0170de91c6e00b871a9b53158c78d4d159a2a15326d1c2b90b7d35662e78d589b3f09940cb80c89b37232471688cc9b2711ac6b3c5cb0615356603180670939345615c85a49a1f239438a88e299f3033c7054cf581a2343a66bc4311d8d330e2ab8eb88ddb033c3764ca380ba3b0a64cc0d31b251a660688698962b03846a5408d8072023253aca75162931d60e18f2898d310847644c678aae3aea632c0371c35318606b8cf498a3106468a4c4d805e328a574c1cf15d11d0601b8740980b0af474f4bfd83aa366a5fdc0fb1c111d0e195874297e303746db46d9819a1b625f5c2fb06892fa62588f4897cf18a464c47458e8a2f6404f4be186ee11e25eec3b108e92f6600d801d17ab09ac06383f297a314dc3194bc9884a0fca5e3c1950e8f135c2f0834a8e8b02e405d826b00520fca39bc43705720322380c5050aed1bee37d87008e6b041c1874733832a2bba37dce35010201fc37d85790afe1cd438a87368df71bec399857b0e8e1d14383c08100fe1c5237dce690df6160c38346fb9c661bea383ce330e691c0671a87008e07158430547018e0215fc3838e330e052f162fd8f0e8cb7196c000800d1d4d2f060798019004e2e8638883b2972705747af4b9181aa18ca5c4c2fb068d2dce1b783be96b709bc35146339c3e18ca5a6c1ed1e492d2e1cb87309693044c3bd84a10f112c8e3b0875d09421daa58cc5630aba159c4d84b178b1a162c4b34b118f52156c3d14b0b9166252c089880c961315542b1856112d52bfe4b28eb712bd1bbe01786ee95fb05cc03c4afb81b2384a57ac04501e605ac09c4af18fb21f741cb87da95df113c26b4ac58bc63674559c50f00551cbe0fb8cc28ddf033474e806a8dd703ec69746e98c5a2e3a372c5ff0a9116860e883568b3f07bc11d44f78b3e031c2d040f185e61732077c5371e5d005e031801701e203bc27b83d507ae2f3227bc06300c22ae41e98aba81df03c400b80ef09ee0f5c27a80630dca1ba40df8bd08dd3018c5d246e587ae018c5d283d707a2018c3748bc500c61b945a446e982c6034c01881a50ddd13de031806101e2005c4e18e0318022aca078c0ef01e2056400b83d707a200c439784f701ce13d460180d30dd61ba2078c72f01de005c0308ac502ae03c2397c4f701de041c771872f1722380a562c4f7096a2b1427b849f19ad1bb601b86ec95db041c7714aeb81ce0a6c5694ae989a2066a56ec5d30b9e1272569c1bb15a51a7e12e869f1acd2b1625b84f68e2f02fc05a833505dd1ba60dd80e70dd2342434181dd034a2d7a375c0d30dca367c374c66118d11b96397871689ef03bc27b8159002e0f441ea810700c601840bf8c610dca3b8c27386e90e121baa372c01707ae0f5463a44f78dca005c0338063092a13dc591872f18a11b96562806101de041c031817f15aa275c00b8b1f079e2c2c38b8a93034a1b92569c0d719ed2b1603080ef02ae2b5255ac1bb028d2a3677183ae8e2f300406080b508221cec22346e3837619be07381468cc3071c0a3438b880a322473083ae86c30b1c1b0405787ba29a200bc71701de019c3308bf10cde2fac00b8c0700ce28841ef86e31809005e03380631742039c0328be7020e2dcc01880570046005c5a6807b019a2a3455a865101160fe41248be11a8e07a4321863519da0e2c08b8bfd08be0eba55ac067169a03340838b7315692a360338b4d019a018c5d0806517ce041c5b9803116962a345fd81c51ebd2a36033834117d22a34139824917c12a36032806717ce07b415080cd1ab20972337c0ef00ce018c3308ba101ce01945f381070e2e2dcc337829b0c8234b4335814517f62a345628b4d16960d047498be8958b03bc38b866100ce2a340ce80631742039c0838b7300ca2f9c33786410cd6051432486a90536035405a8017013609b41af82cc951b019c0318ba101ce041c5b9806517ce19bc3218ced0c9e0354018811708be2a345fe83dd180d2a360338023002e0ebc1fc841101162d3250dc45f022d283e0738da28de706ec06986f28cc32a340dd806300ce06fc5e38a0f0e2e03bc0b18061020e325c27a8a1b02fe1984372c1b50dc92ad60188da895370a7c7124a8d8e2e03bc0b180d300622a34547cda90d052a3638b80ef02c6034c0ee8a1b80ce03bc38b8a1b034a2a346008b5b07ba2d8a546c06713da325c30e84f91d45286e0cf819d017a02d400f8017013a10442048a1b1c0e066a50dc06714362f6437183db17b91c5e033806101de018c4e98ab501ce1c5c5898ad302ae06ec0a38d090d062a3c0678a8c951f01840338063156a06ec0ab89d303ba0694546c6e3151d1d060d280cf01151c5e38b806100ce018c24f80bd003e1d0456284951517139c0cd47178e2e117c033806108ce2c24545810703692a2e011801708220eba3a0c06100ce018c55a815b093e041c569817f033e1b9238bc06100ce018c55a815b093e041c0bf87110dd11bb60d28de28daf00dc0678bd48457177423c40ef8dda3cf4033806101de2b4c03080f195a201841e78ad681df1bb479e806700c203bc57e8afe81df2ba43768f3d18ce03c40338061045603bc58486d7162d1b8e27c86e28daf019c03084f90dae2a3c371c6610c391b5e27c81bf019e00ec30e80bf00ce) (ReplayFast.packedGroup 6 0x96c5ea82910bb2366a380c87d12ee393c4c845759c5a1c042ba898f0b0e15322ecc09717aa0a443a2872f04b63e1c1f0883d17b234e42ec883f131226d40ca81b3072e135c083844908d9176671685770aea20d427e85050b0e06542ec89b09a73391472945d98aa6176426b4bd9812e2f6441e8bd50522096c7c383e11cd634e46eb483d8c4e10941f98029107a09aa6ebc8931312393c4da4d398226096c1f0862d1a72375a735cf8505c638b42ba85771f12161c27e8f5a9c9f081413dc08704f52f6604b8bd505222f640898e4f1c8b127c7c38e4709a63e2a5ecc3e11f0e096c39782e31c5a15d42bb8f890b0e13f43168e450aa52f56012802717a90b8e42588d711860e5c16ac08708010a465ec883307e61ca4652420d85e63e6a04bc097041a39ac17182910e761d1c2ea819707d90a4605c80c705aa0fcc148801d01390b8e1718fa29f570b840814fa98b1e3a9a7d3c3971f213e962e5846c9f470a3c14882171f43037404e48c1917e23047cfc58f19d13e76306849f1b2539ae4d48e6a9f37080c1844f99830e391a7cbc45d0332135a7cac49f08aa25627c9c4251b093e3e1cb83fc9f13235c38088d49cd7096c04b8f8707c211547358f891c5a25dc4a78f8d87260ff27c4c9910e02263c2bb85750bfe13f42e0858709263d6c24f8609132939ae22a8e6b04b6025c7c3820d07c23e247c68f8e9f23044c6b3cd6708d93e3e44f8e2d1f1e0e5c23781131ca620fa7c7c9891e5e206a7c4c4551cd6096c04b8f87041a0f847c48f8d893e3e2e24985cf0e753e2644f8f891f1626d479788309f1715dc2e3846908d60e445854f899306205c797c1131c9d39ae73583e1012e096c7c38f850c5a18742e985cf09263cbc24f8f8911ae3c462b28f109f1315d42bb8e2d0b0e13f428286e511a93e1e1be842d07e53e1646d8e2d11c508360ca84d70ba61cea081c219051d025e0818747032e3e1404b80bf041a0fb61ab8344841b1d1c033806309a6348a04bc10307da1d1c0cb819907de0b941478291012e08340154f8585c610241484f7d889a3df27c1cc7d08ea11dc1bb812100553e062b0856511712f86015813717c13dfe06283569b1311d423b83771b113df620284749ef715842b1896e9e5f3cbc45b4e4d874e39327bcc0f5026d3dd624f8f739ede005c63f870c9edf005c3964713802e1c4a7b6c0c502a535660a884949343009c00e813c8207040c6ac89a09e1f129c3044e13869e0c924d0c265134202647094ed18fa2128c4b749a18046268275dc45700553ae62ee86e49d63044469b4eaf820e0c2a755c2e105293a9e2fb83510c45384e22081b1031e342a687c5ef1d5d26a62f3873a934303041fb499b830e06c24acc5ff0925227e25a85fd092520ce1c28832907b0ab46d1472983fe07c4292410384ca10fc6ac8f5d0206096c1f08729107a227c38a85ef129e159c303489f8e2a267241ecf771966096c1f0899b0e02343c4cb4757896e124a394c9a904ca10fc6ac8f5d0206099c12d83e10eae20f438a85ef113e141c75386091966127c25084a512b220443d287291341227e2f786090942259c2ad8cda907b179c65983e1107a227c2838ea71ca6127c25084a51026256c39587a71343044c22589a0913f17bc30484a10e0225a241ecc9310791d5e133825b07c21d5c38a889f107d343e28386e4990f0d3c311475799660f844de89ad1082112c0898701137611ac24f87570a0e3a9c4b884a30fa6268624a814f0bfe268401549a9887e096c1f089a9119a1c5446749a987c2096c21f8f5d1a1e26a438a8e53094222e24d4c3e104b6343c72984a1116d268e0e580fb033526861c18eba913f044c7b7483386ee148a3e2cc7f113d040e7ae843f04ca3564659825b07c2321c31881030e2a3db475c88331c5a384c4d181131a6e3aac3e34103907a26a47ba8eb11e3e3c3c4d081031a6e176c3e284b7092a05440a7835703360d1a081c9a11a6e1f1425b8495092605440814eb1936a26ac41f844b022611b41ca896e9353238c78f88d6907b23844cd89a9107a26f469b87cf1d5712dc24a8151029e16840cd83470bc2176c2494c8784b6321c30e85cf1d623dcc38a825b1c26096c41981131c5a3b4475589a29eef10c42d24f739eee321c7bd8f7d1ee620c42b08ed11e213dce64381131ef23b447b94f7d935620fc22581131d753dee4d4883d1ef3112c75dced108d53ac66438eb111c617bc7688eba9eef266c7bac99d1e3e26427b9c703134120ce71688329ee3181c2f989069edf3b9448e4f6d9c5a23627b5c5071eb53da6225846c9b6f0b746db4f67889603c27aec6291eb93d9663c82509ebb179430e4f5b8bf6152241ec83d0226266a7a4c58b0b1e25a27a1c02b1e7b0c0c792c4590bc5040e2f081031e493cbe71688b29e4b0d5c1a34f0f822620c2768c49f092539ae2f28e6a828317940a04d599ab2391a764c58b1eb53ac67168eb09d872c5c4b64ebb91c23b4446b4eb99c5a1c544db4eb782263b92758c5750b162362753c3a91b3f088c2944d5987da356431683e11b3e096c7538715002e1caa753c0170e513a7e2e4830a9d3b2104089899e9d27163466f4d5989a60fb430e8d591b3f11046cf4e6984060c3a730c5870b7d38d6089830e9baf375c2354e1f802e1bfa70dc2190a55384e71687151325)) (q (ReplayFast.packedGroup 6 0xc2244fc58b0ae21704311489d868e0d2c15b85a08e531ca413548998406149a444c5070a4d21f616385b290f700ac1808ac490f312c423a487590ea15842b3896090eb26cc2b2896c90e315fc29146058aca1812430c5ff158921664da88539126211e722891c908b15ec30e4837840a1cc2011c0230b8d20c6122854c904b24341a8893490432434722888490370d2c65b8346903315ec2a84817820e1f6a402c47507123c623fdc1071dc91fa62b286068fbb142c10885248fb72a7430440858a16084c2924023810a1ccc2278f9709ae10fc01147d98bfe178a3eac37700a60ec2011c42507e600a4011801d17c212f46c447819dca31fc083849f08ed1d7e483887c8e8f175430e46fb869e0d22366c3970e11183636686ba8a27144c2e645cb876e0c22042c0850b8f10fc04b459380aa0eca2c8c2050aeb398c48644d385e20d1217cc25b05250b8e13583448523081477041418b9e17442a44097884a0fd2042c085012e15ec2be83e11c9205044bb88250aea21f20a0c141012e392404282910af220842be87db040a1fea148c2910282025c2be857b010a15e41f082e305f215d4102857b106d0be62bd8f870af215f41f088811c5a33a443d825b0b0e3d6c2a685df045221541a282f30bee384a171c8790aea25ca148c141010a025c2bd857905220f8443042918afa15e42bd82910a0221c478b886485230f8443088788283025c2be857b1c92021442388bd0fd2021c2bc88c90af622f41f08401072622ba042c0970af63e1c2bc857d07c23924042814110621fc43ef85c7103505062bd85790afa0504171811318c621620a0c98111ae2f64444408587c2050414885d9012e15e42bd8e4905f202140a0861907c220f441784d3106a17ec30787fd05e60c2c19d878089a70f847c38dd685f30a4417c814086471b1c35d42f9810e0f841ff42918282021404b8e49052215e42bd8817040a0c3c40b83e102221d7c17c89110c1a207217ccf9f10310a460428141012e15ec2bc880702260f8441e88750bde172a0a0c14105220f847c74291812e15f42bd8e49010a1f640898ee510a5050604b857d1c9202142bc87dd02260a42042c0970af639247c3857907c202143ea81410bb20f84422857b05f20c8c5e288c48647201445642f98af61bec1f088a719d238b42c385930b22096c3a3854d09a608a417c889f11890be61a88c7f197e0d747818323094a0be45694141917e05043f648459132176442248998af615e446048458af220f446a47d5810a025c2bd857907c222642ec889c810b392404b857d07c215e42bd87d51092021442249919dca24523fdce630ff525d629585250752395243dc8791f3e21ea483c2051cc6241a47dc2e906c9025e21f809690e7080c29246e1893e1b82306c4b90c1920ce088875c900f081471a434d869e0d32402c4a11e211fe615c83448fcf128463f470185d635da236c90b1c8a2202148cee510ad05060438401072222ca04bc291178e11b404b87e9028220cc410414187c2209441e88231f0e33a42c3854d0452335440287f90ff5025e419809708da050443e8977010e0f844c884010726253a0a0c83308da025c1f08f870fce201c0a0870119d105060a08994900f0f8441e880710e633a42c385751f0e25d46ad897a90e73e1c4ca898f125e10941f983851eb639ac48148079f0e0f8443c888110f633a42fd85871a7215223f3c7e7100e21862ba8973040a20de18482f311f5201e41e887910f633a42c3854d100e33544304807845221543fcc2f3197d1f9e45e88c90a023c5c457446d85222f1c7c3809708da1f9c3fc881b0fbe171c41988308b8f08141cb8807107e146c2e384ff08d220dc24f860c900f14742ab851b106e171c7ca84688ff320cc04b8291178e11b43f38f8707c221cc3f383e115e2201c3fc85d9106a20f45e2882e8ff3205c6cd87f90a0208142328e4f85e6361a403cf8707c2393c2ec8807106a20f4212882f07e617ec1c285490ffa39ae2c38ea69c9f3e1c1f0881d102e1094674883d07e6161c40c83851eb52bc61f087d915e20ff2439cbc71bae21ca722c2051cc5375e48885d9107a394c7ca882e9223205c1028c631ca6119c3984873978e1f647c787dc8fcf1f5441983e10fe21f9c3f685d9872e38b42008273169511b6419809708da17641f0811310b221cc0438ee508020e5c488487398c6260242cc1131dca21622ecc3e110660b8a236c8330bb2025c236887302260f842ba8d9b87c220f4631887593063e744bf487382260f844398f8f111620f47ce888690e73e1c1f0887310ee33a441e858710ea356e7ad8d39870a2f22236c46d0bde172c5ecc0871f3238e22e5c1130c120c3c2508205128111b62f7811317b2182418584a10b9611b41cb886697b321cc66d830f061614547d245d98bb220ce4198bc897ab17fc76b483d8a0a163c2b84085810a38b22ecc0970bb11c062c38cd48bb30f8438085d9107a02161cb8ce9054a10045a58087010a07ac6ad8e90907b17641f08f87118233a42c3862d0a9a16fc21280e307e6358c1c1819709ad17661f085d88e0338b42ecc8bf109215d604383fe8523025c5ea82910bb215d43808e4910491c0612d83e11c5a1d144108195036115d62ec809717aa0a4412d883d0e021cbc12d8f8707c215d241ec3e1012e) (ReplayFast.packedGroup 6 0x356c30e833d09f62fcc7b788c10b8e16d46458e3102a6315c62d8b01052e21645dc8081083a340c39848618bfa3672399c44f032a206c01487328043008474d48219dc240147f681ff0bd2211c7268ee3089a332c13b8131024211d419e88210bb60c04677822718ae305c7df83e71fdd20861c488471222208439886fd1f7e081443083e71a2633a2488c8e511a624444624e4d908e17a47268d5b1dc61134665813108ea0cf47b78fd50712218439884f7040a344c62d4e4d8bc211d4726839f1ede34e2802cf5d0b0a07fc20788789fdb12bc0ff47338e6639d673a84da9fd302e405b83569fb7223c10288de9fab2394427901b1175211e42388929f8722ac10288629f7f21dc10288c49c5f10f47174fa3a00a239277bc2571b72094242cc85911c53bbe2ac89ba9dc338ac0ff4d8796123b826aec2fb02660c7465d818f1ab6357423b4989804209aa44dc32b1ca11c0e38188a090a70ac41ab41ff9ca607fa366cff7062d07fe0ff85d505f61b3444d862d108a361c4c488529c930e5c7774d87910226744bd88d11fb6254a4c4c195088a3c32429c98910a614046c3844b1c92393c42e4e498e120e5c7f64d87910a3efc4be489b83fe1b3444d4989918a238c4278fd711a5226e17d82f104ee131480a82771fd113164ce890b133e26342808d870b1633a42628e548d9b18a42ed90188aef233c72a889a83ff07fc74782770aee1b344d5844b13112066064835306d11b360ff8e8f0aee09dc40c86cd1f86251a40cc88512fa2d2c1028fd511a515de0ff8e8f110225ec4ce8277131a0f9c2808953072615dc7d1873084ef139c72441ff9d1e09dc0ff8ef7103209dc0ff8fcd087e3fa6235844b1f863fa280ec895040a23927f4c5011176393c47c4fcd9102234421f899f1f9a254a40cc27703fe206477bd0151339206613b85eb103216440ff85eb103211ac22586311daa104c77b81b49fbf061c2654591a03a220213bc4f31fce405421f8fe71e3613cc7f382771fd216442258469072a25c42c58fde8b2313cc2c888d284ef09dc810c863112a162c753885c88d726b46d4895c84ef3fa4810844b08d20e542358107063a080c65d81871c5209dc4b85021904a24344d6901f8bee1d4a7f4cfe9127940764cf901b12a53f9e4ce888112a6406c4cf862d0af63b547f3501b8ac6162c7f55019896a331a80bc33317cd215642a887ea02b26ac7e1896e9183063c4604fdf9fbe11a428a8feaa0270cdc1b5501186a23aa2777c395128d26264ce8eef1311403e1958366a01b110421c80c89f9f17847e74fb3889a1e023afc75f119933be7d98ceea0171594452500987120ff2803c3c70a9140162b188baa00717fc2f18ab38a1a2aca7f2c2051fc935762288d5ca00306541a34fff873e11e27fdc1071ff51dd666587749fe3162c7f848fb8c5e23ea279c19509e639227fec44d040a3f4e1878309020e17247e984789ff70e2423d44f389e639da6aec20f04363572720ce4108ed3fe62f781330c12127c3884ff7841e086c0154dd786ae0afc15d854c89e3020c20041ff832a0d2c65d881b0e5e06541a581ff00520d1c1aa8e4908aa13c426d8dd701220fca7fac3351ca13fce22b850d0fb13cfe192835d04523cfa7f8c5611fd53c6e78d88949fdf20844694847908e238a7f6ce4512013f561cb8fd49fd33fa42b1892a9e373fb478d886e9fdb158c4374feb9dc216c41378fc89fd33c6c495469f83da0a6434f4fe791a20814731890a9fcb1cc4233830e9fc73bcc1854fe189461c227efc27719d1356e0128d5a812b02540da4ef3820e3bca7eec4df0c493bce2588710865f17f41978ef29b8701446e14fdb840a0e4c3984fd98962331a7ebc3e70bb13f562378b4b020e080c18e46139336333a25cc4b90bfa184a13bc2770ade21f2309c33b0c253f4e1c4851a9fa3162c7e44a9d953a1892766cecd10353f3e726839f1a713f362b182909f97158c2d74fc98a0215ca21ac06708693f1e1f38ce89f8b23d44358e45116d3f0e1ca87089f8304447724d9d9b3a0ec27dfc20516953ef60d781b1009604f27ddc34f04b62faa7dcc1071a6d3ede1988e789f6b0cb473c4fb3885e0fd27d8c3891f5f08742934fad99da1ad26aec02b1aba02fc1ab8bea844b04bc112831c90ab395442a41b3809e06ca7d2c58b1d4d39de1a58e77068d3e8e13984009f3f16342d84f9d855a0d127cdc58b0c413e66163858b0b653e5e21783f2914331fc4504f958af23d827c5c5790a553e2663f889690e715e44394f858722170a7b6c44b19053d6e2c585ae9e2f006c01483ae8b8718242e184689e23087c2954ed7889617e2482c5f30be224121d4c57f003a02541d484148dcf005c3734ed3866a04f26ebc021040209a40644d5d9bae35722c4c5050b1215ca744cec9114639562c58e138bee18826ebc0bf04d5366e1b3824906d136262b388b491c323842b388b69aef34e41a34d5d9a7200ac6adc191103534e61808303005533be65983f51eda127220acd5d08293356156826a822f045c67781dc996f0ddc1f94be18bce0c0428585e297b314142c78e8919bd2bc609381b49367127c23d498187ce20f24bbced306d125ce1f383fc92230f9c38a825b068a0d3c44f4879889a21e2483c1071cd1230606181d505d922f62b38cda8df7096c37d48a78b92)))) (q (q (ReplayFast.packedGroup 6 0x148a7e7c04502793f3671383bd0c1b00340098ce6870b0e1426d84d70a4e0ddc7cb45998c1a166247dc33511f53f1624f8c7e9f7f0154113437b86620dea7dac23901913e6e28683c70a9d0dee2bc821d0fba3254292831b06f6014c08d802a870b177426b84db070a3e5a365c5e10bb6125a272c4e5031619e436543658ea60d3c1b24f838092360a6c3c5011b0e14622a8c57d0aa13dc60318d7701f600aa5c8c29b17213d9e1a385d50c3a160c17644878916121c0fe4d5380b2354a7aac03101d2067c069818b16aa01b2799c1c70cdd3c9620f8f329e3f0ad40644f1b88320dcc1dd4f1181d206e40c54ee1837e3262768c0fb15d13ace04e801d07e5199601886649ceb03742128409013a00741f84e7182ba2eaa726c0d500dd391e666870c9c3710840f48ca49bd734a40364da1866a060a6cec15902ae2b5a6c3cfc90406096c147446b8a0e019c032846a86cb0b041b24d5d8b0208ac2944d5b8aa22ff2371c1570dc5345e04c8e0e9a27160470d46f78afe1bda046c0d1011931960678c64810b16040424cef82b63682663c6311ce12d260878b48998738741dd4ca58a6e345c0774c5b8d26191c0358005045d1d2603e874898af10fc1f94047808e3342627c053197a04e261fc2191ec130ee02983ae982f09941a44c15897a11da609c0c3018a16925c6ca7517192fee1e4859b0dc92e8e06c809e96eb14241d1852296db14ac2928509075d2d662bc8b5787563c425aac6790c852d462a185e29603137c27d4ad582f605e412b49a98af226a254fc0e104ad26260a881828c270eac309491b836a06c407a8ea09223014c09e4483890637f2448c02b032235da1c3c457070d220e2738e4690d717fc79248618af2149242dc1d5068d11062208c3b16ae09cc60a4441888209bc13a8b5488832d441388c128327064c220485985f60c6242ac1cb01f6054a426c3770055211e4238b75153e05745b6484790422ae40b18ba29043055c0ac8ad484bf15bc12f481787060fc2402c43f1ccd16a615f85a88fd310cc1e547278bee1c9a082c45902091dd622e81931cea135426b83f3032632923afc2af0a951c0e1ba82fe8dfb14942ef83168dc314942ef85090a160c7432dc11f00550bfe17e82ff0055184e1d181331e120c7417e802a8b8f31f4015812108ed1646092831e8aef017c32d44c581ee03e42f1446b8bf6153a230c08f0361110622e84d6865f07541ab429186a637aa010c1ff093e118421f86fd00420cbc14888751f8a12847b84291893e18c427d832f09be10fc37e84410aca12842bb829110a9110624f863109f6230421c844108d60da41b384c50bc217542ed861d082606c40da8bfb09320b5c36f44c586d20d1415689891ac911ae21f835319b640342b0872a865f127c31884fb09be10fc37e82fb1f6a1edc19784a1094e1e343dc85f31f350cbe17d8601118210e4220843f0c620cac1b5831706ce358c10183531bd2169436f872b0a9a361a010c1ff093e118421f86fd00420cbc7a589bd133a224c471896f0ac62182197c2fb065e3ed42e3402183fe127c230863109f609dc21f88c109be10e422086fd0b223d2c01082f10baa131430e846b0826184a010c27700421b847e6459183fe127c230863109f609dc21f88c109be10e422086fd05f60cbc01085910dc3061c667846a88c310fc0ff86e108c21d7c381886b094e1dd2381c8210e051d7e0ff849f0dc211846ae875f10ea336a3afc75f19b639142b2856111ed1d7e7c08703893e113440244618dc207fc381875f04ee118478f889088c3140440b85ef0fd2211c2b084a10a023c642308910908f220c7b3885a8fd33c7c426475f8e061b840ff87e90ebe128445b8e451e3e246a3f4c7e91fe212847f288b88fd317bc3f48f8119b51fa63f488468efb1df425388ae908f3914476470385f63edc381476f8ede1284252876c8edf2194253876e8e071c0c37081ff102e129478f8776902f3c7c43f470385f61b840ff8fb70e061ede3db84a1094a1e923dbc94f094e1eda381c7030942129440b47038e06129c80d87b88dc3216437088472042211c7ea8e45123e406c47c49119c9e2142370c6290dc207fa430c2051d6500861a3881b00420d2a42cce2b202e3f9c42c8f1b1125216680b8859123a26f4808893a90b30bec0ff8e2b202e3f9c7db885912e2128c3e948598b163fac2b1892b1f4a23e240cc5ff0a95205e3d3878b1f4a1e52381c92112a23e9447645c79da226720ffc1ff0bd2171c318861d0e0616142f486310c3a113425784fb08ea10f422285bd11823d5440c470383fe171c25786fd8bd218c430e840f1bf1171e0ff86fd0b8e17847f68477102e3b842e381ff0bc23fb423b8131024e11d418185db0e0621161d88375106f12646f984928e07387c7e745c79fda07fc2f487030c5a211439986fd0c023b84771844d199604c423a833d17e60ec42e385bd1916399c661837518ae30fc62c8b0116b2313c06b8ed88e071bf40ff8fed0e06205c38847038dfa3b8438148218aca158443646fd9dc207fc2f48fed104218b442288590bc2176c180847708ea049c0988389198e089c19e8c170dfa3efc7c18c5710c220dc449820511c520de1f388d3106e2212430c19509b5216677081ff0bd2208431688451dc604c47f6844d08ea21841c48ccb0e66) (q (ReplayFast.packedGroup 6 0x373254dc0d51a8d2a3e2c08294951708642c08524942f0e9423a485b839e216a40bc455102d0bd617a830a93c30a9415082991849277e02c80d5053202ca3f0c35b053a355a3efcb991a8d045e07381bb022d1f3e0218ba2809b013473347519dc612bc34cc05308e9145e2c585728a07160461f438f84ea004c003868f0c9e18f404682090a060e3c28b46878afe14aa314c0f501f2135a243cc470a66309a220c42117a110be3148fd8881720fc1f3882c8347068c50b81a513bd068e0d1819f13c10b360f6842119490a0e06781a50e8237840f241e1806601b20c4c63106b217a40418f8315163b8c23984fb085e062439c8487026606c430e840b03c20b346f5836308820ce20f0c6311b361ce431884fb0852014c067835906c608fc19c875104da15f4141868703c202b40dd87770d3200bc67a469995562adc34c8abc8eef0afc2d24687850609b419c80cf0d02193c343808905320a6c0178ae48ea314842078dce8d0f1a1c3548339019e35b2243cf831dc611cc21781890e722a2c1ac85e9090e09b464985830ea21ddc16646a783c21a143534751819e00e4044864d0ca634b434281e1015a06f40dc81bb1ef23a443a8816917620d045df475195620d045554739955e05a40ae8bb8890f409c0c4842f1dc611cc5458f8306b20ce4243863106d63b8c0c4815500a618c42f48315026e00947df85210c390ce619c816902ba2ed219cc3391559121e22082cd859a05a47384441819e36346ab8653015a1a140f0433982be2be2166cadf02be2aa20c4c6310bd2062430e41f3804a04da0c4c48703e60ce41ac8a8b019e0794340864f0cf210bc3188ee308e613ec2148f830bd2103c6d0836b06d20d4c3bb84411b1a1d440c48a9b01ea0d0416687388ea32ed455683d517651106207842903aa1d44223867908e6033c2208341153606245d58aa907aa2ea23bbc053062a148458644418c9e020c1468e0d088202243ef87e1005e162c5714751980238c2255c02f0111110604184410ea22b841ea8c1c890f18c4771847309f6020c0d885e90852368430e8f1303e60ce456383591516033c0f286810c9e1a0c362842f08e23e0c243826d011200bc01c84ab06820a32255c5810afa38f41ac838908be0a0c55284ab117a1f1c39887ce890f18c477185e90c3a300420781210266014c24385211b9a4012243c6311dc611cc27d8083036217a421481cf1b4218747898c0108e207cc19c8ac7151610bc7c183531c5e121a377c2bb04a5121e31885e9010606c430e8f131c7a0d6406781e50d061b1422f8341090e12ac3778cdb0ea30f4c1ef875115ed1bbe45e8776890f020c22086ef154907ce0f980cf15160d640f2802f151d07ce3188ee308e613ec6478375085232ac033833906b22a2c06781e50d02193c34186c51a1210bc2388f83010617a422f8acd03622ae425581f301ca047407b8ab50bc6141c55d85650ec907ce1ba84291956019c02980cf005607cc0dd8abe83e70dd40338053005610a4655848703e62aa46d08738957f051c00180ed0112121c0f98ac104e62afa55ccab9159206ec6d84acd80a603d443d43398672033c1ac8a8b03ca1a0c362845f0952394a19cca8b085e18c4771847309f610a47c185e906721ea46d090128673060c093833910292b1e3188ee308e6306c27d442f8c623b8c23984fb085e03cc0b6c16d1be510be31883670c6211cc27d81d300c610ba39cc0391b1a1ce4044442f8c6211cc27d836b056235f2205c40b085e13447954ac3805e1bca545cee31bd63e0c0ce81a1172e18c41ac85e908e613ec21481d51b4218741a9836b153603d45454aa5819e01ec55c8b1316362be4579805b03761064138829919c90b366cc8053154a00bc06782cd02d20f5456d806b03c62ecc5d78649015a09c458142cd805e033c561806b03c6192405681bb0d522ed45d8827105992b0e0aa815d026e2ed45d883150d362eaa552c02f1b32033c34186870c8a1aa4035816902ba2ec45da827105320b3254dcd99180207540678aa51ef2016c0dd81e30d0619fc3228def081e10a45618e31196e16945638a9b15992e666a482cc954b2e6455283df17353de680c8ac902ba2e626f5c6311c8618c42f484291b420da2586c3b1004e2c326d0c61d081e408a5cbc6311b42403c3188ee308e613ec0ea8da1024604b40ce8f8308be2a2c0d08d2f06b237ac7bc832b172d3de6067815f205136863188ee308e6014c0d080cf1f060d6422f8da11ef2409c1b4836b1b3240ac5528b9920364094323502b8c62409c1b58ee300a6067407a8b0ca04f3b8c239902b081e18c427d84290bd2408e2de80e3088d3de60ce81551ef2408a6d0cee308e6014c0ce8f8306b2117c0a1902701ea368409b50278376050c02981a1019e408c6f5902703c540ae318874ea0532b6c813c6830d8a12a2812c6ad0951408e0d0819d02aa04dc07990191bd540861b984190779406e017806ca03305a40af8aa49bd7033c5648b99005e06ec0ae8deb03c5405e05b80c5088d32de2128cb6a02b021c3bc4fed80323fb2802c05500560e8c7df4f8381c23e0a7f8c6790d013fbe28f8fbe8d3707ac137869a9fdb009c1d846998ade1a627f5c15716693f9e2088afa9f0718c47c184bd066a13ec1b5842900c20b5c27780c88cab1ac432a4fd58b02) (ReplayFast.packedGroup 6 0x6fc0de8b2916822cdc42a815502e205d42468a89167e2cec1ea82cd1a32191479c42cd86822cc434e86a5059a2cbc11f8243165a2ece5d98b32859b12341a08b31167621540b88a8902ea2cfc1ea815500c60b345a28ca117fa0d641b18b3305a216ac70642cd859a31a40038e14977f03bc59d4bb982e22cd25dac53706de10841e14bb383d60976137825c97631a8c353c35b037a1a9a5cec2871a090bde2be82e105ed2b3e5f98acf02c22e725b5c16102ce05a45b54baf9266202408988aa975728cc03a89f897530dbc7464ba3950e29e429b8a40973712140ac8a0a876b01541da4a7b809604fa521c053027d195e1548656947b28f4298853314f528f6521852f14792e662048f86972f013c57b4823869607341a247ef8ece208c08887ee969314544a5431b9fee0c6a589ce6507592be62828ede95d711343ec47db821a1f6a571c5811b6d2b7e17085be95b72cb428a8b38958306840ee4aab9ade31d24bac57f12e9288e2ed831693df08542c8422b874a08ac37b477d8b020eac6cf42f7842a0a3a084c2f702120c2a36cc27f0c7d132e69d86d8822b179c2f581151166155c45a41158bce17ac2b2855f11a9023635986c280eb023408a807508ce132c0888cdb0ef91e366b88f1a8efb17942f387c91e321f423adc40901ba109422344cb95c617ac0bfc4a1094a1dea046c075022a02342f285e919b61eea046c08d00ea041c0b2816715f1023603a85e90bca02340bf84cb02262c8a265c17f0bd617945a4875a82ff17942f584a50222043c3fa408d80ea17a42f58adf02fe02343be417f95be17a43b084a71015023603a8adf0bd204540868ee90f1901d603a8335172d01d608a817f00ea023457b85e90bce0ecc1bb8a5f02aa093c123817114f229f45298a2914822854040841915d502360bf807500ee132c0aa8115093e288c5cb824f049a05c45388a53145228dc50a83cd01ae039c3718a790cda342421384470c9e33b434183f9011a370456d89f5033a27bc04d4a23822a29c40bf8115093e179c2f285e90bd6119c4a988af1242252c78a8aab0406219452f89ef80ee01842e7861b0ba6093c0b88a53051e28a424c849706b610cc53381d51d3505fe560817f022a27bc510c3db14e127be560817f1626055408a80710c8e1ab474b8a7082ff2c4c2f485e7075a10441fc838902aa27bc1ea817f173228844f686430c9e1d020bfc107093e05fc30b8a2293df17a42f383ad0822041c24f817f080a0fe40aa861700e2190432186b30c9e27bc511c48d09f527be4f78741144527be4f68f1b13dd2e662f385e900e201ac1ea80cd14d22c6c4f64b97822a297a58dc41107592c4e08a8b128d6f104435b4a2394423c6c5114b1380622762586c5e70bca17ac46d811310692b0608a89d8957f185c27784fa8997127c56084cb088a175430b861b068a2ae427784ed019235946d144cb893e2afc56084ca957f185c0ea84fa93d7173c2e984968997127c30b84fb088a185c30d8ca10b7e0b646be440b87ce29aa08ac1150996127c20583d307b22c32205c1150816132c24f8ac10bce185c2f4861b13d6119c4a58557129a13ec2778abf1c6127ae4f58b0d8bce17a421f83ad14d2295c19a85ab020e185c30d84fb143e12340bf8a0d049e1b8c2df8a4b0ce62ff43548c6114c527ae56085cf0baa185c30d85d3077212642498151088a27aa08ac4cb093e2b042e785d50c2e186c2e98115088a0ee424c849309de27ae71882d90b7e365c3fc4115881627ac08385e90bd60454233879d115e05940b3810d10162be60da80791389045626585e70bd210fc1d68a69022a059450f4115881617a42f384cb087e0eb44f5849f020e185c2f285eb0ef61e74089811516462b944e880710c8219ac27d8a1f091a1b8c5064ae580f206d24f5c5e70bd220762508af88817132c24f85e70bd22b941e983df07b2207421f83ad14d2274403c89eb020e06d4205481d893e2072585c0491b492bde2f385e91b492afe2ce82d90b7d207622281070bce17a421e843f075a29a44e88abf15f627ac205c43f0c2e179427d8a1f09ce069424d881d081629aa55fcac10c2e186c27d81b5161a12343e782d9030216fc1268abe95cb041c2f285e90bd6254c45d8467022620540da843f0106100c4a344cb893e041c2f285eb15ee2b9426588bb02262c2c40a4b0d8192073c0d74b0b8bca185c27d81af09be139c0c38ccf12b9132e57b8ae508c6127c08385e70c2e17942f584cb11b6044c41a84fb035e137c2738187199e2692265cae5020e185c2f285eb0ac62394089884109f606bc26f84e7030e132c4d64ae58bce17942f48ae495ef179c2f48b0b15ee15942b389929617127c08385e70bd217ac23184a1161a2c2c55c84df09ce06bc7ef8954961b041c30b85eb1f021584089881309f606bc26f84e7030e132c4ad4b03894a1e9c2b087a095f3129c2b287b295ef179c2f48af3929615844a84ae5932a267c2b1895295c717942f58789094622ea570c789040a1f2256fc5e50bd217ac46887bb021a20a2566c82902221fd2564c2f30bee0d4473182031e7d2b1e26f8ccc9583173c2e9806300ce126255fc2b9051d2ae630b84fa956f30cc5dd832118912ad607a8ae89563023c14a4aaf8a0203c2556c2c11b0d2aae1028f149553099c1a54aa58036))) (q (q (ReplayFast.packedGroup 6 0x1e8c12881bb02e22c9a0a5cb43029600740708d8304122ee4593420982960dd459c800508fe2cfc1ec8061086603840648297003a360c1c08b2b02860604126824f066a2b6c2938b3312460d6c59b8ca5168a2cac0dd8247049a2cbc5968bb318e1052e2198061000a1fa40a58b2f01c23ed20a5cb2b0866123459381bb0fd214b4030800501c208245a28ca5166e0c84064814b057219cc598820b99d62d32104cb2b164e06ec35d40c5803a360a002c0c5166600142b58a88818b00145448b430416082429d85ad168a08c42cf8b2f05362cd42cf8b2f018a030c1268b2d03d208bc29685a6846305542cf8b2f053606dc06280b7166a05c45d98b26841302dc2cf8b2f05362d0c0028a890186322c6c18db915b6006c00e802d165a07a4118822f0d1e18f4104826d04de09ac59842318a5a14cc31c420b800a2a2459580d70b3e2cbc14d8b4300ba06dc05b85ab18922cb410581e90a76322c6c18adb1f16007439187a105a21a9435086910daa08bc118852d0c73323459d42d19656035c2cf8b2f053631841688b3703b207340d6880c8a77167c597800515122d0c6248b2d03d20b041288b2b01ae0a6c02e81b7018a02dc0aa8171164e14ec3528c61166e07340ea8b29168201f468f8bb30462106c1178b3b167a14b4739453b8b3e2cbc14d8d090d2208b41908b37039a36aa105c5ab05822d0c0028a890b3e09441058c8b0a7605f47ca8b3f191e0f4c59d420b96862b6c105453b991601240be8b3f07a62cec1ba8ba08417167c5978b2d03d20b04128800515122cac06b829b168602dc59c8041079e0f6459d8b3f02fa360c00e8c8d0a5a08bc34786970d2218f436986a5041615a416883050c020d6419e447d99521b72002cb43000a065e0698b2a800b315c2cf8b2f036e001459d853307ae3f341538b3708fa31a46798072800b167c5978b931682315c0db8197167a02040028e9108fa2cdc65186910a761214593453b854e0c84116800f0c7111f60e88b2b02ba2c9a002c197167a02042cf8b2f17262d0462b81b7017a27740028b451ce22cfc33b8d1100d62ce40168375191e17fc23e853b1a72178a33bc0810b3e2cbc0db86410c8a19dc6518b3703a207345938b291d2a3ca2738c59f165e2e4c5a083df00e61904322866b194631a459b4dab96523a546d54cb38552195a0cbc37d1726031465981971d8d315e06280b701522e4c5a0841f08362cec59e837d1ce20f7459c840518ae111a738c0a917262d0420f8b3b1ce2190420d8b3d06fa01cc0378e91005a00d459c84051d052e4e2cf8b2f036e074c0ea8b2717262cda118c0b10b3e2cbc299841f04622d040e981d5164e0c8459b4e7199fe19dc33580b10b3e2cbc738852d045e003c74b8b270dba2caa74bc1b7018a072c0e98b291682106c59e837d1bdb37b41fb4e718cd602a42cf8b2f036e3a5c59b8e711682074c5938b9397262caa74bc1d1039a2cac5938e950db939c620d8e731679167e5958e710b3e06dc0ae8e9101a62c9c59a81d10396074c11f8243166e2ca45a08b43165a2ccc14e807d0066121459d83d7083e354a6a6c0d71655167e59a82471a9a167c3358c69836e07440e68b271d2a051a2cfc6410b3e39c2378c29f18d1167e5a18ddd018603540398d4707be0f5c5968b3f1676167c2a28b45090a1bc45934e91967e05a45954e658842108c59d847f16811bc67328b2b0de20574738ce0d151139967068a891a9a38be0ae8b2a9c2b187c5a04d4d9a9a2caa6eecce716651bc670681d51682108c0e68b291512034c37887489a9b339c0618b330fbf2a2459b835b053a034c60e8b2d0fbe09b41378b3103ee09aa673c243166931a62d682d08de32a2405382ab053e2cdc59981d1039a2cac5938e9502ba08f45508b2c800b0164154853119ce1b5400286f08d57019c0648e9b052e0aec1588b31165e2ccc0f68d4d045e035434b86ab1bba15bc6348b3c99870f5c05880a7052e0dcc70a852d0b3e2cb40198cc29c2b029c71080331b0d0fa61b883e886472ce41b783229c1b091c59a4dd99bb2052a6f9c3dd1b5f0f2c1ba8b389a9b14cc2988b3b1b5e2d12119c1c500b60c846a68d1f0c721a4400782329a9b00240058d4c9bdf01fc0f68f369bd72d142108423083a2cec5a08b3d09ce32ca6e7cdb103c537360708a889b6f0d8c5fe4db182aa05740a98b2684bb0a6412e4da387ae2d0a6c3cb35047e2cb235dc2a901c21aec59d84271766361c6cfc53116852ece030868f0d263494654814b028e0c8474a8b35166e09340e68e9b165a032459882b11765361e7988a8d98922cb235dc2a90a6e108435d8ecb176a0f0c59e8b3906da10140248a8c8d771ae435d8ca919d6051c6b8c00f045d35be1ea8d6d89ea2cfa6b4c1bd053a1b52150c29b05422ccc6b48b309aaf14cc5a14d49801e08b269dcb330ad7093c59a42cf84de0b3a191c52f16722b6c1e78e8d064615aa67ac173191531be03f8c6e99e32cc41a08b2899cb2ce465bc405196d329603080e11941195e2988c3f0cad31a621680670a623a6c59881ed18da32bc67f826f0c822cb47c38405167238645448c49849a2cd2623cb27091a2d0261fc001001633c234acb271d4a1a52612c2cd1669307611f8b34983712045f9cb3f07a62d0a5e8cb350d3b05c40ba8a8907aa2cfa166cb2b0372) (ReplayFast.packedGroup 6 0x7c0028429165603240dd80e1151205740a48b41020a2ca40808b3b01de2c9c16680e519ee15dc04083d1167a2ce42688c888863007c00280cb1af505262188b2f01de2c9c0e3810116760b346738b33166a3534123823f0a762a24596803300de192c0a48d530d7a14b46ed453b848e2d0c1eb8a8888632cac2188b3302022cec2a38b450a6e03bc59382cd166a15ac069853a8ad7071c13145478332151c5954199820a2ca4013808103322cf22a3c43116660acc33b80ef164e071c16680e519ee05747f5853b849e2a2226ec53704c510c66a680ef164e071c0808b3b059a0f2e6ab8262833310c40cc83f684c7389c30683c2820b007c0778187004e006469c8104845b05743ef410193ba18e40808b2f0a8e14fc79e410181de2c9c08081ed83762caa080c0ef164e04041908b37059a18e429681ed04c6001411686df166508b60778b27045a2a2431c852d059a03946a68b2b02ba36b462d426385620adc5998b311a9a31ba116c10101de2c9c13180050c7207b40778b27165606ec29d852d056208e415b8b33165e2cc46a68dee83db07b4544810101de2c9c1168263966e0c84120ce0d165d08b60f68a89082e007c00280e101920afc6f541ed81de2c9c71781ed015202bc31c852d01de2c9c16680e500e6051c6548c5b165e15145a28b431cca19f20f6c0af01de2c9c0728d80831b03bc593801f000a37a40718b371ac60c845974149859a31e4598807f1aa5040621380ef164e0b340138019000a0f2c2968101151214ec0708b2b1b0606ec11c81551bb22cba080c18d1666009c22c83cb01de2c9c072814908fe2d040e3814d195238bc6a6852d01de2c9c16689dd18b62cbc2cf854502022d1459484230e9105260c68b331a9a009c22c8cab01de2cfc24b8ea5029232a43238dcb168505260778b2701ca11fc752814883af30fc683418d81de2c9c0728027031a0abc15882ad165e2cdc59883cb0a5a3c8c3388b4c831b001436f40ff99ce2cba07ec321045903be16680e5004e03ec594807d01fe075c0778b4505660af45998b2f1a9a017407e8b3b091a2d0466b8b3d18ea106c67e40fd81fe03bc5a282bd165e0ae459881ed059a03f46ab822e81fb03fc0778b45057a2cbc02e80fb16520acc5998d4d03ae031c03e82cd01ca009c34786910cf22b6c68f40ef831a1a3c07f80ef16660abc59782ad166207b45df80ff01de2ccc07d82b1166e03f465a8e14831b03ec59480ff01de2ccc1568b31055e2cbc0f681d7018e0b3407280271a4a19e4131818d0ade2aaa077c241167603bc59780ff018e009c11c83ca848303bc59782411512016407d8b2901fe0aec59b8d4d03ae01f416684210cbe1aa42b5424181fe03bc59782bb056a2cc459b8b2b06b6353434d8241165903be6a681d701f62ca403e84dd1682108c0778a891b3e35347ab8a8c81df075c02e80fb165201f41668d1f1a32197c67585a7167614dc2f180ee8b4f075c2d38b43090a19f61ef8b3e8b4f32cc5a144dd8b4e01746a681d701fe03ec594807d059a197c3548ceb09ba2cdc2b5cb2b18c216b45a144dd856e2cc40f680ef0d25075e07d8b51165103fe59580ff168a169c07d8b29037215ac597805d01f62ca403e82cd003e00140eb80c9019602cc33e84dd167a03940138dec8bc7004c1e144dd81fe2d1420e801f000a075c06480cb0ad62cbc02e80fb165201f407e82cd01ca178c59d8cb509ba2d022f1c0ff168a15ac59785370f7d03fe0eb85e3166e03fc07e80fb004e27742d485a50a5a150459d87bf167a1aec7a98d5a8f7f007c00281d70192032c2b58b2f01f62ca416680e508321efc5a0882b16a306e4595482b98363f323dfc05d00fa13760e180b30cfa31d21decd191e35075e1de856b01f603fc33b8429084a13740eb86d3832e2a220ebcb29084a2cf42148b41098e109c5a281ad0a9a2cac06b8b33165e109c59d85371056075c12587bf05a22cb21dec417059a309421280fb165201f416684170ad62cbc02e80b30cfa1b4c5a28d1f1a32039459e8c75168210cc59d853706e6306c1de46d381ca10dc21886d316812b6e0c684191557130c1fb8b3c8da731d459e46bb89ae0fda349c48d167519de00f8005019634ca31cc0271bf5178e07d834f01fa0d1a2d3c0fd01f6108c2108b41196a2cea2b5c0ff01fa00944ee823b0ad62cec2cfc53f0a8e178a2b5c9dd01fe03f4012823b07022d1429680fb165215ac7068a89084203942128429167a2d045a1837307ae2aac1de456b803e00140648dcd003e001406480cb01fe03f4012823b01f62ca416689dd07022d14210852d00fa2d0c1eb8c251a3914ee00f80e11afd0b36166853b168a0a7c6ee453b852e007c1668027003200944ee8d3908b208ec1c0c53d16a10b36597801f05430aa45a2800508560a82056c0ad05990b4659781e9167603bc349869719521af4210853702aa0f0c1e0801105a2052c5a042d182aa1984593817317e5097e1598d328463034c0b4806c84130a9412f414b9ada0384214814b16762cac030800516860f4c064856b1666035c1048ca5057a0ae459b8b2f166206f41ad853318da1a4c34281e284132d0c59d8b450a5e2ccc03080e1000a032414b82091e3e090411c8b31051a2cb4137886884132d0c59d8b450a5e10845958b3301ae2cbc2a68c491f9a)) (q (ReplayFast.packedGroup 6 0x1bc3208da300e501be0aa8b33000e032c1208a890d662cd434e823f1e362cb459e8d47045a14b45b98ce4801b107c35980070196090454480590786003412f86d4800f03bc0038b3b00ce01bc0568b2f053609045448d4d00b20014213814b1686032415c8b3100fe065c68f8c6f0c8a14b470c8c8f1671065e0a580071676019c213800501920afc0cb414b9686052c59e8081168a001c59d842701de01bc0568b2f053609045448d4d00b2001429886ab166e065c7128d0706a21a843784197966e07140e48c468297001c59d8e730a5a02b40038b3b00de2d140a58b3701de2cbc14d8241151235341198b27090a123459f8b4103922d0c1ef86568297001c59d842701de090454480050d562d0a077cdeb032e2d0403780ad165e0a6c6a682411512052c07781ed166e001c59d80671941065e03780ad165e0a6c6a682411512052c07781ed166e001c59d8067000a108c20d8b45167a0afc68540ef82962c9c0038b3b00ce01bc1208a89000a39945a281971682106c59e8d0b01de2caa0cbc00704c5052e00f800502a602bc0038b3b04822a240378d4d02aa12142468b3f1682108c5a28b4307be365c1058b370d06052c5954007832e02bc003419784822a240378d4d015a2cbc14d8d57059a2d0a003c19700c6066420c841f167a001c5a0419980de02b4597829b1a9a0f2a003c241151200146858d6f00de02b4597829b04822a246a68441168a2d0c15c8533166231b434b8cff0d7a19041df80071c99065e03780ad165e0a6c1208a891a9a2c9c0cb852d03322d145a182cd083e04020ccc06f015a2cbc14d8d4d0331065e03780ad165e0a6c6a68197168a066621084dc832f2c9c03780ad165e09045448b430a660f5c2678b911a7a04060808b40815b02b415a8b31057a2d140378d4d04822a245a185ad183a2cb469581970ade1a9459e8645196e386459c40ad80ca00146858b3d033202b459d419980ca00146bf40ad80ca00140568d7b168102b60328b43083201bc6a6824115120014064842b168a14bc14f8d45015a2cd20cbc299059d02b605681c7164d01be599806f168503fe6d88b2a80df03fc03780050a6214cc5a28b3b056610d2037c241151206640328067032e2cbc59d83d7166a092459681e9006601bc32086b319fe08bc05883c083330abc5a28241151200141688323165e153415482b71aca032459886d3056201fc6368b370d2233fc320832900e605540cc8b271d4a07141908e6503ad0ca61208a8907be2cfc23f8e6519462d02191c2d104822a240028d6307922cec11e8b2d032e0c8a168c2d101fd0c8e1208a8907ae00cc20b832885a30abc5a282411512001415482b71aca2cc43698c6d19fe19041688b3b08420b32168c241151237cc1208a8900de00d46d742b7855209045448005018e105c15b82cd0dbe2cea166c3d70c650ade12086d2855f001408242419a7631241668b4500c2038400282af084e03245968241168616b414b8d4d165614c40f4822f195e1a4413786a51662318415b8b36859b01840708005055e109c0648d4d16560ae415f8b31166e0d6c624869b16590abe0708b2b00c2001459d82af059a2d1421580c9057a0ae415f8b2f16622cdc63686910d4a2d6c54642cd96762d0c2d68c49165a0c8c6458e0d05a10abe0708b4300c20014299852f165e2d1415e8d3284c711fc59d425f837e2caa116c6411a5a02e411f8b2d047631e40f3825d1661082e6a6801f000a1914039815502a63a920f6cb27038a1a520ccc01f000a054a0c6c3d71d1905360df8ec482970d6c0f1410581c6097a080cb2b15120574080810516662cd40a58db7166d052e05480af00ca05267af8b2e8203001408082b31af904160ae80a9015e007c0028065165e2e1400b8b3700e62ff432383590d0a373a080cb2b15122ccc0808b2f020a2a24077822c820b2cac5448101165e03bc0a18417000a13d48068e311b8a15142a18b3b08322cf440b8498820303bc0ae80a9015e02c400f8005170a2cdc5fe83591c62373c6e286850a5a316a077c2bd057e2cbc5c28b36803f001400f802701de2c9c0808b3b020a2ca40a484170842107c20c8b4516822cf426883f1165613d48068b3f057a0acc15f815f165e2ccc59b814b170a2a220a4c105165203bc59382cd01ca007c0028149168205340c68b45033210dc0648d8b01c22cac5998a8902ba2b4a0c6c10116760abc597853702922d040a6843101de2c9c16681ed04c505361578b2f02022cec0778b27059a0fac0a6853b168a14dc1198b37056e2cc463686970d7a3b2c5da8b3d19122ce20a6c0c7055e2cbc0a48b4102022cec0778b2701ca02946a68b33031a0acc156814d168a2cc43398537041514ee1578b2f01de2c9c16680e5057e0ae459b8b31038a0c846b943eb855e2cbc0a48b41020a2ca40778b27059a03942688b3d010214ec1f58b45057e2cdc0e28d5e87d714ec0828b2902922d042688b3d09860abc5978101167603bc59382cd0a6e08cc1f58b370ade0adc598453b818e05245a080ef164e03940528d4d1666063415982ad029a2d14598866d0d82151a157c53b056a2cc403f82cd055e2ccc6a680ef164e016c15d8b37038a347c68480e5165633dc36e8feb048e2a222a3c1051652040459d84c309a2314459e453b82922d0421880ef164e) (ReplayFast.packedGroup 6 0x13b427d4703802e391a378c15f152d1b76013801d027d1b4e3f485388d8b1a0c6848db28197032c3d881130efd1b0e2268c9108e91b063608acd021e043446846c18f761dac08987888d77177c40c46b79f023e8a153cb771b3a2e92151c2a705463082355c2191f151a9e08e812b005518e60dc8638865b06e419642af806a0aba07ec2a701f91a762f48aea8d3701fc4ef407381aa01ca32bc0250cad0086288802083ff14440ff46978c6213ea116c62f045905262ff81488d2b05e46a5400981c60022349c33113dd07d60fa8fee8d2312dc55f468f819a406a33ec5ff1f3519de0cf8f108ce711343a8467181ba1ada023c061008d19b60738cee8ccb12f4663465780321dd20adc15b104119562c08faa8c93113466584d5033518f60288cd08c73033c560463382ee2c520a2cd090d2235240a244ab84e212aa1bcc04919163f9c2088d0504320ec41d683791c7918560e68e9a8c230ae471b449b9106126a306c0d11a1a0222302c3cf1751178e2ab89668b5f12c40b686108ad715742b545918bce3bb22a4c5071e76152415e83ea898313042c845a98c6239ba2d3c5830e9d130626088e119b515ae2c685ae8a6f179c7a644c18982238c2b585370c5a13ea260c5a70f0a07b626081ec8b4f22dc74788e3094e1f122c8ce8f11c515de0c388828ad7127c3e241d78422075a2a3c5e90e7514ee1c48e8a8a6f14dc45b8e8f11c617bc4d4860511ad14de45b843f118613d474788e30c5a129c2508785119a113466585e908ea1fc41c48e8b171e212a206c0d70819040e2c082dd0205137611d8c790689133e26789bb0b1e26f2267c58b0b1a26e21c7cbf9177a0574583420780f601640668bee80bb07a402e8275007201ec347838f0c9e18f431a8d8d0212081a13ec08704f912ee3188ed4895332dc7034493893203cc41b449180a611cc65e813c88fb2f945d6815d15cd08ee15d823a888307341ab4435897618520b6c44d0e2211d402983b1004e0dd4249816d093110c601d839b0caa022a20bc8a70a3110363538c6087d710dc2d243cb929612943d043c382ba057c54943c1837607721d3c1651b810cb60b18f548653189c56f432380ce1c0a18dc05313420eca168c01b004a04e2167c02500523c5c4ba83b2859b04bc08f8ab2856f0c5475042b58fde0ad408781130f050ad63da810d119502a625486c30d8a1acc34183bb015e02a40ee408d883e0eec04684a8855f0f6c7708d2904610a86074866484c706c402581ae84bf03e475d425d89da109c24a42418c5a0cb47a84233866204b423b85e108a2114c18d422f9b0a16a41a2422d8afa1d3a10bc0f50335082e0258fa083f7012c04e4007800e2c640fd85650abe26ba0fdcb19136e144458c8eee83df05e458a41ed8c4e3b6a0f1c3310b21075e6a88526838f15ec39d41c58afa085c7554199825e002a0cbc5270bbe0c720a5c3a708f1052628690068203160c14a40ff804e007409b40ef81de043c08887f281df209c08688ce8197032c40f810d118d032e08781110fd502d62be8583088d02c61f384cc815b1ce4567406f889a285a016c4b30e21007e2c0852880270e241f08d16801b07340d64009856616e4177400795fe319c5848970800b1034346400180122cbc6738009165e0034593824115122cac0ae80010162001c0658b33053200145988b3b168631e4661852d167a385c67240098002001c05a82a0800b000414c8b31053e2d1414d8c81165d0006000824100262cf4595802d167600345938a89000a2cbc00486410cd633fc739852d1ae21b72009c00d164e090420e841b003d00265958005165e00345938241151205740038001005a2cec065806b0012000c59c8c8f0a5a11f462d40059b0e00345938241151205740378b33000e032c6a386411a5a004c0028b3080271924354806f166600040168b3b000e032c6408b45168616b43788c6106b2004a037c0e3000d00b60068b270482108420f801f82022d12005c2fb063900160f5825c800300345938241151238bc000800500fe01f46784005801a2c9c0038b2b0376032c1208a8900b22f0a000c00d164e001c065824115122cdc0e28b2b02ba05246ee8007019609045448059001a2c9c59b81c50002347c3488d09000a2cbc19080fd001e3c8a002c00d164e2cdc0e282411512016400380cb00021b543208009167200140168033165a07bc00380b9016a0904544801f047614b4015884d06ea2cf459d8d45168500160068b27166e07141208a8900b2001c0658001003e001407f8d0080130904544803500dd000659b800d164e00040058009165a01bc3208cff01fa3074597406f800e032c1208a89003e001407f806a80132cac1208a8900120034593800701960574550400d800e038c0068b3b090a2cfc1208a8900de0f7c5a1406f801a2cec242824115122ccc1058683001a2cec2468b41090a2cfc59982411512001c0658b2b02d206fc0f1835906b6004e7f48b36801b2ccc0378b2f053602b432086b319fe00346ab822f00260efa006c0ad0c822ccc0378b2f0536090454483d5167e355c240800d168102b61208a89000e032c00f800502a605545e8807280df007c0028153000e02e4120800513ba01bc59d84850912124424681fb168230145a2861f166e36fc0c2406f82aa001c06582411512))))) (q (q (q (ReplayFast.packedGroup 6 0x1f62373c45711c11a4e17d8cb10656086c65d885908d703d409c432599b6001c47881290d261b9c72983250bd2127c279844d1dc619cc6fc85ff08d6212c01280f510350c964b185ef064a0cd43188367069e1d4c4b046e78252336c0038e530dce17a424f85a919260cd42268ee30ce637e42ff8121081e2112373c49f064a1b3619a85a88d270b7472986930c621bfc7d988b28d270c94332c3350e25144e17d832b1cd913ce19a866482531b9c0948ee9000e144c36684f30d6d144e49188b309e70d441798abe825304a449186cd19b504a627986e70a26336c0038e0b0ac204a411987a70c4b0764781412986a217cc349833110b2329c31286090252046c10788c309be127c12f83c712b1144e1a8896319b6144c75488668a27001c17d85eb0e36085463f800b152e0c92279c75109e6336c00385e9089a332c7718673095e17fc0908f2d09260f1c43d44f38ea213cc37382770be6336c0038af30ac21adc366895b05e60d44289411782ae045a3a8c2fb09e62c9c0998e3f0ea2085423b849f03fd2c9e17d86e719b63edc349c32518fd13ce373892309e61a4c45947fb8ff63b8a349c2f306a23ba455f800689e73fe417d86e712460d444a5869309e62552349c9631d521a4c4334b1989be390a584c4af1bf11e16273878496070d3c1b44aff893e18b456d47058c5a1c12575c4af0d2d2b7e0da86e9038e013256dcfdd09f52b3e7578ee28e0b1c1427d46e78dce23c2566c63106d1144e22583270a251b9e3738cda8deb162c37a4ac591da12943c54ac1893e16a62d48696957f394c193c49f04510c965818af2845317dc31284df064a0c9c31182290286161c3d84ab78dce23c2559c9511242404443246f380661bca556c5e90e42127c0f24aab916a39144344233897a08ca550ce45117526ce1c4810713652a5e09a8123152711344704a8d8172381216fc2d305be0322544c0b9057a360c12941e58266079423d847700aa3c724f7c13310b10ce619c8bec93bf08dc79a49dd84aa094406f8d829383073480b8413036125d60e681ae90671c7441948cb85a20c723f8c2e71195005e00b87f08e6f005c39b443b802e10ea3f9c0170fe518f600b863c8ea3005c3a846a7802e1a9a3bfc0170efd185600b86148b53005c2d44701802e1c02119c01704650b3e00b82ce84bf005c12f48e3802e2aca470c01720050b3600b82cc91af005c6854105802e0412466c0171aa1232e00b8d7886f7005c1bd4891802e2242370c0170dc1213600b884c8523005c14845c7802e171a17fc01705fd184e00b8612918f005c80648c3802e3fda45bc0171a71229e00b8d7690f7005c43d4875802e25d2425c017158920ae00b8d649043005c74d4665802e1992172c01705c91dee00b8e308e5b005c650472b802e37a216dc01705b5032600b80c88057005c0154725802e31f2390c6e903fd1c76089810f0ef51c6e17d83311cd91a4e10a869300163ee43d047178bd6071a20bc205082d1c3616e81008dff0cac16e836a8dfb160c04c82928deb2ab42d846e791ee158447c46cd9252158449543298afa0ca232dc331194d121e4a98e4912c911ae18182fb026d0c8622d84d48443046c0ebc0170d99030600b81d680cf005c5e38e5704ce0c82031c39f08e9018600b812f0cb5005e0338017066e005c77a8066802f3dcc033863100c217a400b80c1093e36846fc406184421b9c7b786f500c6018423580ac844312dc0338335090d019611085810df9005e032806104ae005c7b7870d0dea17a463f849f1d4637e46008c968deb019c00b871b066a0cac373870d0dfe3ac4773871d04ee1bd2389c63106d5079609988171c7d077e0ae8157138102960f280a503bd121e031806103050fc626183f0817f130c0c540bd8c821acc6f24067890e02f400b8067066602fc3964067817a019c19e8e1f17d21c6c00b870d00ce3f0437346f987c2381a29ac1111acd019e05e801700ce0cec3964067817a1c5c00b870d0a6a02f400b870d0e261be403380630492218463f849f0a711be600b8721002e01940308e630406081412982e10df11c5e1988e1e8e27005c38685f30e561c4c72d87208e2702f400b870d0662387c10680bd002e1c342f98607002e1cac03280610ab6094c39285030e2d14d610685348203026408045138a2611a2381c1bf03b9183e17d9000817b02f4243c7131d46137c38140bd817a3dd2235c017017f3f1438640bd817e02f41ab8713002e183c03380650e1a1c841a8846b090e2082307c06700ca20ac00b870d0e560d4431388210c1e17ec243c4870e4920ae2d5882b002e1c343928555104120ae06080bf00ce01942fd8f46904301940318ab68367014c0d9481f899e317a40bc5e108ed10ee21d8d548fe7179c5f08f428fe317a426284710c791fbe30d86170b7d1fae43a89b51ef626f23f4c08700011f7e1d983af0d1315fc7b0439d8d6a1a241ce46a580be108468d445d88ce00fc1ce432188ba116c015414586421a8c14e81450d491f1633b8b550ee91efe0b08c0c8f63327c40c47878046392a369c6d3193d1e1622a84968f0703bc3b481130f0d1dfe69c8e768e9f01b43a786408eeb00c4069816300d501fe03f82991a3d1d462f0845108a63fdc71f46f7942e177437b474f8cd61b8a3a4c21905c23e2c33882948e73) (q (ReplayFast.packedGroup 6 0x46a35bcffd112d166e42f8e450d6d083610685670aca008c2cd84a70ee21e3a2cdc0230ee2166a3c7c7c70466244c7d988d88ee3141c2ff844d095e19cc6fc83a30fe5184e10e861315e5078e10e81e28e872bcc3a18cdd07460bf4192459b841a159c2b288fa841b008c106862d0afa0b842df859b0b3a1114064869389de390a2a4c5e91525102e353802c841b008c10680179e1615e45ba8f950a0e17fc00b8ee2841b008c10689630816127c21f85ff089a3b8c3ec83c70925102e2b2820d004631fc4b1878f048317bc787420d804608342b282331ca60f64253843f0ee21d9474587aa841b394c1ec8565041a21243f68e8b087e22fa106c5651ca60f64011843f1f66215c3fe8e8b11f9008e01185030d26090420588ed1566008c106821d0d110836120840b11da22bc10682410816219445788ed05e6008c4448f61071215fc2a4879b0615152649f8e8b1015102e01182410d26159c205821d121217cc43f854903c63c3c3dc45498ace08747b0857f12f2141c7d783891d16209a205c2410d26159c48488cf041a008c34982410ace242443f88891ec20e2430c857f12f23a2c4138c7f093e17fc4ac84fb18760dd42a442418046102c10e82410816008c28385e711123d842bf8f1700160bec0cc86fe8483102c011821d0f3e0904349840b004622247b083890afe1ecc3db85c3094a0cc44018ac48f6f008c4448693062e0c7c51185e100a6379c19185490ead1ece43688130ef625123cfc40b00460874344840a821f043c000477b92da0b541f083e71c0e256a120c40b0046087401184a104811a261958ca68a470874344440b8d26148c3cf87b70ef6008c34985230f3e1ecc20587d705e6398c1858203020e256444448038ede40443ca47d791ea21447cc88e68817127c47b840b12511dee3cf877b1f111ece3d987b79086229444b901111711ece3ae820311120e247c8880310261f5c80887f68f3f1e7c3498567094222823cfc4a10ef7008c63d820304811c1609d80008a47148c250849f00461c143bd879f0d9a05fa3cfc20d11120e246b3879b820e25623bdcac5066a2b02382c5230942180c34980230e0a13040bf88b90c620cd473d87528e0b128438282030ebb38d473187f68e0b128424f88891ec20e2430c8f91102620445808ec88a471c1434980230a0e1d742f38c7f11ee148c2908c928a4731fc2f788f50a4618643a9834f1b351d7634985670046141c2e18389072221c463f88fe8e0b008c120c24111111a4e4d4802288170bcc59f43cb97d632ec0e68dd684830e242e1422991da398c45741258bd6049456f81e282372b3434b835306aa1dea011c11b0046394c24f8601045220741e5816d129612943d082410e0a240a1e5c71b0f6508a62f586010aca1ba40b640238452046c72983cb0f6e1804349856502da2b142be862d087e0bcc1d6840b127e0b842df85870b36167422280c909de008c7038fc71291102e2528eeb0eba1e6c13b86e9072e025c205879e864f3f044594229823618047298327045205b42b384a1132508a6193881d093e3fd44818351119208a445948c986a2127c25088c8920724bc2508922903b23c42508902864f18042b2816d05c215f431685bf0b36167422286e90d22032208dc11b064e394c40e8601093e17bc0b68ac50c5a097c3cb892115b70d4456d4797893e18040b684a50e0a1e5a5a0c8c30015211605c82391ded046e19383310bd60bec6538859041e086c08d88e30dfd0c9e1938e53108a0f2e3d983ca908b1dbc34985651c8a2b12193c327069e394c24f8845168222cc11488f09683127c1a784a112062326464822985e608a2422c6010aca21147fa816c91f731fc4894327864e23ec72986930ede2b1472283ca924f2cf472288651d6e1f5a47dc3270aca394c3d9c4a709421eca193c6011ca62d040b688fb108a22cc478892305e60d4419348458c0205b424f8b43108a1adc382c3510e09211624f82f3167e211442f8fe5124d2d0e44b88ed11ea3f944284b41893e15942b384a1120623244c982f311f6211459fc35104512cf644b87f711e223b4403885096770e8c2e34b398abe156c4364b1196221e9a59bc0bb05dd2cd61d08870898b131409c48758afe21d2599c55b0ace249246ec8dd0ab6362246ec8b90abe2372579c21d15e52c9e593847508a2114c10f4b3185ba1c4a597c5811925087e10f821100552cb67b087dd043e00aa595c725157d2ca61b3872b09f52c9e29385dd08e92bce29381970a12142c1924abf8d4e305255bc3a51cfa285a54bc62f0b2121d629583a110e91b4e28486d292c717a43168127097a11ec5c789599a0a06d24abc5d91fae0f84703895691531c04129484b8032027a34cc477064b04d4192450d8bba143434c8bdc8a7f177429f849c8fb319cc3ec469382fe1a4a34cc69908ed21164908565125d1e5e3cb85650f291f661d88df88ea3322c12946b7a01622a2349c8af0aca23222b0c3e11c95144e0ea80c8864b048c015416d99b62adc1928129000e097c35b856102da3914436416d8252336c16e8ab7064a001c12f86b705e61584318851312a217a464287130bfe12bc0b645138d6e158477588130e260cd43d381111a6e09dc4ad425f8656216417d8cb1041e086c28985eb04be1bfc47082cd0246046c34946ff84be) (ReplayFast.packedGroup 6 0x3bc3dc45a58e3a20cc3f242258af20894370459b874a1a1a0a5c5e10295088617d82208abf141c369416d8c0205b229fc5d70a7d156e25786c2895703342554557804e195a2a3c509166913962288ffe859f17f42d741c383861392150c01b059d059e0b382a08a1b035c6b444a581ae2ec2220c57d0a8d0fb608f82cd0dfe110447042ff90460fb217ec5eb089a3b8c339812311c1083601383c70419052e17e832502960bfa1b2c58b06ca16c2250c01719b5114e19585e108a611440eb436385ae0d8c171446385222b3211bc2370dfd0886198822110b10056363801488931104392427d858e09f2220c26713bd0dee21585a4863b06440154307859a1bfa0e2c0930389079634681b483c7079410d820f03c5083622b883683cb0c5c18f812f05fd078e03082ff063105fe0ea81d10929053e17d8ca7029e110465d414f85f6329c71b834480cb0bf446540238bc2135200bc601002e008c0bf800703ca053c2c0808500ca2a2c64a83310bbe14241c48b111cbe041c192820d094a11ba0a7c01702fe07940118601000e053c0f18b110c260834252859a829f05fc0f2801708c60c1c2ad8b3902fe079400b8023029e25140438601000e087418e8929194e002c1988107162207640d4431d83ca008c00b860102fe001c66e85df1f621dea0a7c50d0be61804003821d0afe1a1c43a83a50a4a083463f873f029d0c1e00b81e502fe14342f98601000e008c4b4830716221cfc4a68743162e3a9c59943078c02001c119c21d0cb507962b3817f0abe005c48b802303ca265c1198ead0f9507962b3817f0abe005c0118601000e07944c284a11f0907962b3855f122e087434383a50fce265a0bfc0230bd6005c117817f060e071c4d48449024a226c18e855718fe127c3cb81e512950c764d4895f0f462ab40ff84a512990c1e00b802302fe10fc18385790fba087443085dd0a12177c1bd85c30be2325418e83251c810c7628485df18760c722e1c8f30f4631fc252849f0d322532183c17f002e008c11785e3089210fc316830705f6257c434894312ae253463f849f1bf23b8c34984a9154a085c40d43078a0a163c7678fbb0ae505fe00b8023045e05fc1838579043a1b8443085df04490c1e2b280170abe008c117890f02fe04943a4422f8afa0bdc10a82e118f20a541298251066201e20bfc17f0046180c2bc8b750fba0c94771417f8abe008c00b817f0af2087464a88610712177c1bd8307045d043e043810e860f128425387b4845f18242e1890482ff10fc2af8565002e263c417888712fe0e440bf4229832206ba0a7cb11093e053a011c023060e08a400b850d1f662372114c229045e0c1c01188ad002e22d42ab88b30be21304304849f164e12a44c088b0845f0c1c1148017116a155c459857900461d3455b4229845e08a2224c8f10aae23ca114c0230d6e008c18380170bc608a42ab84488bc7005c2f189608ebb21cc73146b78af2151a224c8f105e617e4224878085ab0e2416a4307802e15942af830711ba26a446a43078abe159c0118017060e245c2f986b70c12129c66587ca8d6f005c2af8567060e245c2b289af00461adc54585dd0f011ade00b855f0ace0c1c41c8565135e008c44686b7093e0f645938e8b074a261235bc5670abe0c1c00b86b6860f26a4183802312c6157c2b28017121e1d2675687c2860f008c3a483070abe159400b8fb3121d1d2601180170c0615e421f874916ae2dd42af83d9094e1f743928abf0ece1eb474587728e93005c011860318fe15e45ab8b750abe1ffc3ee8725157e1e4425387da8c07157c2b28017110e20bc72983d9087e05fe745897e8047005c300802302fe180c0b688dd0a1a083410c874908c6045416082dd0eba156c4b689291e923a9a3aec0170a1a34d449241158b0204523a4c0171d6e14320a7c14f0da5180e011822f8afa005c316873b05c217542df843d045d0c1e2be874882ff005c2b3855f02fe265c25086b682ff008c00b83071a1e05fa183c57d0abe159430183070e92263a301c57d0abe15943a488d4860f15f43a484a10abe1594797882e82ff15f42af8565131e0b8410c811582020a540498b6c8047005c011817f022a237445a873b0aae15e4459417f82fe394c24f8023002e1804183850d041a0bcc2528b110d9a180c2ad896d04ee3b5c4ad460392d221a48088924860f005c0bf862d0b22008c21f82770452155c4b0894113022552114c8f31556257a0bfce530046005c11484c111ba22d4457889702fe3fd47d488a48453008c00b82290a1a083475b84628453008c7298603002e10fc183894d11da08a42ab820312963e2c2bc8a9716da24840248ac8860f0c1c59e89271d6e2032011c0170aca159c2af80230942263c4d489968047005c01185670abe1ade63f89168047157c2b280170c5a16440114463901e156c40943078eba080c7c58861071213f46b38463060e17322cdcc7f0a1b23cc2ad88f6841b25342ad8950804731fc4874017802e083401185e90c021ba4281816c802f008c10680170c021dc40b6411b8746330200bc11b002e008a08dc0231ca6127c21f850d02360bec34e411b82360834729849f0c0618b401186b70b362b6c491459b80460834316811b1ca6127c30186b715b6166a35bc8f10d6e214208dc0230bd2324c729849f0b76))) (q (q (ReplayFast.packedGroup 6 0xb3440c412380ee048c126800b00ee18cc091c197042a002c03b8123032e085409783110bd60fb20cbc123032e097c2f582fb0016083c10d8cbb0bc606443734197824604bc03b8311062a097c2f582cd032e08dc129419781c637fc7ce82ee8247048c10a800b032e01dc18882fc8247075c0cb8077066217fc77184af089a19cc24983150622048c10042d1926e0d4448a4269818e0884171420186ea097c2f5887b04f6167c4718cab040209a459b825283c725c449588f91f4a25ba0ebcb09032f128403b83310666097c2f582fb032e002c10782150436092411f8cbb03ae0eb46d284391a2a0f2a0ebc85503ae0e1c0eb877309fa0a9c3f5878f03c60d3c1a2825b08d20f142b941e383c626dc7548936832f0bec12f807706660cc425081d70bd60c54346814f0bfe065c16884f9190a0c9480b8bc9068e381c10b42d18bfe114c168868d0cae1e141e483f7080e0d1c23582170096383c80b44079fd20c9405a8e0f192e012c64f86fe832f0b4440d80f5032e380c2c284071c0e115c06181cd05c5065e235804b01ea114c0a781d70f0a115c23b8197070f0e1c3e987990ef20b1c09a8c40832f0ce40cb44698ac624f41a8891e83c7158c0f14465906a3c8449b43c5878a26da19cc4a70946242c3128932832f2f8c0cb833904ea21743f1862510c50e1e3e483950f75075e0eb8742864b3fa4190c221088d0c66250865a862f18cc00542a7854e1d84551427b864a2d02119c02708ad078e4208f211279053e34686c2824b06943b5407784be17ac03b81e30dd2053c17d8ca705b202e4107812504f60c620a5c14b0f260d443cc41e383c60bec653885900ee39e4229825f043a080c73689ef0942053c05c827b17ce001c18b823284fb031c3bb87f884671f4c3e487bb1d6a1d0a0f1c0770bd60bec653885903c6086c08f86e68443031c7bf412988de119423440ad85660bba03bc2fb0bd602b411081291bfa0dfc03b80270e36097c0a780c308ae122c26a412980ee02b4110802705f6097c25b8e0708ae216c6ac407780ee02b411080270e360bec12f83ef029e030c22b4077815a088417d85eb00ee37f434481290c5a122c27d4129815a01dc17d822106fa009c29f4077815a08cc66483ad0442216417d825f0d1201dc0b580270a7212541c3885b15d239da03bc0ad044200a417d871b00ee04a426e8689087a095c4c487008253097c369854d0472053a03bc0ad046633241d68ca704061c6c12f80771cfe04a203bc221004e08cc38d82fb04be17ac13e865700ee405c2238457084a10a4190427d8b0a380a094c12910de20544a3892b04fa25c2369c59d029d1ade2c5899e8977001c40f4323864612ec4ca451d8a3a1cc43f54689896e02b22b3c4a1099e24e4753891889770e441ca898286470e4c1ca897a82971f4c74987cc815b12ec0564135826a1d32056c2fb10b2114c653821b04be0c8c05681390d1a03d473b885b029514fe12f90171c0e115a0ebc81503ae3c84495432385f62164653821b1cda12bc09c80f519750c6612b884509b9075e094892b06a223e20a5c5eb0d96327c24a81d710d637ea09ac5670aca1f1a056c0ad1cda3be42f085db026a12bc23a8323092502b625780ad102e0c62056c123095e2f9c5848389029614fc05684a10ef21dac74587ae8a7f36d4349862d202d052e1cf814a8977038413d4477818602dc1774457833639da229c8551a820d1a1e2c58b13690cae0b48bf6863f14fc3b94317960a2fdc0ae8bba86270e5c3dd425f84be0cac23b827b056312dc2d4427b9b72360c022831e84bf097c1958e590e2617ac64985bd1382097c19587131cb20ac42d484b703c611dc13d802708ae032466e815309da0f14691427b84be0cac3898e59056216a425b8e2b03c611dc01384570192054c27683c5093a231c46b85d7075a0e1a12fc32b0e260ba434482150c620cac1b5825f0656216212fc68906560874229825f075a103c25d425f865618c412f84b71651097e19586890f06114c16b821d00a20c4c693820317ce0d6418b813901ea1dbc12f83550696001c12d827b0dbe1c7435b86d30dc22a5456b81a115951e3e44585631129114e31885eb095e114c257877e8f070cac72c4781899e317238ec71d16091dfe27d80e30b7a10a4223477b88e6313a087c815128e254c3d4810f10dd0b6e27784ed05b50a9e153816302ba2dba32bcb8d14ea2e2c32b44a79646128c25388288ee721ac373802a8edf0d4c1aa88c68ed31dbc44084a30ef11d9e01383b28ecb300c7ac8b0e8787060403c4197968e0f0c5a740618a4e065c285850900c11d866ce8aba84f705b4437894704f620523a6c7d30ac61f223a4cf491d851d0e0b687a88e7f1cfc298853318a91cfe615852f18691c766298bb68dc30f741e88c0717be377c5b146d38ed21d943b58e090ec11b1e6058b1f02ba2f32361c05307651ade6018bdb16be377c587469998222d4c1398c208d1b009c00e81388cb7133c27b8c768caf29d45fa44778c623362229c45308ea11dc1cf81230297052c0eb4317862e0c640288c9a8c130e4474544a989522c22301c4b31bf10b961728ab10191178e44885e3005517ce283869c8be304c409088cc8bc706444ba877e8b87140c10c85811eca0a3a2d7c21d10c214242bc8c950e2e30ec00540ef8f06) (ReplayFast.packedGroup 6 0x24642248fc10f99112625b86cc823f0e2408f87cc88733a7c2b944158016237a203cd95004226c21fbc4a10d810fb6400811312150fae00584c08797322c0c08119809e322c20886711a0a046409383ad119a2a2a1e2c6e9202d0bfe2148512846b11cc48841f9846a07e417f41f3803607ca1d9c3350e5639621c3c3b9070e0914125873f183230cc70d8c5c870f2c1c2978b048703128448f436b81d20d8626381c2859b0b34427433b83aa208219cc33b0672005c4b8433b8672336c4b84339867212e43d3433991ee002c45c8fc11dca3bcc4a84333866e3942134c33b04d1088e111821300550cc602f80810832347a18fc1b5036203d47e7416182be058456b41f183e2002c1134317840a0c5a18cc6311b290c5e00588a2851701341458c9686230f5c2b64307806238820adc84716d60c1c0ad8165154d0c1e5b586f115310bf600c876685ef2b843bc42e5804a006411342b59856107c61840ef81de163415a411b897a2cac392811a85c712bc03740a181421de216ac973134d02863d7813b0d8202843f4876a85a32664089883a859b220408987e284fb162c7e540139e32004c2b840ff81fe139213dc131036611e2134c4bf193902561d986c3012908e60c8834a846f0b74119c33506d508be6cc86eb035d08a62ff8eb90939089611e8818843b2a947df421b81c2111a060c01b0181018e2288062842b0acc544420f801636f2065c19d0195082e1c48b0884030d040d841e98c6232b20f1c55f10c1075e2ee85f108f1071616e85c2832f171c0158473045105fe3be8b3a829f007c2f88d5c82973d6c47a412f85aa2c22094c4cb1be1048e3e083e70f5d047e259847a81fb15f4172407792f60f9c4ce40658e4a305202ec323090d003620a804b1ad5002e005805d001a08ba005c2fb00ba0194005821d0449002e12f80770666017403285eb001a048c390849f01fa047c005821b100a06d208fc05d0e2e18b400682fb00ee097c2f583150efe047c0a58252824712844da89b1122a3ea449b410f9cee05fc1a34065801a0bec02e807704be03f4032821d0af21f7408f406580ee017407e800d04be0cc417d83330e2e01941018315041e358409281d71dc6128408783ad0cae0c8c24f84a1024604bc09482d108c9019602e8717001a0bec03b833104be047c0328aa51611052e63c81e8823f13741348125115103f61268316801b0bec02e85eb01fa003410a81c504660c1c005400d80ba17ac39d85b500ba097c17d814b01fa1c5c03b811f062a19f4006411f832e002a07ec05d05f601dc19885eb01fa047c10a82e10afa0a5400580790096094c2a183810a7a1124262411f84be0bec02e80fd0b3a0bfc03b83311c6e09ac662869d00c903f612f805d00ee0cc417d81e30bd603f410a82e10afa0bdc119800b052a099403c804b0416094c21d885b063d03f617d82fd00ee0ccc12f84a100ba1c5c2d782fb029603f419885eb0bfe206470385dd0a1e3b3408f849f024a085c22b800b00322014101810f0646128409181290e122692092c0c304d6208a08fc2fb0bd617fc02e825f029620642ee8ecd030e03f47038077066616bc2508717075a0cc40f187b109be216c10b845700160064402824d021e0c8c08f81230672333c3e0411f908e2d745ff8125170d03f602e854d0e2e3e1a02ec0fd00ee0ccc12f84a100ba24f448f84cf1d4d03f608f814e80c3096c2c4405d84be01dc199805d043a08dc07e8613023e01841c484a10662159c749834f06a2183c47c879312163f84486419992de251c1f3895c823f017410e800b023e184c0cc82fb0bd608e444440fd846e017410e800b05f6097c250807706620ccc0a784cf01fa014c13e83a31e1211c413d8be10bda08cc2b3862306a20804400423384ce08ca13ec46b068e0d3c749856681fb01745798077029e0bec02e821d0662019426e80770662017410e806500160bec12f85eb1f5e32542ee85d70b023b34235804501f9053e02e821d00160bec03b833104be148c28388890a06313c0a58f09029e206211bc25f094201dc199893b046e24e428288e90bee162c17d8623069e0d1412d8516846f017410e800b05f617ac4448053046e184c08f82398dce1f7a11bc25f094201dc199805d0a06218c10e88890a461284496853b101108ce10a800b05f6097c17f834b01720b4c6c7828d035607ea100cf630f2621740ec8360801b002c10d820f05f6097c461889103223fa473b809f001907a611a82fe83c7215444e40fd84a6335407e8344829f09f46098f7707d6392c22b414b84721cbc17f412f82521f22091c829121624cc31287ba81fb3fa46ff405d80ee0cc4199825f0246001c25084f7099e0bec02e800b172a093410a8cbb029608dc592405d84be048c03b833305f6017425084cf09ee06740038331062a04bc2298c1f181e2f4c3798b2500f2093c6c18b69188a3fa43f084ba80bb01dc1998123000e0cc412f84a109ee133c17d814f164a01e4127824d048e2da4622800b183e30e4229804503d201745e98d8301fa3fa425d414f84be048c03b833305f60cc425081e3099e13dc00385eb040231ac1198319029e002c5ca82151976052c11bc85502b22f4a0a7c473029d08ce1ea8c8f18e5080625084cf09ee0f6c1e8831918e6120c6fd41d79ce637ec7038232832f)) (q (ReplayFast.packedGroup 6 0x684703849509de12f204bc07d185600bc2418c2e811b002c36e407d811a2b9c029848b1b0605ac03e80030a7e28e404b855b081e325a046c08d16a601f4029802f0006059451c8069191e17fc29f8471012e0fe450b812904da083c12a4097884e014c24583ba811b000c338407d80060104025c67116a501060798bad01ea2f5c0e080e502ca051c6848683012d00be27a802f000612dc242855b099500be0178c29096e000c3388b5308e6014c27a8c3117ca05943bd846b027210145eb8629185a06842638762805f2f9427a848b0d2a2b9c06982b5185605941e88035017a01b2001c02f1852000c5a98be503562f5c0dc819d02ca010457380d3077d01060018b5303562f5c025819d091628e402084271b0605ac5d6807d013e1ba4223407d81da28e42048413185a325c61884c70836070a020c1ef00062d4c025848b147230ac02084131b06325c0b58494808300bc614836f03de30bc1e6805f00062d4c5f281ab17ae06e403e804b033a05942458a39013e04645f882871d7e325c6088c21186201040f58f25011a1ad422f8635027a131208cc26d02ca28e461180d703ba1a0c68c868b1e4a30c41458c9718220a140208c21186607ac6e3402f80062d4c5f281ab17ae06e4025819d091610441f4802f02322b9a017cc2b02ca28e406981dd0d061a14322802f1822078454d83d5184630bc01dcbf11c0500be682841114722e74140828b1846308415a869a8007049c5eb8be500062b9c066803b1852014c0ce8165091628e40178c2f08e613d427c8e031862103c0df83e9075a077461585110b221a0c2238c33002e1b44215873f062100be066819d02ca122c01783e918560f5434786430c8e193c34281dd1dc206f46188c27085218543958c210956308a1f4c4270777369c4d48446805f00bc0668a3907f2103c0458c970ca630c43428ee0824f020c4cd40c783760f042cf867e800700ec61483bb033a05942788c8b175a049c5f283c10d0634240018c2b0a7a1392001c03b185213c45d6819d02ca0eec5f283c10d02193c3418d090cfe06ec02d8c8b024e122c26e85a900f6051c0018cf9011609b41fc8c3b075a0ddc4d48c2d088e1064063842b0daa0bbc61a829f184500ee01d83bb819e2f9201dc48b007630bc1f48bad0d2a06740b28ae717ca0eec1e043e9807630bc0ce816509161204618869515ce2f940df83bf83ba0eee2ce868280770e241dd8bad00760abc1df8ae6855f2f5c0b283db0d1e191c057c685012f18e45f2403b87762eb41c4819d17ca02bc61583cd06de00ec1fc83fb185a0efc57382af1862134404b43bf961204f201dc03b02ca170c2188ae708be04f2057cbe507762eb401d819d02ca02bc1fc808b0ca61a140ee81bf0b5d02be5f2803b033a059424584210116193432986bf0d0a077405781bf037a30c461384331e4e18543968c2d1df60fa21ddc49f0b5200ec0ce83bf0d72194c1dd808b18560fe4210c3fb1f0e30b21dfc19d02ca1a141e08be487770dbc1e6803b02ca0efc1dd8f1b0a5a02bc2108c2d186a2f9467c826d0012308c1388f931841170e34780cd1be916be2468c308b4b03cc0058a7a80e32b9c0b280708b3f1acc33583bb0022051a09ec0f3008a05ac09e459d8c8a34446194585856a37922b3cee511751536364823089bb05e426e45438e9213dc61a453f8016290a29ec0531b4a03d41ba83af0afe2cb46fd45399e3630aa291c01700cd144e13a812889e305ac64544e59b662f5a23ec47d15cd120e1e98c3288fb0f541b984191e9e1a3a0b2c16517c90e76257813a846b03cc11a416582ca2eb40ab8b7b08fa2b9c245815f0d2a30ba0b2c15510aa11f4573815509062dec0b28c2f16f6122c26e8db900f2002c0d68c33182212046148515007e121461582b506de0f3c6f285a50739137602489dd04963bda241c15508fa2b9c2458d4a88fb01a40b4847d185e121424144cb801604ea241c06902d230bc24182b51856058c5bd847d01e6034c0aa800b046a30a477e80351c3a379209ec00b027913160768bac827f002c09f44bf891a2eb225ec21717ad12ee0d28cfb0dc5129e1ef8c3289271844610448b81c62a7a241c48108f9119623f8c3088a30d04610441594121872009c50100250b562a3821f10e90b460ac8128823f380474080f5043221d2033c9b900ce0b544dd845112723e9448c406780ce047c00582d111bd047e2288939111e105416389bb087e223c00588df08a224e420a82c71376047c4d88b590af21f742328b7500ce20ec4c380a3010e000435381a903b21f32232c57916ea019c41d810d16561f3208fc00b11be019c41d8fdb06120c3c2e48107021a047c28d441588a224e469a891880cf019c20a440784ce0082033c06708a2120c49c406788a224e420389a7032a11944dd8ea9111e3d04131810700ce0c2c2e28fdc88cb101c4d382d51352223c4d882050e6a3d02203c305080e261c24989b1091626ec16a8fdb06121724232851a8917101c2458986892726a44dd848b9372121e1f3889e880f114449c840713763aa4447835d05823a044838100880f0b54316840689070d4448c42d5888210fc4cc896b130e0e441fe83e11372381c16a446989e206c2232c39312d50b461688ee512311146228841488af0b5c463445188a226643fd891888a3) (ReplayFast.packedGroup 6 0x3c75f82091841022602c83db01a6338c05e40119862122c008872d186900460088c3103aa122c214882100fa30840228c2d0ade000c5bd8c2f1852119c61983d908f6253a008cc3103aa122c2148821184201f46178045185a000c0088ae7191606042468c2b06e630cc1e9872d0e5630d477d89e10e7e308c74685ad0b31004603e8c2f094e034c0018b7b006230c40ea848b0852208403e8c2f0462190c32780a516a606940448699002230ca052c6411a5a07542458429104230840228d050e5a0bfc1368efb052e098204ecc610a1a1a8203ec4f51861011603e8045013a1192022cbe500fa03dc022409d97ca06fc04e8b5300062dec067807d02ca121425d8bac813b10245f2807d14721094022837d0159025e33086750d7a379203ec07d16a6122c2128409012e0674759409780fa2d4c2048425185e2f941f9800316f605941b6837706fa30a46158467079a02a203ecc2f00062dec041803717ca033c0d28097186201f45eb84d1191230a4233809d022e2eb204ec1b51da101f65f2800316f6069461780e9037203b433383a700fa30a43408c890cf202fa04bc3e1013a000c5bd8037185e05942458a39019e06fc0d28de303ba0fe404b86831852346479280a51855027657380cd013902961be842d014a111a056c75b014b3d4c39d409d985a30bc0018b7b15ce00c40b2806b0c8e1ab465b8e991851022e3c6806c80cb000c5bd80371866019457380cd04aa004405283df07f230bc0458de10139019613680830006122c0248c8b015a1a6412882ad00ca0bbc5f2818905423352032c2ad087e16ec39483ad154a0192056c0ad186609b41258c2304e2308461a85ad1972309c2068be4815b09b4057824b015a308a057c42b04da020c0018b7b02ca122c34c8251105616e4004901706b20fe41418be4814b015400883d707be30ac61783751d0500460018b7b006e01540088ae70496308c0528c35053e16b4306833904da09c461089a903e102960088ae70496308c068800316f600dc052864d011209b4056c271092502960088ae7049602942158c23091602b406481cb02322f92056c2b9057e30846138271094a2f92052c01115ce092c61180d100062dec01b80a504da02b404440a580062dec359801115ce092c61180d1006e02941fc808b015b2f5c0b280af0ca5029600581f50856322c02a821b043a15e4108811b075e2c4c1ba8539185900460018b7b006e059403485c30d1e31341fc86410c86191c3598ced0d0a34c4611826d00aa000c5bd8165014a30d40568da7185606341b6801114360ed2056cc350a3e32dc61680ad1856206464740ad86e60632052c165091616e40568359014a2f92093c48d0301009e0018b7b02ca1214013409d813a2f9208ccbad01f306ec0018b7b019e059425d40f780062dec20480f716a6194c06781a50d0a0272038c6e3175901166158425091628e402280f915ce13d42238c3100e22d4c02186e9013d03e60228c2b00062dec03480d3011a190432386b30d0a02740ce81a516a639d433884d118523bf42c2409d82ca13d43818c30811b000c3ba8b7a808b000c5bd816517ae03a40cf81b9008a2b9c01880d3013a1a0c34086450cf201b40c5808d1df902760228ae701a6000c5bd8bd70372067c0b281dc808b2f5c001848b008a2d4c02181af013901f60018b7b033e03a40b28c2f00fa37045738097185103de0018b7b07f210243a08b5281db000c5bd867b1b21025e1bb8049071501f60018b7b00fa034c7708167186230a42468c891856130c1ea832c80fb06e40018b7b01d22eb403e8ae701a619b40b3867b1852062c046c4c3191101f6001849f03022eb45bd80e902ca322c6148dc11ba6198a03dc0d71ae901c65f2807b083e017c0018b7b02ca122c0df80cf034a37240ee82970d06235c68481cb0cde2eb2022c00316f605945f286390d0219e46c840419e4a3eb46e0402f89161cb4618800316f605942158be50c2a035c0df8bd7033e131c0ee8ff10ced009e7998bac8007025c6158427004e2eb4079807d000628e40178cab1612122457a8040805f025c615807d005e000c1bf84750119010631e8254804f01f46148165008a03d45eb80ed004e2b9c01a8dd500e1009e245802f008a03e400180ed01ee009c0a18097185628e42138c8d195601045f385411866125c5a98b99002e25bc77d84ef19c207ec13288c681db01f4614802f01cb30bc063c3d91865011603e8c29005e30bc00180c707b6011457340c7805e30bc03e8c29000605945f2804515ce00d4250854c808b0114584813e817b00d41184097812e01f45844097800602f45a980970b4a2eb204bc02f0286025c2458003017a2d4c6708583077228e464b8494817b00bc1dc800302ca02f45d6849509ce13bc10b8be5018e2f5a05ec09700fa10fc0178c2f18520f34001816515ea02f45738c2d019a106470b852d0a85025e0728c2d0832025a072c48b000607ec5a983b902ca02f45d68097056a2f940638ab517ad031e3628638817b00bc617807d18520f34001816515ea2b9c34786410d663c946188ed1055d025e0178c2f00fa30a41e681651bca1ae435684a1095901f60178c2f0006059403e8c2b0ce22d4c65b8c2d08fa025c03e8c2b196e30b420c80030ce22d4c017816509e22eb45f280cf018e)))) (q (q (ReplayFast.packedGroup 6 0x2aa057c0af0bd2071c05640af815e02b431382ce801302b4004892309420ccc4b24009801202be2508964801323c400480ad82da3a3c4b240ab801622ca053c2f31d4e33347318cbf084606fc7ab40a58c42137c2b08570813707f4149409793b2023653c83d114e1022e469882d1dce243201bc03710b90226731807a810317ec217407d8b16130203dc4a11d1e1e22038cc09163a2d9c5618bca80db048c3e840658f822634251895c80b7002c45d404b87da228a023c5090a5101163d790150ed5010e1aa83688083179c5ea403f82de08d201dc61d0baa0d1201bc3171229004e2c5801280631b04382402f80f20c7a013c5e7165d00461d1821e801f00a400e8226801339ac194400397ca00bc0078c2900120114616800316f600445a983fb0e8219443278d090076009c6154011805e00440078009037e0114616800316f601046158031066200fc68480371df901060178011008a30b4004841b037e02042458485004e2eb4654805b0166034c57380430cb900fe0088009037e01146168031077a0cc201dc011008a30b4004841b037e020402f80310cb100de57e8070806300bc0078c29008a30b4004841b00062dec0b280cf01a62d4c5738afd175a30cc07383cf012d00be0078c2900062dec617846708f6031c5f384a112a50046053800316f6003c614803f008a30b40b28011175a00bc5738031090a30ac77e808a80632b9c614800316f60594617818508ce0f6c23d879c805f00445d6800316f600bc0748bd7039600c2017c011175a122c01b8c2105460a94017403780222eb401b8c23052e003c6148009008a30b40018b7b02ca00ec61a82ab184e074436f8c2b008e01046178afd16a60fec61987411c461812023c00316f606740d286d916a500ee0228c2d0012106c0018b7b020a072c5eb819f06c100de245829d053e00be6138d97186900460558297008a30b40078c2906e2000c5bd803f001206fc040816501ce1b8c31d801115ce03e45a98037005e308a01bc1e7049630440f58c2104fe09aa017c045185a0a7414c829f184e30840178c34802332a4323808c801f00445d6800316f61b8c6848683001e059401b80a7078100de0048011175a000c5bd80e7008a30b420d81bf0102059451c8cf715a6033c0698c2316a62b9c021803b079500c62458297019210ac61a82ab054a11446134011802200c45738c3307be0f5c6178485185500c60078045185a002420d800316f600c41b58bd68063322c024800909be011451c81cb01f600c4615842706ea32ac01586490912011c1504031991605cc617848300230044617803717ae012c0e5803119ea2b9a018c045185a00240018b7b02ca122c02c803101a601b432086b3029a0a5c06484270a71012e0018b7b02ca2eb40258ae70062034c3a7404b802230bc24580490cb900de0088c2f00120114616800316f6131c196867715ce19ec6458d0902e601c2008c00f001206fc0018b7b02ca28e424f801115ce012401b81dd019e2d4c20883791a0a0f1402540378d02193c01b8a390822000c5bd8009037e003c0088ae71a0a0f14024849f06f2012e0228c3304a2041416f8ebf084e3bec418873f12cd00de0018b7b001e2d4c0328c64802300c41188d291931003e0018b7b033a06940254009808a30b40018b7b186201f46178009083230ac008800f15ce00c411886410cd61234038400f986201f40228c2d001210646158003001e30a4246800316f630bc2338045185a05945d6818101ce01e40448b52802330bc00184a715ce003c0638c28801f049c645400980fa30bc00484a715ce30c4001800f016a30a2007c0a50013003c61a8011184e06f403e8c2f18620114616808100062dec245803715ce00c40698231015e190c323829d0546193c3428c230e6e00240e78b5317ae09fc0cf81671a0a30a201bc00f186a0044613807d185e30c40228c2d00062dec245807b013600dc14e82a318461cdc12581cf03a630445eb818101d2067c6458c33185214541b883a708ba1ac4334409b9862017c615805b097d01ee618807d0006033c06b8b53184604140e983c2806f30c40078c35086e004461381bd008a30b4040800316f6122c32c865f0daa193c354867f00122d4c0218037033a067c04d8bd704da073c06482b30d46308a01bc1bd008a30b404081651b9100260de800316f605940d28c6500f6076c1368c2306b20022007c011184e06f403e8c2f18620114616808100062dec0b285870556003c61480ad16a600dc06781a5017a02bc5738c8b03021234615805f06e61a9471283870cfe01ec61140af80b202ba05ec00316f602b45a980cf0022309c15581bd00fa30bc6188045185a020405e8ae700b20f5468f8c2b0cda12fa05ec003001e30a403e8c2f186202d624580491b0606042468483185502be6718230815b003c6148c31091628e42148d05015302d464b400f80fa30bc0018b7b0712119c00780a508f61c62052c07d01c902261fd86d6801f01f461780c7008a30b4040807d185e004461381bd05560224573800316f6119c1c4800f019e035c5a98c2300862fc4619824b182214ac23d8b48801f01146168081037a0aac0448ae706e2000c5bd8467007e059468f86591c4a199c3578d250cfe0e6c1fc83fb16a6010c57d87cf033a09b403d8dc11846) (q (ReplayFast.packedGroup 6 0xadc18a8dc2814337ec07080c480f7264446d404381860d540c78043035e06c47b38ec1069101de57580b50d2e267c03b8111096e00c203bc25f01023b9448f406d935201dc07c89a900ba01b4050807a814718b434b873905b6111423140a18142254c4a3896f0bb221ba050c4a307fa25ea03dc9950946002203bc1ff132a260c4d28d4f001101b60cc84a300ee0192022c8410b1620fa018c00b01da03dc07c807b00da02a43bc804501f61b0409d80a1006202e405d80a301b60fd400d8b7f16f209ac1378b7c81f702a43bc80f700f601b407c876b025e1eba054c0f700f601b43d780a90f32009c3e48f8d002901ee07c80f701521e64005807b0fa626a407d82f7045a1544360813b075a017450140fb80f61f4c4d487c9001603dc3d787d116961eec273878680f71f4405487990c62162c03d853702121f2203dc57701f203dc02287790f5e1dac005807b1c72069c3dd8107089e14ec23c40f981ee03b407c80fb0aae045c22781950709045e00581951f7903ee07c89a90fa603dc07687d100da03ec783888900cd03ee07b806d20121eba07cc0f9041603ec0ca888301f703dc3d7806d08d203e40c380f700da1f0405487990c622c6426640f981f2041c3e480f70f5e1eec1cb80fb01ee002c07c89a11792381a07dcf690f8103e607c81af030e03dc3d787d11e821f047b680710f7503e60da80830f9203dc3d78f4103fe01b424f840112b211ec18940f781da02a43cc80f70e1a03e401087c881f302a418c879881ef002c03d811b01f503b600580ed00f502a607c87d3015210fc3d740a98fa204643e4811701ee1f041ac83e701523e3c3dd40a987f202a208dc00b020e3b8c360411981f226a43e9411781ee045c3d7806d023201141ff411981ee045c3d787d10ef203e43e987c1001601ec4d487c905ee14047eb81ff061e146c4d987ba822f03e421f87d2821f171417885c90217145c743875281db080c07641098df233a207dcee50f2503de07b87d301f31f447d2879281ef26a421f87af001601ec3e480f70ef203e43b58fa708821eea07cc43f001606542ab84411f7903de3e4800b00f60814076ce630f2503a646287f5010e213a063c0b302be05a455e405180a214840744051862a04ec0f980510e4a031c23a40e9862a04ec2f48c93014d031e18a839c8133169c09d80991235030606080c70bde0302063c0170c0e030674787551c661d2c4d487070eb101be250806680c712bc031806f161212a44d483a30ce63b8c0389017042e0c9445340638152160c2f48c9700e212a43398b09095e156c5e089a30152018c07240a99dc601c45848fed0faa128422083251c0e041c80b819b171239dc178830b114613040408fa51155026e2b388f880e33b8c22684af08ea0484038827b1996026c23080e5089a11d4665812106ea20dc2ed8453018e10a424a409b81ca0dd441b85db021d01c6665844d0bd221547718131024206ac03884b10bfa21e424c837501d200ac31e8619013501c60388ee302620484471869d026217fc66588b7095e0832038cb091dc6332c42a85e908e601c4647849501c610a405440719dc611cc03884410356332c42a80c10abe2a3c109817e818313dc00384a10f0101c62208ee3035604840988ccb10aa06742f480a705ba2b8c2578b09095218c45668cb7067e321458a8549000e01c406084a100d903a62d38537059d039601588b71551034e09a801481831b1c0b080c0819f27fc30e40cd81023b941c040c785220d1a060cabb02d22e9205fc201051902f642a8db502a6212c0d640b580160202059cad90f7e2e9a057cb9f15a205645b840ad930626944c089b4814f002c19e40158f4a002c03d80ad0f2a02bc2888015014e3e9419c40a7816602bc288800b00f600540568795014e189c2bc8ea70b0e163c2df87a304923e52059c0af0a22002c03d8015015a1e540538fa50672334c2eb875c815f029c00480af0c560cdc5e283330f460ce42fa855506c902be3ca80af06723e943c540af8f2a02bc05383291cd61e2a057c009001601ec3b682051cc61e2a056cf4b014f12843d440a586a234d41af82cb014d009601280c081031284472407f8a22147201ec31d10350056004801513520ce200ac00901660054475857f1eb90056004807f01660fe400a88f5010223bc2ab80af0e66176c21740158166052c47688f50c021c3c385858b014a17042e285f50ae615c4184830b0ada07ac1f2803d02160052052c58b0ea60d3c052830b022212e43c540a58b920bc4742857280ff1c3c38587f7015a23ac08488f50b16029447681131dd63e4421c82f50b9217141c48399071a15c43a986211a2618dc2d983e303922144164807e814b02cc05a88f50b1602b447585ab010223bc05285c51fc5029647a862109be029472584fd0a0a3e1c29388f31ed60eac13482151eed02064c0808111e502d63fb82031c6a0c3c77988ec8167052c00b88f8815f2a2c10c85030b02344c46688f311ea013c17c8588815b1fdc05688ed1cba241c2cd40ad822638d46b3820307121a1a055cd67071222641874009815a02bc4a580091246097c31788b311e23f043d082e9046500264788ccd015606741a885f70012219c057894b0e3e1c8c781835d0c4606fc16182c50846002c1938dc8815702bc4a5880d1d6e) (ReplayFast.packedGroup 6 0x2400185e70bd2294c51b82531a8601a41d68411001e0fe428989f4807313d4542403393b201ac01c8035000609640018a5314ce00cc24f86170bca17a430d85eb06d228a405d81bd06b605540bd8d3f082a06743058bae811313d456e406b806a28da01cc06b006a00240448a81001200d400185e70bd2025c4e589cf13a60a7402f83cd13a20eb4202841107f227544df84190072034413a8d21037a271204bc0090006179c2f285e90c360f6c1ea8a69149a0eb420883f9052a27b413a812902aa1da2044c9c714620f5451940738d6e2672035c9d91502014e30b861b0012018457b805300ab01d420a403f840a22aa01ac073006a08fc2e785d100aa2bdc2a785e50942019c27b8a3d174500d6004803f00e6002404b809913b2018402b8203047e290401a800314a617ac2428a1500d628a40ae80890db501ae0018a5301aa185c30d815515aa01ac20a8a0f1451026604b842700120f741ec89d7090a12dc00480730bce185c2f285e90bd604d402d82b7015204ec04c80f508c2111a04bc07313a200242f385e514e201840038a6d047e14b42428a0d012e04d40ae8a1e812f000c5258a3b053600240308a6d01aa055456a8c5b1406287c65486e280e7025c4e68a5700aa026c52f8af714b201cc296852f14c210ac15e85a280e7295c02a8af714b20f5c0018a4901aa179c30b85e90c3617ac05283b506ee296c1839021019e1af44d0864b02aa01ca052c0031492035452b8405011a3b6452d409b8006095a04bc9cd14be0f74004409580d20022046ca57082227a2034c06900760232030c3df1441015e53683dd150100fe04b803b8076015c4e9403b879e0f5c4e8400f8c2e186c2f589d914522a040b1815d082a00fc50a4003801e000c2f385e900760b5c17380a500c2090c4e68a5f015e358c06283c70012405c15883dd0136025452b40c580c2090c52f80a5139a29641eb8008815f17441e4837b0dc9018600185d10b9e018400787f1000600ec2e88c131031016e05783dd00b502be05789d102c6280a052c00f05ce093c1588d4b15ca026e30b85e50bd2186c2f5813b01d500ee174800f80061744007803b0486026a01dc4a10006003c17082eb05b217445fd80c9014a28bc52f85ab0a5a0b042f385e50bd600dc01d88db0ad203143678a550cd637dc5058a1d0dc63b9201dc5e50bd600ec7e140a58006003c2e8823d013716e440c403b8076029434885e5013600c2052c5e50bd211b204dc0090bce185c2f4861b0bd604441ca80cf0636295a01dc5e50bd634d4451400f801e000c23b85d10b9e038c082875f05dd003e2f386170bca17a430d85eb0076026c0e681d1014a029c07e8a1d1416034c80b81571c02003a052c03b0d22026e1698356807700ec00185d10b9e090c40c854f0792304c16f403b807629542ea84a1068e029404d80c58bce17941a88936814b17942f483511265026e2f386170bca17a430d85eb00120e5452b83ad05fa026c52180c5019e12dc360409b85a6063c463403b894217942f386170c36247c48a803b123a096c7e840618792153a007c13b019d000e0308003001e179427b84cf150d018666d800f8006179c2f2800680070184007809b0bca0b6412786df14be296400185330a45018600780df0c2e17942f4861b0bd6093c0528151027a0184075c3f7019d02962e785d309de2b7424b865d003a37ea007c09b0bca003c17480eb00ce00c405282e101e236ec2f386170bd2186c2f58255139a000c17285331d4229640628b9b019d03ae075801701e328dc1248a5e81d70ba4007809b014b080c6dd8254801f16e404d82e105b2003c124800902aa029452089d9150e28dc15480eb14e20f441ed8a79150211fc2428a85142a28a421180fa81d7179c2f483ad080a104421d8a7d13ea06dc20e8206814b00242f280eb014a323c51e806e81d7179c2f283d907ba271c4e489db0a2a14c44878c7f00cd02962f28a73147614c4037400f8012179c2f485eb04aa297c4e6800f07ba0f5c6fd85931895026e12282430012273452f83dd07ae295c6478a5880c321540d7405b9386077c4e240099d1e002200ac5f509fe03c47538ee506a21c9c1af8d3501d6165c2ca815702110026250805b00120054495833911f200b67b180a4802b005440a825f117600b44a9811304be026a016c015102a097c45d88f91dca041c086802d0061010e281810300c2019a00ac009067223e400a834f0bee1d4c4b740159cb20cd456688f90c62010c12f88bb002a1fc439c8fc1095e254a004c05b023626a447c85f70012045c4ae844112a6112c557896e823723e44d4800910de002c550411780b609dc40a88f91dce3b9475b8031020e3c044a940fd814e297a042c3b30465013e042804f0b02216c355865505c208641328295085203f433840858bbe2a2a027c085152e160428186ab05c22a2c10c85dd0bae142414782951bf60994027849d0b423dc206bcea7199a108c1a882f306ba0d7c7318cbf01ae06fc08b4119823224c44908e8f117a24ca08cce8f126626a44978ebd1241011e1d180468183243473188d2814b0304052409d8182027208bc0c11ead04260608ad281f7030468140c5818a297207bc335006103b67be83f281b7036c13982751489036e51582711459031603a89fe8177185c1b48dba8153))) (q (q (ReplayFast.packedGroup 6 0x18c7478241001a269401a803b021a318c442400d806a00ec0868e69001e3a3c12089a9135a00d449a81d90076043401c800b02aa00344be81a90106021c442858113560a4c185825b0b92145a006c0ff0dee0e942bf822b001a13e429b403b80163a3c01d40399d1e002c01c803b8482234a01cc155006a002c0658e8f048201946c9898c806b3a3c120882c8033005406b401780023212007c009002e003c7a58019134a00ce13e89aa8053002c4698417110900667a5800f005225f400b80090a8e0b5400c88b70ad6116402080668053003c7a58029110a20b400588d3121a3b9c0188e8b071200cc4c6844d09663302019c609001100a67a5800f0016022c01883350389003e00780179e96005c25089ac802f12840058f4b01163fd4018400f917a0022003c3970a35000e0eb85090a160eac01e40018052005c000800f0bce17442e785e5000600cc0034003802e003c31980030c2e186c02a4033848e152a00bc0090006005c52c83d314bd005e00480030076295c1ec8a5e8007000400186170c3616fc00b8001001e179c30b85e50bd2186c2f5803302e601e42428141000e2a1c0f78415036a03ba019c001001e179c2e885cf0bca00ca00bc001001e179c2e885cf0bca005c01480339502001c2a5824714b900a60008038802f13d4000800f0ba200a400b89eb0112091c40c80a0802f00a40008003001e05540be80171506293c5088a7f144a039c14f8423021100a60198029096e0602019c0010006186c30b85bf001e179c2f28a5d14be282c0f780d3019e055c50e4029801e05e452e4017801e05f402b4001802e003c30b861b0012014c0be81770002281c20a83d307b2281401d8a028003014c00b800f0052186c0018001052a091c06c826d02e205f40aa85cf0ba601d45128a4f142228fc0a28a650e5a125a014c24d001d0006007801700a605dc0be80090942179c2f285e9000200a44458881072a00cc03a803f14d900ce01f8a028053003c00b805302ee000431f81af066a1284001802913f227f44fb803304de0d6c4fd8341140100a6007801700a605dc000863f035e0cd40be84a1175600cc03a8003149e01641378341148d0006007801700a605dc0b8817d094206d40248029000200d403a8a32806b003c00b805302ee06d4250803502fa05c402485e50bd6081419a87f51156068c1a0807500b1000600189f913fa09d400040498012003c2f385cf0bca17a42f585d3111622041668395140601246d2849880a7128400b800f000617942f485eb049a01e401786c100a6091c3a8861b00060a542f386170bca10544fc89fd1406000428a8275111501660018a65149e0d6c512405782ee281a029c00f0bd217ac0bb813a807f179c2f48b1a8077003c2f385e91615005e2f3861b001e03842158017088e0fe400485d10b9e185c2f28a5f000e00ec52b808d0092322c57b815514b2153c1e982bd14ba03240f781b7019e1bb450e403b8bca005c2f38a5f000e003c070800900060f3c1ec8a5914ba151425b8ef6802f179c2f285e9087e002452f83ad14ae005c191403980061fba007c00f00ae00ea007c00f001200ec1ef8052801f01644eb805b001200e402c85e90bce186c1d689d700b6274c02f8003139600fc00785ab0c2e16fc202844313aa1cb420c89cf013a271202cc03f0006179c2f4805700b2016c5278a6d075a2e5c1ba848d07f227c436185931422281c0358a3280b711fc01f405980ae00241ee803f08fe2a0202bc0570012179c2f483ad00d1015e21f800e807f00fc004803b001e179c2f4843f075a018402b403f8bd2179c01f800f087e0eb201fc07b007e00ec00780590bd2179c2f28009087e12841914059887e025402c841b1f0e29aa02cca1f012a1214506815d087a11140018a4b001201642d585e70bca174c02d8a7314e2027453182bf0192073426b8a19093629ac26387c5140605ec01885650f79016e00186170c36398201fc0090076003c2f385e900b6284c04b8a7f090a00fc53b4097801200ec1ef8a8480b72a140018a510012179c2f483d707ba29dc5378b9706ea0eb451389f30b260fe40ae805a80f701ec01d800f0bce17a40048ab9087e0eb452b83d1090a296203dc009007601ec1ee8a5e80f72b7401d80030bce185c2f4861b1416292452b8b9706ea0eb42c989e90d860fe451780cf00d709d4168405b8a2628d201fc3d1087e0eb4537403b801e179c2f285e9087e0eb44e8805d002e276201cc03b13b100d62f385e50bd22c344ca40338bce17942f5803f126d003e019800f006a000c004825300b601ec0358411007101ee1ec83dd13ad01ae4e883df14d9016e00780350006179c1298009006617a41d68657084e111c06e80398c36000c01c4033801e00d400185e70bca17ac0048259006601ac25b81351b76016c27a8107002e01ec2b1807680d700d4001800f0bce094c00485e90c360eb42088039852a005c397802900d500ce00480030bce17a42428175007602ec17e8d2e8053000c06d89e713c609bc4f2400f806a003c4ec8a371502014c04b400f93b200240198035000617a40078253047600a41508dfb00d1003e007803913b200d40018a53146e28a40a08a87090a0a7c21180fb1429003e4ec849f006a003a035c5e70bca17a44498895110236a4445400f8856) (ReplayFast.packedGroup 6 0x3d141c0406d89be0ba41608f4b0b6201da026cf6d01dd00ce17482c11e96002c7cf8080802f3d2c0058aed00660fdc3328017069e012c2fb80450c4500ce08381b50052013406e8697006600d420984b503d21f3c223901700ee00c4213842b017a08a4037800f054d017627687f0809b18c40428107035e00a40da88551e9600c402687cf09ea056a026cf4b0c6200a403640338066041c0da8029087e1f3c026843d088a06bc56681cd0dde032202cc58b017500f6339803d0ee2017201ec03d06ee10141d8403d80aa0054059803d071201ac02c80ba816700f4005808100aa01741cf80b301b6031c3928fd2818f143c45b869c8167103c01a8062807b19cc21f805d0bfe113401e83a30a0e1fca01ec44d00ba3fb41d8803d029216dc2da874680d3031c0598bcf02ba2c8202ece8f00de01a400789a9074a02ec1c4806b196e01664b9805d01e20162034c06f00d2015208bc4350062322c58281170656316208bcc8b160a2fdc21a84730062058c5c0410d818226a40128054820b008c0828109810601fc4d4843f00aa03040128e8a820b02a42fb80610c450386011808301c20204013c0271d51038601189a900aa038406f80c1004a100a070c0e1087e0202070c5ab00c20382081c0eb001900261ea80088203128c00440ff87b2002207ec4c307e9003626b800c81f7136c00640f987de003207bc4e9001903d6275800c81e3139c00640ef832a0032076c45b001903ae22a800c81d307dc0fc40e7884a03b2071c0291e19008e01180430101009e1a880a8804716ac030802700aa01ac67483e10a02038c05485f71caa137c011810a81c701ac013800d00aa162c67483e70182160c00a86f4804f26a403080270156038675380a8818b3b9406540a380160302050cee5011502360608205018901d6181823880e73c64035c06b00ea018c0394075811a01ac05180e101420b1c1ae806b01460d4403a40e1811a038c03989a900aa03841f540e3895e01ca070c205061e3fec2e5407380d6028c03a835101c201cc1f540e180ea01ac00584c10146010c01680a080e701ac051808d1d5202844d48055040a01cc18481ff0b8a2bfa02ac4a100a900fe250803e81bf12840744077894201da025c4a1009500c62508030806f128401b40db8942407206cc4a11d39035625084ce81a712845d740d1894224f2067c4a112f5032e2508900818b128443b40c18942231205fc4a1125902ee250898a815f128442040ad89421f8a055c4a1115502a625088a2814b128446840a3894224ea050c4a11379027625088e88137128448540998942220204bc4a1112902562508862811b1284449408b89422172044c4a11011020e250884e80ff12843fa407d8942200203dc4a1133d01e6250873c80eb128448e40738942267471a883e80d7002c250806b107e2474260807300623f047728aed133901ce250891d0bee18c46658233002e0114643406d894200846ca805480d7128448e84c1094201ac773803109e60114332406b894217dc311834f1dce005c01840698ab20022033cc1701910196250891d0b16247a022c4a100160ba403082dd00ca011402a820500e600241ca807e80cb128444a858b1125011625082e900e601142678507001602ac030404589420ba426785870a0e002c03082dd05ce041c0898045044a3d84444857f03c9018603e808080bf064c006405d889e0032024c0491659016e26c800c80b31354006405795de0032017c391001100a601380711662015c16e8acd045e18c400580130942000401480bf011e111c005802f075a0cdc02e805501f2002427680770ac61d9202bc631046d015600588db00aa00c448a8fc105e62b3c4ca405580aa112449b405580aa015c02c80ad01ae245202bc00b11b6264413b8056807f00fc0218277014612bc25b806c80b300fc4db802d1229015e41a8107021a044c3e48f011329015600588da805300a448d400180021542029c0011fe50126000886a80870004374403f8002071a01ec00111c100ee000873a8073000476640358002324a019c0010b7900a60008dd0802f0cd472c40138c62005a007c55d0011003674784a100260024007800d134a00cc4d6400f801e25f400689a50726080c014857d05c20a5404184028053002c469800f12fa00344d28885040a0c242e4851b004b0e4c004400d8016003402789ab135a010c49a800d009e26b4469802d121900364d489ad001a26ac80f890c801b00341a788251cb2243401285df05f60c044698029131a3f0407b40298c62366c29383ab07462242012c001001a0d3c41286311cb22b34649800f06c6006c14481b500522bc4099877f09220092014c001001a2b340078c93051206d41a381911cb2002c769400f801a003c4d689a9134a008400582e10202080c060400f801a003c4d2811f0afe0ea401483a1116e1f7401e4029801a003c4d283a9023e00a42ef85090a1600f2014c00f10e22692009c5750025003e00780158ac60022007c00d001e00a2009c00b11a5003e00989aa801b12847478015001a24344d6802d001d0036005800d094212e44694015801a128400581ed11a6128400681ed001e243400a852d01ad005600789a909422694486801500cd003e007800d094212e449a400d801a12847478030801b00247478039001e)) (q (ReplayFast.packedGroup 6 0xb40444013802e01ac087830b0023002c0848081007218c40088105069e187c4bb40119d1201aa004c4af004e0024226803d08e90026013800900aa2c241c4807280133b8c5848013024200440044013804e004c0048b09007a014408b40138c060e8c08e821f0013002400f801308e6078a009cf8b00130b8c00482f1004e008400f8107095e1b2c26f830b001602a466680aa8013009c0108013003e041c58484af00c60e8c2f98eff00de156c54684291c2237ec078821b07e201ac06a8069006204b401580c10106002403f402b804e137c0424021804e00840188335004e007c01080310966097410d8182804305540174013826204840138b090746332c0158013014e03a44ee401f85c6007c0388ccb004236d200fc01f025603cc466801f0c060e8c0a8812b096603cc22680410fe6123c07386488083009c035801f025a0b8c083844d008a0c045f08041091e01bc02b8981008f0314060400987ce021c5b28a9100122d82022c6030746102a00fc0f310aa35046da8b89018604dc1d583470bbe007c176403981c202aa013c5fd085d00760358045035d001605680991d6e022a001c005000600e401a806b0896006c013809d008e01bc283801d00a6012200ec01b000a000c01c801d00d600d42258027013a011c03785ff01a2395426f85e105f60c0c0558fc100622cb41e38756808f2f6417885f8804f0074035803b1f320e04753858f01ae02d200ec9a90035000e00d801d040600a429285df000500760058035003626a401d8ee3020e0c3c00e8080804b023473180ca804302dc0c78f0c8037006c014802100a9007601380aa803700a401280ef0036178400680fb1f2e0074023401b81de206c00d80479cce06c2012c025014600ec014805503fe0094102849f061e172c08384670e22033a012c06b00aa00a40ff803b07ce38b40238273004a1002023c5010a3203fc398403b8052022c014800b010600fc04a803b00aa26a40168096807700a40058083007e006404a40398052026400580a500720154102803a807300e4037800b014a3d84101803b9cc6026a01cc03b00f600d408c8f63013500160778029000a17742ef85d70071001600280f100b5001602380350052001400688c10362098c026834b00c222dc05c80f9013d01363a2809101f220844534005808e00a42f080ed069632ec40d83f3080e024402a81b1000a14a2023c0f7020500a6035804d005201741a080ef031e061c021822106ae214c3bb82bb1e0a03f4023806304da017c2c583e7016238a46218c3d186e138c270811900f20b2c34f40478052010c023805501a20e0400c804e80bb00a4031805d068a096c132804700aa010c02680ef00ca01ac0c7818719063f24463805880cb01ac2258fd100f5017602680ef0052010c17d802300ba112c08c807b005a026a02fc059017e3a9c065405d808e0bec011804d06860bc4077818700aa01ac28083091906080c37e8e4f01950136021804700aa013402f834904b601ac2808e0100b9017e7008029008606c4047832080bb15cc76e8058809b06c4049808f00ba03dc02680f500cd0136049805d011e013202ec05f001a03b4072404d8052013407b833b00d603bc1a585e10bb6177c07d800d07c23e1c0308bfd107a0aec2a9806e809f002c01140478a060174027804700d6047c03780d515f214142fa857304b6018c0678cdf08960d3c26985cc80c30cbc1a4405d81de017407a80f704c606c404780c904ca01d41a588cd0bc20c0407d884d1fa9011e030821905ba011a030c21905ba0452023c581052a024c1478267029e011c0cb405d81de016c02f800d0bba0e0c02e400f801e16c202ec58101ca088c0d9852880b703bc02d404d81de3802022c187009900fe224802f8c6200bc58180451e96004c01f80010062005c773830b061e171401b89a900ca188a022cf4b0016004c01786311606041200ac08b010e032a009c0131e9618c4035804500ee01746ca8055002a3d6a02ec0131e96011403b806b005e2b34389822f06a60dec02e84270452018202ec631002600bc56680451e96000434b849f00ba01dc005829101ba06d42488e4300d6002c48d888900c301bc0078f5a80bb07fc02a4045805e2b34222843d052100fe7a5806c8003002c7a58023002e0004019cee506160e042e482f10b8a042c03540139e96002c00980330045004e00980451e96005c05089a918c60152009cf4b008a004c00580c100d603c41f3803f0182043406f8400808b002c7a58033015217dc26f80610c4100ce01784df002e18c45818a9c802710fc7a58033001602a400b8013061e0c6401b403380163d2c26f80bd00c2384a017c00b1e96005c16082dd05ce0b5c019802f008a020c02e807f01be09e412d81a7030e0bfc1a4405d85ce038c0e7805c808b3d2c01782e9002e3b9400b84df061617140328620805f002c7a58aeb006600c400b802f018202cc052402f95d600cc7a58031017a032c04d802f0a6900ce01982dd05d23d2c00b863108ae1a4c27784fb008a090c60988190d76143c092404585d200c41b38c13008a07441c781ef170501b6005801700fe3b9403e40339e9601b401940bd802e3b92059c101005e11ba036c06f05d2002c00b800f019900ce1748f4b01aa01bc019806d00de0ba400b80859dca) (ReplayFast.packedGroup 4 0x1d1e0004001804300160014035800900f604647d2809a800b00a40118005022600ca002c01f015d00060008003807e00140068007001e006c001806b0afe004c051844b1906061c00840138036000c2bc80b480230f9c24386fb0e29003e003800900160292003c009000e026c002801b000615e401d800d00d615fc30c800f006212dc27d84df099202ec02c887d017d003607580f101de0032007c11100d6006c1858535061e0bc41c4820317b222240374007800a006c001857905e615fc30c8009000e046405f830b020e0072003c06b0012001c0188fa51f8201ea003c4b7158e13ea002c0090022003c002857b006a001c4d4801300a9001e4d480550012022c03e88070135001600789a900aa00441828009000a001c009804b013600dc1cb83b70619004e1798019060a02540698ef0800f0c140124005801e00441828017008e26a4004800500aa002410280130b920bcc003809a8027015410280170619003e00783810012004406c8ee4801f0044009800f011600b404a400f801200441828013003e0084025809d004e003c00a8e3b034e096c0c3830b1d520bc41a640278012026c4038054801f0c140258e69013a0b1c0074021860a002401680d31dc9003e2bf8f6100de1634007401f80fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27281 : (runProg 6 (evenMask 217) (s27281,get4 s27281 0) p27281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h93 h94 h100 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4964 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z6134,Z859,Z859⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7465 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3071⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5275,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z6694 u116 116),Z1108,Z1108⟩,(R u107 Z2222 107),Z3470⟩,⟨⟨(R u65 Z430 65),(R Z5462 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6844 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u57 Z2512 57),Z4271⟩,⟨⟨(R Z595 u80 80),(R Z5739 u117 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z7135 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126),Z4793⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5015,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z6322 u80 80),Z908,Z908⟩,⟨(R u7 Z1996 7),(R Z7568 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z297 u69 69),(R Z5324 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1141 7),Z6745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2256,Z3545⟩,⟨⟨Z473,(R Z5588 u100 100),Z473,Z473⟩,⟨Z1358,Z6880,Z1358,Z1358⟩,Z2605,(R Z4490 u100 100)⟩,⟨⟨Z654,(R Z5824 u117 117),Z654,Z654⟩,⟨Z1744,(R Z7195 u80 80),Z1744,Z1744⟩,(R (R Z2873 u117 117) u127 127),(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z6442 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7710 u116 116),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),Z5368,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z6767,Z1182,Z1182⟩,(R u112 Z2287 112),Z3663⟩,⟨⟨Z492,(R Z5657 u100 100),Z492,Z492⟩,⟨(R u93 Z1487 93),Z6898,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2656,Z4674⟩,⟨⟨(R u7 Z716 7),Z5958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z7265,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2939 57),Z4881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5237,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u29 29),(R Z6566 u28 28),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2138,Z7799,Z2138,Z2138⟩,Z3390⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5412 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),(R Z6804 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u63 Z2415 63),Z3868⟩,⟨⟨Z555,(R (R Z5694 u100 100) u117 117),Z555,Z555⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7016,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2677,Z4741⟩,⟨⟨(R Z782 u48 48),(R Z6042 u80 80),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1871,(R Z7404 u80 80),Z1871,Z1871⟩,(R u121 Z2963 121),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4989,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z6162 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1954 104),(R (R Z7477 u80 80) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z268,(R Z5299 u117 117),Z268,Z268⟩,⟨Z1118,Z6713,Z1118,Z1118⟩,(R u107 Z2230 107),Z3489⟩,⟨⟨Z446,(R Z5470 u91 91),Z446,Z446⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6856,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2541 121),Z4306⟩,⟨⟨(R Z620 u29 29),(R Z5748 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1712,(R Z7150 u116 116),Z1712,Z1712⟩,Z2826,Z4797⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5019,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z6342 u80 80) u116 116),Z917,Z917⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7589 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u7 Z306 7),Z5346,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z6750,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2264 u43 43) u48 48),Z3550⟩,⟨⟨Z480,(R Z5595 u100 100),Z480,Z480⟩,⟨(R (R Z1366 u28 28) u155 155),Z6885,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2611,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5832 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1757,Z7208,Z1757,Z1757⟩,(R (R Z2877 u117 117) u127 127),(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z6494 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,(R (R Z7739 u28 28) u116 116),Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5376,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1198,Z6775,Z1198,Z1198⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3732⟩,⟨⟨(R Z517 u43 43),(R Z5664 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6915 u116 116),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2660 u116 116),Z4686⟩,⟨⟨(R u7 Z725 7),Z5978,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),(R Z7276 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2946 57),Z4892⟩⟩,⟨⟨⟨Z141,(R Z5253 u100 100),Z141,Z141⟩,⟨(R u93 Z1060 93),Z6602,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7815 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3420⟩,⟨⟨(R u1 Z392 1),(R Z5441 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),Z6810,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u112 Z2429 112),Z4010⟩,⟨⟨Z564,(R Z5699 u100 100),Z564,Z564⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z7036 u116 116),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R Z2688 u20 20),Z4748⟩,⟨⟨(R u1 Z814 1),(R Z6062 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R Z7427 u80 80),Z1894,Z1894⟩,(R u126 (R u121 Z2997 121) 126),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4998 u100 100) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),Z6218,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1963 104),(R Z7491 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3120⟩,⟨⟨Z288,(R Z5307 u117 117),Z288,Z288⟩,⟨(R Z1126 u94 94),Z6725,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2235 107),Z3501⟩,⟨⟨Z456,(R (R Z5495 u91 91) u117 117),Z456,Z456⟩,⟨Z1317,Z6863,Z1317,Z1317⟩,Z2560,(R Z4351 u91 91)⟩,⟨⟨(R u93 Z631 93),(R Z5775 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1723,(R Z7168 u116 116),Z1723,Z1723⟩,(R u63 Z2839 63),(R Z4808 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5043 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z6374,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2019 71),(R Z7594 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5355 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z6755,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2271 107),Z3641⟩,⟨⟨Z484,Z5614,Z484,Z484⟩,⟨(R u84 Z1434 84),Z6889,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2620,Z4530⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5855,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1761 u100 100),Z7234,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5210 u91 91) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6522,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z7751 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),Z5380,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R Z6785 u80 80),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2336,Z3795⟩,⟨⟨(R u107 Z526 107),(R Z5669 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u63 Z1560 63),Z6955,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2664 u116 116),Z4702⟩,⟨⟨(R u71 Z748 71),Z5998,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z7290 u116 116),Z1822,Z1822⟩,(R u121 Z2951 121),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5258,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1079,(R Z6622 u116 116),Z1079,Z1079⟩,⟨Z2171,(R Z7830 u116 116),Z2171,Z2171⟩,Z3427⟩,⟨⟨(R u1 Z402 1),(R (R Z5448 u91 91) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z6822,Z1235,Z1235⟩,(R u107 Z2438 107),Z4038⟩,⟨⟨Z580,(R Z5705 u100 100),Z580,Z580⟩,⟨(R u1 Z1666 1),(R Z7074 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4778⟩,⟨⟨(R u65 Z843 65),Z6086,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u69 69),(R (R Z7446 u28 28) u80 80),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3020 57),(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5007,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z6262,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1990 7),(R (R Z7529 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z293,(R Z5316 u91 91),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z6733 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2239 107),Z3517⟩,⟨⟨Z467,(R Z5501 u91 91),Z467,Z467⟩,⟨(R Z1337 u94 94),Z6868,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4473 u100 100)⟩,⟨⟨(R u93 Z644 93),Z5781,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1730,Z7184,Z1730,Z1730⟩,Z2848,Z4836⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5048,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z6410 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7632 u116 116),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3322⟩,⟨⟨(R u71 Z321 71),(R Z5360 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z6760,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2278 107),Z3647⟩,⟨⟨Z488,Z5645,Z488,Z488⟩,⟨Z1439,Z6893,Z1439,Z1439⟩,Z2633,Z4566⟩,⟨⟨(R u7 Z707 7),(R Z5864 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z7253 u28 28),Z1765,Z1765⟩,(R u104 Z2914 104),Z4865⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5218 u91 91) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6542 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7764 u28 28) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3384⟩,⟨⟨(R u71 Z361 71),Z5405,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z6792 u80 80),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2345 u110 110) u125 125),Z3824⟩,⟨⟨Z548,(R (R Z5683 u100 100) u117 117),Z548,Z548⟩,⟨Z1606,(R Z6997 u28 28),Z1606,Z1606⟩,Z2669,Z4723⟩,⟨⟨Z770,(R Z6022 u116 116),Z770,Z770⟩,⟨Z1832,Z7370,Z1832,Z1832⟩,(R u121 Z2956 121),Z4926⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5271,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6646 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2187 u110 110),Z3443⟩,⟨⟨(R u65 Z422 65),(R (R Z5452 u91 91) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),Z6835,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u112 (R u104 Z2497 104) 112),(R Z4206 u100 100)⟩,⟨⟨Z587,Z5714,Z587,Z587⟩,⟨(R u65 Z1694 65),Z7089,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2809 126),Z4782⟩,⟨⟨(R u65 Z851 65),Z6114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z7452 u28 28) u80 80),Z1924,Z1924⟩,(R u57 Z3033 57),(R Z4955 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4979 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z6138,Z864,Z864⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z7466 u80 80) u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3079⟩,⟨⟨Z247,Z5289,Z247,Z247⟩,⟨Z1109,Z6698,Z1109,Z1109⟩,(R u107 Z2223 107),Z3471⟩,⟨⟨(R u65 Z431 65),(R Z5467 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6845 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2515 57),Z4291⟩,⟨⟨(R Z597 u80 80),Z5741,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u65 Z1703 65),(R Z7136 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2818 126),Z4794⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5016,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z6326 u80 80),Z909,Z909⟩,⟨(R u7 Z1997 7),(R Z7578 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z298 u69 69),(R Z5325 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),(R Z6746 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2257,Z3546⟩,⟨⟨Z476,(R Z5592 u100 100),Z476,Z476⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6881 u116 116),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R Z2607 u116 116),(R Z4491 u100 100)⟩,⟨⟨Z657,Z5825,Z657,Z657⟩,⟨Z1746,(R Z7198 u80 80),Z1746,Z1746⟩,(R Z2874 u117 117),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5196 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z6446,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2072 104),Z7722,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3352⟩,⟨⟨(R u71 Z330 71),(R Z5369 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,Z6768,Z1184,Z1184⟩,Z2295,Z3725⟩,⟨⟨Z493,(R Z5658 u100 100),Z493,Z493⟩,⟨(R u93 Z1490 93),(R Z6899 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2657,Z4675⟩,⟨⟨(R u7 Z720 7),Z5962,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z7269,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2940 57),Z4889⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5245,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),Z6570,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2140,Z7800,Z2140,Z2140⟩,Z3412⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5413 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1223,Z6805,Z1223,Z1223⟩,(R u63 Z2417 63),Z3967⟩,⟨⟨Z557,(R Z5695 u100 100),Z557,Z557⟩,⟨Z1637,(R Z7020 u116 116),Z1637,Z1637⟩,Z2678,Z4743⟩,⟨⟨(R Z783 u48 48),Z6046,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1874,(R Z7407 u80 80),Z1874,Z1874⟩,(R (R u121 Z2964 121) u125 125),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4992 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R Z6194 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1956,(R (R Z7484 u80 80) u116 116),Z1956,Z1956⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z269,Z5301,Z269,Z269⟩,⟨Z1121,(R Z6716 u80 80),Z1121,Z1121⟩,(R u107 Z2232 107),Z3491⟩,⟨⟨Z450,(R Z5471 u91 91),Z450,Z450⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6859,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2542 121),(R (R Z4321 u91 91) u100 100)⟩,⟨⟨Z621,Z5750,Z621,Z621⟩,⟨Z1713,Z7154,Z1713,Z1713⟩,(R u63 Z2827 63),(R (R Z4801 u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,Z6354,Z932,Z932⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7590 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z312 7),Z5350,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z6752,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2265 u43 43) u48 48),Z3613⟩,⟨⟨Z481,(R Z5596 u100 100),Z481,Z481⟩,⟨(R u84 Z1431 84),(R Z6886 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2612 u116 116),(R Z4502 u100 100)⟩,⟨⟨Z683,(R Z5833 u117 117),Z683,Z683⟩,⟨Z1758,Z7211,Z1758,Z1758⟩,Z2878,Z4853⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5204 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z6502,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2089 57),(R Z7741 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨Z334,Z5377,Z334,Z334⟩,⟨Z1202,(R Z6777 u116 116),Z1202,Z1202⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3752⟩,⟨⟨(R Z518 u43 43),(R Z5666 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6925,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2661 u116 116),Z4687⟩,⟨⟨(R u71 Z742 71),Z5986,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R Z7281 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2947 57),Z4895⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5254 u100 100) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6606,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7817 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u1 Z396 1),(R (R Z5443 u91 91) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1227 84),Z6811,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u112 Z2431 112),Z4018⟩,⟨⟨Z574,(R Z5700 u100 100),Z574,Z574⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7038 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R Z2689 u20 20),Z4749⟩,⟨⟨(R u1 Z817 1),Z6070,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z7437 u80 80),Z1897,Z1897⟩,(R u126 (R u121 Z2998 121) 126),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4999 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z6222,Z897,Z897⟩,⟨(R u104 Z1966 104),Z7508,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z3121 u116 116)⟩,⟨⟨Z290,(R Z5308 u117 117),Z290,Z290⟩,⟨(R Z1127 u94 94),Z6727,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2236 107),Z3503⟩,⟨⟨Z459,(R Z5496 u91 91),Z459,Z459⟩,⟨Z1322,Z6865,Z1322,Z1322⟩,Z2563,(R Z4422 u100 100)⟩,⟨⟨Z632,Z5776,Z632,Z632⟩,⟨Z1724,(R Z7170 u116 116),Z1724,Z1724⟩,(R u63 Z2840 63),(R Z4811 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z6386,Z943,Z943⟩,⟨(R u71 Z2021 71),(R (R Z7595 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318⟩,⟨⟨(R u7 Z317 7),(R Z5357 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z6756,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2272 107),Z3642⟩,⟨⟨Z485,Z5615,Z485,Z485⟩,⟨(R u84 Z1435 84),Z6890,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2623,Z4531⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5857 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1762 u100 100),Z7241,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5211 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6526 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2119 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨(R u7 Z339 7),Z5395,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R Z6786 u80 80),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2339,Z3799⟩,⟨⟨(R Z540 u91 91),(R Z5670 u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u93 Z1581 93),(R Z6961 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2665,Z4703⟩,⟨⟨(R u71 Z749 71),Z6002,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R Z7292 u116 116),Z1826,Z1826⟩,(R u121 Z2952 121),Z4901⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5262,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1082,Z6626,Z1082,Z1082⟩,⟨Z2177,(R Z7832 u116 116),Z2177,Z2177⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R Z5449 u91 91) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z6825,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2440 107),Z4042⟩,⟨⟨Z581,Z5711,Z581,Z581⟩,⟨(R u1 Z1672 1),(R Z7075 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4779⟩,⟨⟨(R u65 Z845 65),Z6090,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7449 u28 28) u80 80),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3022 57),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5008 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z6266,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),Z7549,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z294 u69 69),(R Z5317 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1135 7),Z6740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2240 107),Z3519⟩,⟨⟨Z469,(R (R Z5503 u91 91) u117 117),Z469,Z469⟩,⟨Z1338,Z6870,Z1338,Z1338⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4474 u100 100)⟩,⟨⟨(R Z647 u69 69),(R Z5783 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1734,(R Z7186 u116 116),Z1734,Z1734⟩,Z2857,(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5049,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u91 91),Z6418,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2059 104),Z7639,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3323⟩,⟨⟨(R u71 Z322 71),(R Z5361 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z6762 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u112 Z2280 112),Z3649⟩,⟨⟨Z489,(R Z5648 u117 117),Z489,Z489⟩,⟨(R u84 Z1440 84),Z6894,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2651,Z4571⟩,⟨⟨(R u7 Z710 7),Z5866,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R (R Z7255 u28 28) u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u104 Z2920 104),Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5219 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z6546 u28 28),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z7765 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),Z5406,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,Z6794,Z1217,Z1217⟩,(R (R Z2346 u110 110) u125 125),Z3825⟩,⟨⟨Z550,(R Z5684 u100 100),Z550,Z550⟩,⟨Z1614,Z7009,Z1614,Z1614⟩,Z2671,Z4735⟩,⟨⟨Z779,Z6026,Z779,Z779⟩,⟨Z1833,(R Z7375 u116 116),Z1833,Z1833⟩,(R u121 Z2957 121),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5272,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6650,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2188 u110 110),Z3445⟩,⟨⟨(R u65 Z424 65),(R Z5454 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6837 u116 116),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z4239 u117 117)⟩,⟨⟨Z588,Z5715,Z588,Z588⟩,⟨(R u65 Z1695 65),(R Z7097 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2812 126),(R Z4787 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6122,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z7454 u80 80),Z1931,Z1931⟩,(R u121 Z3046 121),(R Z4956 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4981,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z6142,Z882,Z882⟩,⟨(R u104 Z1951 104),(R Z7470 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z265,Z5290,Z265,Z265⟩,⟨Z1112,(R Z6702 u116 116),Z1112,Z1112⟩,(R u107 Z2224 107),Z3472⟩,⟨⟨Z436,(R Z5468 u91 91),Z436,Z436⟩,⟨Z1288,(R (R Z6846 u28 28) u116 116),Z1288,Z1288⟩,(R u57 Z2518 57),Z4295⟩,⟨⟨(R Z598 u80 80),Z5744,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u65 Z1704 65),Z7145,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2821 u117 117),(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5017 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z6334 u80 80),Z910,Z910⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7587,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z304 7),(R Z5340 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z6748,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2258,Z3547⟩,⟨⟨Z478,(R Z5593 u100 100),Z478,Z478⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6883 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2608 u116 116),(R Z4494 u100 100)⟩,⟨⟨Z663,Z5826,Z663,Z663⟩,⟨Z1755,(R (R Z7200 u80 80) u116 116),Z1755,Z1755⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4845 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5197,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z6450,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z7732 u116 116),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3353⟩,⟨⟨(R u71 Z331 71),Z5371,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,Z6772,Z1196,Z1196⟩,Z2306,Z3727⟩,⟨⟨Z514,(R Z5660 u100 100),Z514,Z514⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6900,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2658,(R Z4679 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5970 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1802 107),(R Z7270 u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u57 Z2941 57),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5248 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),Z6586,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2145,(R Z7801 u116 116),Z2145,Z2145⟩,Z3413⟩,⟨⟨Z387,Z5415,Z387,Z387⟩,⟨Z1224,Z6806,Z1224,Z1224⟩,(R (R Z2423 u43 43) u48 48),Z3974⟩,⟨⟨Z559,(R Z5696 u100 100),Z559,Z559⟩,⟨(R Z1654 u94 94),Z7023,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2680,Z4745⟩,⟨⟨(R Z784 u48 48),Z6054,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1877,(R (R Z7413 u28 28) u80 80),Z1877,Z1877⟩,(R u126 (R u121 Z2992 121) 126),(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4996 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z6202,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,(R Z7485 u80 80),Z1957,Z1957⟩,(R Z3118 u116 116)⟩,⟨⟨Z270,Z5304,Z270,Z270⟩,⟨(R Z1123 u94 94),Z6720,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2233 107),Z3498⟩,⟨⟨Z452,(R Z5486 u91 91),Z452,Z452⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6860,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 Z2547 121),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R Z625 u29 29),Z5766,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1717,Z7155,Z1717,Z1717⟩,(R u63 Z2830 63),(R Z4803 u91 91)⟩⟩,⟨⟨⟨Z35,Z5034,Z35,Z35⟩,⟨(R Z938 u20 20),Z6358,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2016 71),(R Z7591 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R u7 Z314 7),(R Z5352 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z6753,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2267 u43 43) u48 48),Z3633⟩,⟨⟨Z482,Z5606,Z482,Z482⟩,⟨Z1432,Z6887,Z1432,Z1432⟩,Z2613,(R Z4506 u100 100)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5835,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1759 u100 100),(R Z7217 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2885,Z4854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5205,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z6506,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R Z5378 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z6778,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3756⟩,⟨⟨(R Z519 u43 43),(R Z5667 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6939 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2662 u116 116),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5990 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z7288 u116 116),Z1820,Z1820⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4896⟩⟩,⟨⟨⟨Z163,(R Z5255 u100 100),Z163,Z163⟩,⟨Z1076,Z6614,Z1076,Z1076⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7827,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R (R Z5444 u91 91) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R Z6816 u116 116),Z1228,Z1228⟩,(R u112 (R u107 Z2432 107) 112),Z4026⟩,⟨⟨Z575,(R (R Z5702 u100 100) u117 117),Z575,Z575⟩,⟨Z1659,Z7049,Z1659,Z1659⟩,(R Z2690 u20 20),(R Z4772 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6074,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z7440 u80 80),Z1899,Z1899⟩,Z3018,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5000 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z6226 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1975 u110 110),Z7518,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3123 u116 116)⟩,⟨⟨Z291,Z5310,Z291,Z291⟩,⟨(R Z1128 u94 94),(R Z6729 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2237 107),Z3505⟩,⟨⟨Z460,(R Z5497 u91 91),Z460,Z460⟩,⟨Z1328,Z6866,Z1328,Z1328⟩,Z2576,Z4451⟩,⟨⟨(R u93 Z635 93),Z5777,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1726,(R Z7172 u116 116),Z1726,Z1726⟩,(R u63 Z2842 63),(R Z4826 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5045,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),Z6390,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2022 71),(R Z7596 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨(R u71 Z319 71),(R Z5358 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z6757,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u112 (R u107 Z2274 107) 112),Z3644⟩,⟨⟨Z486,Z5630,Z486,Z486⟩,⟨(R u84 Z1437 84),(R Z6891 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2629,(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5858 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1763,Z7244,Z1763,Z1763⟩,(R u104 Z2907 104),Z4863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5212 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6534 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3380⟩,⟨⟨(R u7 Z340 7),Z5403,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z6789 u80 80),Z1212,Z1212⟩,(R (R Z2342 u110 110) u125 125),Z3800⟩,⟨⟨Z546,(R Z5681 u100 100),Z546,Z546⟩,⟨(R u93 Z1582 93),Z6978,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2667,(R Z4715 u117 117)⟩,⟨⟨(R u71 Z751 71),Z6006,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z7300 u80 80),Z1827,Z1827⟩,(R u121 Z2953 121),Z4921⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5263,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,Z6638,Z1088,Z1088⟩,⟨(R Z2183 u110 110),(R Z7849 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3430⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z6827 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u112 (R u104 Z2485 104) 112),(R Z4074 u100 100)⟩,⟨⟨Z582,Z5712,Z582,Z582⟩,⟨(R u65 Z1689 65),(R Z7078 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4780 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6094 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z7450 u28 28) u80 80),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u63 (R u57 Z3029 57) 63),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z6310 u28 28) u80 80),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1993 7),(R Z7550 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z295 u69 69),(R Z5321 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1137 7),Z6741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2241 107),Z3521⟩,⟨⟨Z470,(R (R Z5504 u91 91) u117 117),Z470,Z470⟩,⟨(R Z1339 u94 94),(R Z6872 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4482 u100 100)⟩,⟨⟨Z652,(R Z5784 u117 117),Z652,Z652⟩,⟨Z1736,(R (R Z7192 u28 28) u80 80),Z1736,Z1736⟩,Z2858,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5051 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),Z6422,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7677,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3325⟩,⟨⟨(R u71 Z327 71),Z5363,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z6763,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u112 Z2281 112),Z3651⟩,⟨⟨Z490,Z5650,Z490,Z490⟩,⟨(R Z1443 u91 91),Z6895,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2652,Z4581⟩,⟨⟨(R u7 Z713 7),(R Z5869 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z7256 u28 28),Z1788,Z1788⟩,(R u104 Z2924 104),Z4877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u29 29),(R Z6554 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2128 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5409,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1219 84),Z6799,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2347 u125 125),Z3854⟩,⟨⟨Z551,(R Z5685 u100 100),Z551,Z551⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7012,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2672,(R Z4739 u100 100)⟩,⟨⟨(R Z780 u48 48),Z6030,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1834,Z7379,Z1834,Z1834⟩,(R u121 Z2961 121),Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5273 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6666 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u107 Z2217 107),Z3446⟩,⟨⟨(R u65 Z427 65),(R Z5458 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z6840 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2507,Z4246⟩,⟨⟨Z592,Z5730,Z592,Z592⟩,⟨(R u65 Z1698 65),Z7112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126),Z4789⟩,⟨⟨(R u65 Z854 65),Z6126,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z7461 u80 80),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4960 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4985,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z6154,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1953 104),(R (R Z7472 u80 80) u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z267,Z5298,Z267,Z267⟩,⟨Z1114,(R Z6710 u116 116),Z1114,Z1114⟩,(R u107 Z2226 107),Z3473⟩,⟨⟨Z440,(R (R Z5469 u91 91) u117 117),Z440,Z440⟩,⟨Z1296,(R Z6847 u28 28),Z1296,Z1296⟩,(R u121 Z2535 121),(R Z4299 u117 117)⟩,⟨⟨Z599,Z5745,Z599,Z599⟩,⟨Z1706,Z7148,Z1706,Z1706⟩,Z2825,Z4796⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z6338 u80 80),Z915,Z915⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7588 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z305 7),Z5341,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z6749 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2262,Z3548⟩,⟨⟨Z479,(R (R Z5594 u100 100) u117 117),Z479,Z479⟩,⟨(R (R Z1364 u28 28) u155 155),Z6884,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2610 u116 116),(R Z4495 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5830,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1756,(R Z7201 u80 80),Z1756,Z1756⟩,(R Z2876 u127 127),(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z6478,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z7734 u28 28),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3355⟩,⟨⟨(R u71 Z332 71),Z5374,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z6773,Z1197,Z1197⟩,Z2310,Z3729⟩,⟨⟨(R Z515 u43 43),(R Z5661 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6913,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2659,Z4683⟩,⟨⟨(R u7 Z723 7),Z5974,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),Z7275,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2945 57),Z4891⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5252 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1054 93),(R Z6594 u116 116),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2151,(R Z7813 u116 116),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R (R Z5431 u91 91) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R Z6808 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u112 (R u107 Z2428 107) 112),(R Z4002 u100 100)⟩,⟨⟨Z561,(R (R Z5698 u100 100) u117 117),Z561,Z561⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7025 u116 116),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2683,Z4746⟩,⟨⟨Z811,Z6058,Z811,Z811⟩,⟨Z1879,(R Z7416 u80 80),Z1879,Z1879⟩,(R u126 (R u121 Z2996 121) 126),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4997 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z6206,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1962 104),(R (R Z7488 u80 80) u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3119 u116 116)⟩,⟨⟨Z287,Z5305,Z287,Z287⟩,⟨(R Z1124 u94 94),Z6724,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2234 107),Z3500⟩,⟨⟨Z453,(R Z5494 u91 91),Z453,Z453⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6861 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2548 121),(R (R Z4323 u91 91) u100 100)⟩,⟨⟨(R u93 Z628 93),Z5774,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1718,(R Z7156 u116 116),Z1718,Z1718⟩,(R u63 Z2836 63),(R Z4807 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z6362 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2018 71),(R Z7593 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z315 7),(R Z5353 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z6754 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u112 (R u107 Z2269 107) 112),Z3635⟩,⟨⟨Z483,Z5611,Z483,Z483⟩,⟨Z1433,Z6888,Z1433,Z1433⟩,Z2619,Z4514⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5854,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1760 u100 100),Z7231,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4857⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z6518,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2115 121),(R Z7750 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),Z5379,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R (R Z6783 u28 28) u80 80),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3793⟩,⟨⟨(R u107 Z523 107),(R (R Z5668 u100 100) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1553,(R Z6942 u80 80),Z1553,Z1553⟩,(R Z2663 u116 116),Z4699⟩,⟨⟨(R u71 Z746 71),Z5994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,Z7289,Z1821,Z1821⟩,(R u121 Z2949 121),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5256 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z6618,Z1077,Z1077⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7828 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u1 Z401 1),(R (R Z5446 u91 91) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,Z6818,Z1232,Z1232⟩,(R u112 (R u107 Z2434 107) 112),Z4030⟩,⟨⟨Z576,(R (R Z5703 u100 100) u117 117),Z576,Z576⟩,⟨(R u1 Z1663 1),(R Z7051 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z4774⟩,⟨⟨(R u65 Z840 65),Z6078,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R (R Z7445 u28 28) u80 80),Z1902,Z1902⟩,(R u63 (R u57 Z3019 57) 63),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z6234 u80 80),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R Z7527 u28 28),Z1977,Z1977⟩,(R u126 Z3200 126)⟩,⟨⟨Z292,(R (R Z5315 u91 91) u100 100),Z292,Z292⟩,⟨Z1129,Z6731,Z1129,Z1129⟩,(R u107 Z2238 107),Z3506⟩,⟨⟨Z462,(R Z5500 u91 91),Z462,Z462⟩,⟨(R Z1336 u94 94),(R Z6867 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4470 u100 100)⟩,⟨⟨(R u93 Z641 93),Z5780,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1729,(R Z7178 u28 28),Z1729,Z1729⟩,(R u63 Z2843 63),Z4832⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5047 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R Z6394 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2023 71),Z7622,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨(R u71 Z320 71),(R (R Z5359 u100 100) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z6758,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u112 (R u107 Z2275 107) 112),Z3645⟩,⟨⟨Z487,Z5641,Z487,Z487⟩,⟨(R u84 Z1438 84),Z6892,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2632,Z4543⟩,⟨⟨Z705,Z5860,Z705,Z705⟩,⟨(R Z1764 u100 100),(R Z7249 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u104 Z2912 104),(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5216 u91 91),Z88,Z88⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6538 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7755 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z5404 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R (R Z6791 u80 80) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2344 u110 110) u125 125),Z3823⟩,⟨⟨Z547,(R Z5682 u100 100),Z547,Z547⟩,⟨(R (R Z1604 u91 91) u127 127),Z6988,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2668,Z4722⟩,⟨⟨Z769,Z6014,Z769,Z769⟩,⟨Z1828,(R Z7322 u28 28),Z1828,Z1828⟩,(R u121 Z2955 121),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5266,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6642,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2185 u110 110),(R Z7851 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),(R (R Z5451 u91 91) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z6832,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 (R u104 Z2488 104) 112),Z4103⟩,⟨⟨Z586,(R Z5713 u117 117),Z586,Z586⟩,⟨(R u65 Z1692 65),(R (R Z7080 u80 80) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4781⟩,⟨⟨(R u65 Z849 65),(R Z6110 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4954 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5013,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z6318 u80 80),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1995 7),(R Z7566 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z296 u69 69),(R (R Z5323 u91 91) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),Z6744,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2242,Z3524⟩,⟨⟨Z472,(R Z5506 u91 91),Z472,Z472⟩,⟨(R Z1340 u94 94),(R Z6879 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2596,(R Z4489 u100 100)⟩,⟨⟨Z653,Z5786,Z653,Z653⟩,⟨Z1743,(R Z7194 u80 80),Z1743,Z1743⟩,(R (R Z2872 u117 117) u127 127),(R Z4841 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5052 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z6434,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7693 u28 28),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3326⟩,⟨⟨(R u71 Z328 71),Z5367,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z6765,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2284,Z3661⟩,⟨⟨Z491,(R Z5653 u100 100),Z491,Z491⟩,⟨(R u93 Z1485 93),Z6897,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2655,Z4631⟩,⟨⟨(R u7 Z714 7),Z5954,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),Z7261,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2926 u116 116),Z4878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5235 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z6562 u28 28) u116 116),Z1046,Z1046⟩,⟨Z2136,(R Z7796 u116 116),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u71 Z366 71),Z5410,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z6802,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2401,Z3866⟩,⟨⟨Z553,(R Z5693 u100 100),Z553,Z553⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7014 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2674,Z4740⟩,⟨⟨(R Z781 u48 48),Z6038,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1838,(R Z7381 u116 116),Z1838,Z1838⟩,(R u121 Z2962 121),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5274,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z6690,Z1105,Z1105⟩,(R u107 Z2220 107),Z3469⟩,⟨⟨(R u65 Z428 65),(R Z5461 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z6841 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2509 57),(R Z4266 u100 100)⟩,⟨⟨(R Z594 u80 80),Z5738,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1700 65),Z7122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2815 126),Z4791⟩,⟨⟨(R u65 Z856 65),(R Z6130 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7464 u80 80),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4961 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27281 ok27281)
