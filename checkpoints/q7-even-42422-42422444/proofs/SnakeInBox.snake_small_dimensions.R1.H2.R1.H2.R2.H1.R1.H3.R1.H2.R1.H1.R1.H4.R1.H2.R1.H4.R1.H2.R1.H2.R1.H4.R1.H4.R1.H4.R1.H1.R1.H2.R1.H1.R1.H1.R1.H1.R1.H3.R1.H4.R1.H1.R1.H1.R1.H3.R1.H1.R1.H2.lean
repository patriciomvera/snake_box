import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981901273039798283) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8043645209526441345082) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 1130500274902138922) (lf 112163810721930) (lf 112163810721930)) (node (lf 3113076) (lf 7674728322658879438870) (lf 3113076) (lf 3113076))) (node (node (lf 1400971) (lf 8264979100320919928860) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1080969471202246720) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 675614713043927048) (lf 14295916691) (lf 14295916691)) (node (lf 3522861) (lf 1071961172301299744) (lf 3522861) (lf 3522861))) (node (node (lf 14161207443) (lf 8043735271623384268840) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 8855473103149164445786) (lf 483379) (lf 483379)) (node (lf 53332690018337) (lf 7305766411889671651336) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424613) (lf 8191291208715307974694) (lf 3424613) (lf 3424613))) (node (node (lf 86321998758028) (lf 8265123224305089069100) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581246) (lf 1130517865612050452) (lf 1581246) (lf 1581246)) (node (lf 62129856929871) (lf 7969759128750899150860) (lf 62129856929871) (lf 62129856929871)) (node (lf 1080956278606266408) (lf 1044949476315889738) (lf 1080956278606266408) (lf 1080956278606266408)))) (node (node (node (lf 1335435) (lf 1008926169741606923) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 102261292974138) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871749) (lf 1130525564072607792) (lf 130305886871749) (lf 130305886871749)) (node (lf 3482023) (lf 7010510430214329516058) (lf 3482023) (lf 3482023))) (node (node (lf 7526974222789667537028) (lf 981870487788011548) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1008918473831350348) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 7231817306008113594376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391803) (lf 7305676355290286866468) (lf 3391803) (lf 3391803))) (node (node (lf 14295670933) (lf 1008898682219397160) (lf 14295670933) (lf 14295670933)) (node (lf 516119) (lf 138001460928574) (lf 516119) (lf 516119)) (node (lf 15504007363) (lf 1044943974328483848) (lf 15504007363) (lf 15504007363)) (node (lf 3375473) (lf 7969930282029413957674) (lf 3375473) (lf 3375473))) (node (node (lf 12819095703) (lf 837768493448773684) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1130534358420930582) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 8781532961585907662860) (lf 1974385) (lf 1974385)) (lf 837768490630152203))) (node (node (node (lf 10000343173) (lf 1080987064931844192) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 7822338327135587500096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214727) (lf 138004280148036) (lf 5302214727) (lf 5302214727)) (node (lf 3260687) (lf 7969849208440028119066) (lf 3260687) (lf 3260687))) (node (node (lf 1433739) (lf 8264916056523206393896) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 8486511196778003169364) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3375437) (lf 8781532974780047196196) (lf 3375437) (lf 3375437))) (node (node (lf 14496727176) (lf 8486313016404165951532) (lf 14496727176) (lf 14496727176)) (node (lf 1414162721943142426) (lf 1130517864806744072) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208364209366475784230) (lf 7453160222693544607756) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3375485) (lf 8191237178713918963774) (lf 3375485) (lf 3375485))) (node (node (lf 11476967587) (lf 918833287144243252) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 137999849668640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1085498367919587536) (lf 7453232284685629177876) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 981886982408585274))) (node (node (node (lf 1630343) (lf 8043537106642709839900) (lf 1630343) (lf 1630343)) (node (lf 837765199746654346) (lf 105560230510656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 132506252353741) (lf 138004280246352) (lf 132506252353741) (lf 132506252353741)) (node (lf 3277089) (lf 891803990382395424) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 8264979106917989695528) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 123152416637014) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126020317460381850) (lf 8781397851398063046664) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490135) (lf 7453340380972290916390) (lf 3490135) (lf 3490135))) (node (node (lf 6862900449933387776138) (lf 918828888695078956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1130514566540247052) (lf 106115691405487) (lf 106115691405487)) (node (lf 16175145129) (lf 7305649320498383061004) (lf 16175145129) (lf 16175145129)) (node (lf 864776894657298443) (lf 7674755369545411149892) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 88255274414891845003001860) (lf 981883681524891700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477229061658427460) (lf 1130512369127571492) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795)) (lf 1035933476472012864)))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 548883) (lf 548883)) (node (lf 783718705347707014) (lf 864793390150582330) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 1130512369530224682) (lf 1679437) (lf 1679437)) (node (lf 25636487262) (lf 8191246163922941165590) (lf 25636487262) (lf 25636487262))) (node (node (lf 42334217805837) (lf 864776897476165660) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 954875278302806092) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 6493929528659879837704) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260721) (lf 972886377069330464) (lf 3260721) (lf 3260721))) (node (node (lf 46732801187861) (lf 954855487093506088) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1080987063388242016) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457315872) (lf 1044939576281907208) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408231) (lf 1071984265803972646) (lf 3408231) (lf 3408231))) (node (node (lf 2214846487) (lf 1008900881242652716) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 137998775877654) (lf 5033730115) (lf 5033730115)) (node (lf 7584210991) (lf 7305703363693911605260) (lf 7584210991) (lf 7584210991)) (node (lf 864785690750451723) (lf 1044957173300052048) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1597603) (lf 1035947770391609434) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 8486484160886587736122) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 1130512370872401982) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211529) (lf 1044926383350136858) (lf 3211529) (lf 3211529))) (node (node (lf 139275) (lf 8855446047466539712540) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1035940071595622476) (lf 7449600047) (lf 7449600047)) (node (lf 12617996333166656897094) (lf 1044919785072312328) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3522881) (lf 8191120070829955956772) (lf 3522881) (lf 3522881))) (node (node (lf 7822230220957683957892) (lf 1035920280117870632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396149972701069334) (lf 1130480481410842632) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1603345245797105700) (lf 7969930263337716285448) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3482023) (lf 8191210149419573297200) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 8043645206227906461748) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778626117) (lf 1130496975293464602) (lf 6778626117) (lf 6778626117)) (node (lf 1657386792661942320) (lf 8191246158425383026700) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 98961818288139))) (node (node (node (lf 11074117765) (lf 7114358795) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 918839884214009920) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 1130517868967493702) (lf 7449731143) (lf 7449731143)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927))) (node (node (lf 783713206245867654) (lf 7084360464600666636328) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 91880723694654925561987088) (lf 116555346903124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033349713947) (lf 1044925282630533128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3539277) (lf 6494019617145101828134) (lf 3539277) (lf 3539277))) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078634) (lf 1130534357481406472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805324288199) (lf 6272586616372495335436) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473789) (lf 7969885257028256448574) (lf 3473789) (lf 3473789))) (node (node (lf 12013854883) (lf 8265096207105371308084) (lf 12013854883) (lf 12013854883)) (node (lf 15436669062) (lf 138001863180320) (lf 15436669062) (lf 15436669062)) (node (lf 1085497268139327664) (lf 7969930269934786052116) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 102261695397895))) (node (node (node (lf 9740061023700435124228) (lf 774704903586414620) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 8486484164185122619456) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329734800) (lf 138004683096174) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162407) (lf 1071947978161569824) (lf 3162407) (lf 3162407))) (node (node (lf 14026940553) (lf 864783493203755048) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 131948912345174) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510338139) (lf 7453250292487068925960) (lf 6510338139) (lf 6510338139)) (node (lf 3473755) (lf 8781505954281794551846) (lf 3473755) (lf 3473755))) (node (node (lf 8043618172539877081226) (lf 8043735273822407524396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105565935583390) (lf 1130534357749841932) (lf 105565935583390) (lf 105565935583390)) (node (lf 58830516477995) (lf 6272640659568023879692) (lf 58830516477995) (lf 58830516477995)) (node (lf 837761893560287243) (lf 1044949475913236548) (lf 837761893560287243) (lf 837761893560287243))) (node (node (lf 99517145063557) (lf 1008905279289163828) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 138004279885860) (lf 50033081294923) (lf 50033081294923)) (node (lf 958565) (lf 8781397859094644441110) (lf 958565) (lf 958565)) (lf 1080969471201902599)))) (node (node (node (node (lf 1204357) (lf 119852807929867) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 918836585276473402) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 138004279935018) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3195139) (lf 1044949472826228758) (lf 3195139) (lf 3195139))) (node (node (lf 86321394720901) (lf 8855392004271011168284) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 112157300277324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 7453160220494521352200) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3522869) (lf 6272640672762163413028) (lf 3522869) (lf 3522869))) (node (node (lf 14295408787) (lf 92365688324136) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 1080990361923141732) (lf 3557072917) (lf 3557072917)) (node (lf 123709958062288) (lf 7969876220142187741192) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539303) (lf 7674701312056231444522) (lf 3539303) (lf 3539303))) (node (node (lf 4228112411) (lf 1035922479141126188) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1130500273559961622) (lf 13356277955) (lf 13356277955)) (node (lf 7449960495) (lf 7305766414088694906892) (lf 7449960495) (lf 7449960495)) (lf 1008900880973791243))) (node (node (node (lf 1409359877) (lf 119856096428122) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289447) (lf 8486511182484352008250) (lf 128104984289447) (lf 128104984289447)) (node (lf 936861435992506508) (lf 1130517868430622782) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178765) (lf 7453250302382673575962) (lf 3178765) (lf 3178765))) (node (node (lf 385055) (lf 1035913683316555804) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 116555346788436) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 882780298318970888) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227975) (lf 8191147092427720228900) (lf 3227975) (lf 3227975))) (node (node (lf 10134659209) (lf 1080956277062713384) (lf 10134659209) (lf 10134659209)) (node (lf 171528109326376) (lf 1130493675550572552) (lf 171528109326376) (lf 171528109326376)) (node (lf 1892455) (lf 8191327221019652587528) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 7674728336952530599984) (lf 3391859) (lf 3391859))) (node (node (lf 10625756967207516225552) (lf 864790091615698996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289221) (lf 1130512368456482842) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192107185) (lf 1044946173620207628) (lf 132507192107185) (lf 132507192107185)) (lf 1035926877187244043))) (node (node (node (lf 13221798021) (lf 1080990363466727526) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 954868680830386240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 1130517869235929162) (lf 62128917192783) (lf 62128917192783)) (node (lf 3277083) (lf 7969930273233320935450) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 8043591156435308150824) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 1080980466318524500) (lf 97318524526761) (lf 97318524526761)) (node (lf 1558295504352788506) (lf 7010510420318724866056) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424597) (lf 7305703377987562766374) (lf 3424597) (lf 3424597))) (node (node (lf 85232590831888008332066826) (lf 864785692227010604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 137998104789004) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 8191048000041778364428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3383707) (lf 8191291221909447508030) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 8855392017465150701620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294601) (lf 138003608223776) (lf 4765294601) (lf 4765294601)) (node (lf 1666395640378834994) (lf 855766396733489174) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 918839882200645643))) (node (node (node (lf 756683911430455428) (lf 774704904928591900) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510458404) (lf 8486511185782886891584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 891809487940616224) (lf 3195179) (lf 3195179))) (node (node (lf 1812111379) (lf 8486367057400671240232) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320616) (lf 1008926170010091610) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087631) (lf 7305703361494888349704) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 8191237165519779430438) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 954857686116761644) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 1630361895557480490) (lf 7969741114352389636108) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008898684568207400) (lf 7969930297422576746566) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 774711505958748292) (lf 1035926877187637300) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979639883) (lf 1130507971215212582) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798361) (lf 7231979443291280621590) (lf 16577798361) (lf 16577798361)) (lf 1008918473160097803)))) (node (node (node (node (lf 1204359) (lf 126452897726550) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 8486457139288823463994) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1130512369932877872) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3285391) (lf 936833390257373210) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049477) (lf 1035913683047989276) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 8486484170782192386124) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 8781325793804024987656) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211577) (lf 7969741127546529169444) (lf 3211577) (lf 3211577))) (node (node (lf 12147990677) (lf 8265123222106065813544) (lf 12147990677) (lf 12147990677)) (node (lf 12148162708) (lf 137998776573974) (lf 12148162708) (lf 12148162708)) (node (lf 15101264080) (lf 7453376393276635529224) (lf 15101264080) (lf 15101264080)) (node (lf 3457387) (lf 7453367404769078444074) (lf 3457387) (lf 3457387))) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 131957436235950) (lf 8781505939988143390732) (lf 131957436235950) (lf 131957436235950)) (lf 1035922479140667403))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1080966172667314234) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1130534361105285182) (lf 5436465227) (lf 5436465227)) (node (lf 3293453) (lf 7674638252865355120666) (lf 3293453) (lf 3293453))) (node (node (lf 1187975) (lf 7084324435803647606824) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8486484175180238897236) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 6125057697579801018376) (lf 15101272277) (lf 15101272277)) (node (lf 3490121) (lf 7674701308757696561188) (lf 3490121) (lf 3490121))) (node (node (lf 10067542152) (lf 810742496698466348) (lf 10067542152) (lf 10067542152)) (node (lf 32439015923739) (lf 1130507969201946632) (lf 32439015923739) (lf 32439015923739)) (node (lf 1612349146651181126) (lf 1071984263790706696) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 8043699249423435006004) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 1130525562596212762) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057856721) (lf 8781650055176219508748) (lf 132507057856721) (lf 132507057856721)) (lf 864793387331960843))) (node (node (node (lf 581639) (lf 7084306414808068325404) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 981890277923536960) (lf 102815948431523) (lf 102815948431523)) (node (lf 7584096337) (lf 1130534361910591562) (lf 7584096337) (lf 7584096337)) (node (lf 3522845) (lf 909817289648668704) (lf 3522845) (lf 3522845))) (node (node (lf 5435957257) (lf 810740299017388072) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849705) (lf 119853881704534) (lf 132503030849705) (lf 132503030849705)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359063) (lf 1044931881713664038) (lf 3359063) (lf 3359063))) (node (node (lf 102814874558611) (lf 864785693569187884) (lf 102814874558611) (lf 102814874558611)) (node (lf 532543) (lf 1130500272888872972) (lf 532543) (lf 532543)) (node (lf 9076870067985174806694) (lf 909804095509102604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506559) (lf 7674737355146901635140) (lf 3506559) (lf 3506559))) (node (node (lf 55528357437477) (lf 1035926877187522612) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352517) (lf 1130496975964553252) (lf 5973352517) (lf 5973352517)) (node (lf 2023603) (lf 7010510428015306260502) (lf 2023603) (lf 2023603)) (lf 981890277923356683))) (node (node (node (lf 352267) (lf 810733701947621404) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 105560230625344) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 8190984947447971807240) (lf 5704933395) (lf 5704933395)) (node (lf 3375405) (lf 891817184522125344) (lf 3375405) (lf 3375405))) (node (node (lf 10134659219) (lf 8043699242826365239336) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 1035947767908565082) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15034212510) (lf 8191147077034557440008) (lf 15034212510) (lf 15034212510)) (node (lf 3490145) (lf 1044943976341749798) (lf 3490145) (lf 3490145))) (node (node (lf 86322065875085) (lf 94564711579692) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 1130507970007253012) (lf 4362477601) (lf 4362477601)) (node (lf 131957301805228) (lf 7231889365801174908940) (lf 131957301805228) (lf 131957301805228)) (node (lf 92365687947275) (lf 8191327255104513048646) (lf 92365687947275) (lf 92365687947275))) (node (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1130517866820010022) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16510681304) (lf 8191210135125922136086) (lf 16510681304) (lf 16510681304)) (lf 112157300195339))))) (node (node (node (node (node (lf 155653) (lf 1008922873824018516) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 8265006138411358617658) (lf 96218610196643) (lf 96218610196643)) (node (lf 119860459298954) (lf 855777395541000234) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056429) (lf 8191237156723686408214) (lf 2056429) (lf 2056429))) (node (node (lf 1663115) (lf 837755299711893532) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 8043735291414593568844) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 6051207670890045292552) (lf 14698569923) (lf 14698569923)) (node (lf 3178801) (lf 891820483057057824) (lf 3178801) (lf 3178801))) (node (node (lf 12013756563) (lf 8265096200508301541416) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1080983764853407834) (lf 12550840499) (lf 12550840499)) (node (lf 53332689952801) (lf 7674701293364533772296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457381) (lf 1044949473899970598) (lf 3457381) (lf 3457381))) (node (node (lf 10537304204) (lf 8486484153190006341676) (lf 10537304204) (lf 10537304204)) (node (lf 12953567408) (lf 1130525562193559572) (lf 12953567408) (lf 12953567408)) (node (lf 62129856929839) (lf 8191120057635816423436) (lf 62129856929839) (lf 62129856929839)) (node (lf 810742494416699403) (lf 8191327260602071187536) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 1597579) (lf 1008926172627337306) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1035930175722405946) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 138004279984176) (lf 112713566560397) (lf 112713566560397)) (node (lf 3547567) (lf 7453232287984164061210) (lf 3547567) (lf 3547567))) (node (node (lf 7527046280383705464964) (lf 1008892085149630492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1035940071327170636) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 7305604282303086018568) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473723) (lf 7453250307880231714852) (lf 3473723) (lf 3473723))) (node (node (lf 99516339626117) (lf 8486511172588747358248) (lf 99516339626117) (lf 99516339626117)) (node (lf 319511) (lf 138002266234954) (lf 319511) (lf 319511)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (node (lf 3408241) (lf 7231979457584931782704) (lf 3408241) (lf 3408241))) (node (node (lf 14966579351) (lf 837768493851426868) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 137999044313114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856716849) (lf 7453376395475658784780) (lf 62129856716849) (lf 62129856716849)) (lf 864790088797028363))) (node (node (node (lf 11074084997) (lf 1080987063388209163) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957384) (lf 918839882871832640) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 1130534361507938372) (lf 6375989323) (lf 6375989323)) (node (lf 3293455) (lf 8781505947684724785178) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 8486276985408123666472) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 1008922871877861460) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909905995) (lf 7674584199774221926408) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440973) (lf 7969885242734605287460) (lf 3440973) (lf 3440973))) (node (node (lf 1269787) (lf 810742498040643628) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1130522262853320712) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805726957799) (lf 7674521151578461880332) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391869) (lf 1044942878440718398) (lf 3391869) (lf 3391869))) (node (node (lf 12013838499) (lf 8855355988668131672116) (lf 12013838499) (lf 12013838499)) (node (lf 13356253318) (lf 138000118136864) (lf 13356253318) (lf 13356253318)) (node (lf 1085498367919587504) (lf 1044926382947483668) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 981886982677020730))) (node (node (node (lf 1122313) (lf 8264898035527627112476) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 1080969471202082880) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556881) (lf 1130534362313244752) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195173) (lf 909818389160312864) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 8486340035802906968104) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1080987063388209238) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956382669815962) (lf 6494019600652427411464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359067) (lf 7969849215037097885734) (lf 3359067) (lf 3359067))) (node (node (lf 8043492070650799079562) (lf 8486421102795223040044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1130517865075179532) (lf 106115691405471) (lf 106115691405471)) (node (lf 131957033582760) (lf 7453223273088327909388) (lf 131957033582760) (lf 131957033582760)) (node (lf 981870486713761799) (lf 1044946177378304068) (lf 981870486713761799) (lf 981870486713761799))) (node (node (lf 99517145063587) (lf 8486484157588052852788) (lf 99517145063587) (lf 99517145063587)) (node (lf 1477229061658427400) (lf 1130514568150859812) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763)) (lf 105560230330375)))) (node (node (node (node (lf 548899) (lf 1035944469373550603) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 8855301948771138011194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 1130514568553513002) (lf 44535388921925) (lf 44535388921925)) (node (lf 25636487230) (lf 1044943975268007958) (lf 25636487230) (lf 25636487230))) (node (node (lf 80999653353768227677749252) (lf 8265060165114212745244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 981896874993303628) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 7010438362724686807048) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3309873) (lf 127556636950560) (lf 3309873) (lf 3309873))) (node (node (lf 10182836931262867980292) (lf 8855392010868080934952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 1035951066711900256) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457250336) (lf 7305793433487435923464) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424615) (lf 7305703380186586021930) (lf 3424615) (lf 3424615))) (node (node (lf 4228128799) (lf 8486511174787770613804) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1130493676490096662) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 7453277316283856453644) (lf 7449960551) (lf 7449960551)) (node (lf 954857684640038923) (lf 8781650092559614853200) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 7158066364012550996100) (lf 119853881704455) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 981886980462428218) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 909831586185822270) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227913) (lf 7010528444612839030810) (lf 3227913) (lf 3227913))) (node (node (lf 385041) (lf 1035913683048103964) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 981901273039814740) (lf 11879702699) (lf 11879702699)) (node (lf 12617996333166656897046) (lf 8781343808202534502408) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1080956277062664232) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1130485978969063432) (lf 532533) (lf 532533)) (node (lf 1603336999258325028) (lf 8191291192222633558024) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506545) (lf 1044939578966261808) (lf 3506545) (lf 3506545))) (node (node (lf 10625612834976808796176) (lf 8265006135112823734324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778691653) (lf 1130500273828397082) (lf 6778691653) (lf 6778691653)) (node (lf 202317723467824) (lf 8781541968785162420236) (lf 202317723467824) (lf 202317723467824)) (lf 1008905281637974068))) (node (node (node (lf 13221601413) (lf 131948912345095) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 954868679890862144) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 1130525565549002822) (lf 7449862223) (lf 7449862223)) (node (lf 3277079) (lf 8191246166121964421146) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 7527082322370501181480) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1080980466318475348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275530) (lf 8781388844198808289288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178833) (lf 1044928583178731558) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 8486340038001930223660) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 1130484879725854732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 7010456379322219577356) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506557) (lf 8191246185913173721150) (lf 3506557) (lf 3506557))) (node (node (lf 15235080355) (lf 954862083760619572) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 138001997414432) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 693636808134836246) (lf 811091) (lf 811091)) (lf 102261695397899))) (node (node (node (lf 9731907717) (lf 8043555121041219354652) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 981890278997311552) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422757008) (lf 5534653800828964536328) (lf 131955422757008) (lf 131955422757008)) (node (lf 3211559) (lf 855777391849848864) (lf 3211559) (lf 3211559))) (node (node (lf 14027202705) (lf 8043645199630836695080) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 126450951569494) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510338135) (lf 7674611221371986198536) (lf 6510338135) (lf 6510338135)) (node (lf 3490139) (lf 7305793449980110340134) (lf 3490139) (lf 3490139))) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1130485979774369812) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1630363545429098570) (lf 7010510422517748121612) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 864783491727163403) (lf 1044953873959813188) (lf 864783491727163403) (lf 864783491727163403))) (node (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 1130534359360454692) (lf 50032947060803) (lf 50032947060803)) (node (lf 958549) (lf 7010555464011580047382) (lf 958549) (lf 958549)) (lf 1080969471201902603)))) (node (node (node (node (lf 1335429) (lf 123154362794070) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8486421110491804434490) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 1130534359763107882) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3219847) (lf 8781587010278994346006) (lf 3219847) (lf 3219847))) (node (node (lf 95118293082253) (lf 981870486714236956) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 1080976068271849548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 7674521149379438624776) (lf 119311307415701) (lf 119311307415701)) (node (lf 3424567) (lf 7305658340891777351716) (lf 3424567) (lf 3424567))) (node (node (lf 99516339626131) (lf 1035920280117755944) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363716796102272647188) (lf 131948912394340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101313240) (lf 8191237149027105013768) (lf 15101313240) (lf 15101313240)) (node (lf 3359083) (lf 7969849217236121141290) (lf 3359083) (lf 3359083))) (node (node (lf 6375596059) (lf 94565114347564) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130507970141470742) (lf 13624713411) (lf 13624713411)) (node (lf 7449927727) (lf 7453340366678639755276) (lf 7449927727) (lf 7449927727)) (lf 94564711235595))) (node (node (node (lf 2483101701) (lf 1080983764853276683) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 8855446063959214129210) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697804) (lf 1130522266477199422) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3195149) (lf 7674611231267590848538) (lf 3195149) (lf 3195149))) (node (node (lf 647215) (lf 8855473069064303984668) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1080980466318360660) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 936823494652723208) (lf 5973401685) (lf 5973401685)) (node (lf 3260743) (lf 1044931881579446308) (lf 3260743) (lf 3260743))) (node (node (lf 14563860629) (lf 7084360466799689891884) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 1130494775062216712) (lf 1531963) (lf 1531963)) (node (lf 61029808365607) (lf 1044953869933281288) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424627) (lf 7674737344151785357360) (lf 3424627) (lf 3424627))) (node (node (lf 1335331) (lf 8855301945472603127860) (lf 1335331) (lf 1335331)) (node (lf 116561924366530) (lf 1130514567479771162) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507192074449) (lf 8781559983183671934988) (lf 132507192074449) (lf 132507192074449)) (lf 1035926879670681652))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486457142587358347328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 999910175803162698) (lf 6510223437) (lf 6510223437)) (node (lf 3375389) (lf 1044949473094664218) (lf 3375389) (lf 3375389))) (node (node (lf 5435957261) (lf 8264952085320225423400) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1008926169741606998) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 7231871349203642138632) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473749) (lf 7453277330577507614758) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897477251082) (lf 8043645201829859950636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 1130493675819008012) (lf 4362592315) (lf 4362592315)) (node (lf 8781695141208057757862) (lf 8781343810401557757964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408255) (lf 1044949475510583358) (lf 3408255) (lf 3408255))) (node (node (lf 1351717) (lf 981883680853770292) (lf 1351717) (lf 1351717)) (node (lf 5973352519) (lf 16846225440) (lf 5973352519) (lf 5973352519)) (node (lf 2056439) (lf 891795194289324054) (lf 2056439) (lf 2056439)) (lf 954868679756480523))) (node (node (node (lf 1138699) (lf 7822230220953321111580) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 1008911876761583680) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 7305541231908302716936) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 972874282441244704) (lf 3244331) (lf 3244331))) (node (node (lf 1812127763) (lf 864783494545932328) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 8486511200076538052698) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 105784551419033653416149022) (lf 7453277314084833198088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375457) (lf 7674737338654227218470) (lf 3375457) (lf 3375457))) (node (node (lf 18143888187405) (lf 8855392013067104190508) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 1130494775867523092) (lf 4362592305) (lf 4362592305)) (node (lf 16175177933) (lf 8191102043237306908684) (lf 16175177933) (lf 16175177933)) (node (lf 1008898681950502923) (lf 8191291226307494019142) (lf 1008898681950502923) (lf 1008898681950502923))) (node (node (lf 810740302977712260) (lf 98963160858676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979607107) (lf 1130511269750145062) (lf 58829979607107) (lf 58829979607107)) (node (lf 16510681304) (lf 7305766419586253045782) (lf 16510681304) (lf 16510681304)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335431) (lf 126450683002891) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 8855392020763685584954) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1130514568956166192) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293443) (lf 6125057707475405668378) (lf 3293443) (lf 3293443))) (node (node (lf 112710479093893) (lf 1080949679992782876) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 981896876067078220) (lf 4228259887) (lf 4228259887)) (node (lf 118761551593620) (lf 693629111553441800) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227961) (lf 8191102056431446442020) (lf 3227961) (lf 3227961))) (node (node (lf 14295474325) (lf 981877084455125032) (lf 14295474325) (lf 14295474325)) (node (lf 99517749035156) (lf 137999716098084) (lf 99517749035156) (lf 99517749035156)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483)) (node (lf 3506539) (lf 1044943976610185258) (lf 3506539) (lf 3506539))) (node (node (lf 10671579287) (lf 7084387492795500675124) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1130517865746268182) (lf 14161600707) (lf 14161600707)) (node (lf 16108085422) (lf 7453367388276404027404) (lf 16108085422) (lf 16108085422)) (lf 94565113888779))) (node (node (node (lf 4630618117) (lf 1035951066443415563) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289417) (lf 1035930175990972474) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1130512371275055172) (lf 5436465223) (lf 5436465223)) (node (lf 3162383) (lf 7231979445490303877146) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 7822194198753371848744) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 6272631650169745866760) (lf 15101272277) (lf 15101272277)) (node (lf 3162443) (lf 7969849213937586257956) (lf 3162443) (lf 3162443))) (node (node (lf 118757323341960) (lf 8043591158634331406380) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629418) (lf 1130511267736879112) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1612349146651181094) (lf 7010429357724455305228) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3449251) (lf 7453367415764194721854) (lf 3449251) (lf 3449251))) (node (node (lf 3422904355) (lf 8265060178308352278580) (lf 3422904355) (lf 3422904355)) (node (lf 116561924366468) (lf 138004279803930) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507057856689) (lf 7010456383720266088468) (lf 132507057856689) (lf 132507057856689)) (lf 918836583665713163))) (node (node (node (lf 1122439) (lf 7527028272577902870556) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 1008911876090413120) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223377) (lf 972891876573773904) (lf 6510223377) (lf 6510223377)) (node (lf 3178785) (lf 936838887815544864) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 8855247895680004816936) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 1080983764853276758) (lf 132504104607919) (lf 132504104607919)) (node (lf 1126021967331868874) (lf 7969741112153366380552) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408215) (lf 8781442903887011250214) (lf 3408215) (lf 3408215))) (node (node (lf 120407060603027) (lf 8855301941074556616748) (lf 120407060603027) (lf 120407060603027)) (node (lf 516155) (lf 1130507969470382092) (lf 516155) (lf 516155)) (node (lf 16175145191) (lf 936825693675978764) (lf 16175145191) (lf 16175145191)) (node (lf 3539327) (lf 7969885260326791331908) (lf 3539327) (lf 3539327))) (node (node (lf 55528894308389) (lf 98963160743988) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436383241) (lf 1130500274499485732) (lf 5436383241) (lf 5436383241)) (node (lf 2056419) (lf 7231871356900223533078) (lf 2056419) (lf 2056419)) (lf 981890281211904064))) (node (node (node (lf 614411) (lf 7084387479601361141788) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1080969471202197568) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1044912088490803208) (lf 6107619411) (lf 6107619411)) (node (lf 3391789) (lf 936853181466918944) (lf 3391789) (lf 3391789))) (node (node (lf 10403094675) (lf 8265060171711282511912) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 119853881786458) (lf 1466419) (lf 1466419)) (node (lf 14967062686) (lf 1044931879700398088) (lf 14967062686) (lf 14967062686)) (node (lf 3514795) (lf 8781541983078813581350) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 1035922479141011500) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441187619047604256) (lf 1130511268542185492) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 7305676342096147333132) (lf 1957999) (lf 1957999)) (node (lf 1035920282332479528) (lf 1044953874094030918) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 2751782947) (lf 1080962874132480052) (lf 2751782947) (lf 2751782947)) (node (lf 99740291233317385788735498) (lf 1130525563401519142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1900760) (lf 1044939577221431318) (lf 1900760) (lf 1900760)) (lf 1080976068271767563))))) (node (node (node (node (node (lf 286725) (lf 1008922871206674443) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 864793389747929146) (lf 127005338443943) (lf 127005338443943)) (node (lf 981896882577490058) (lf 1130507971483648042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2048236) (lf 7674737329858134196246) (lf 2048236) (lf 2048236))) (node (node (lf 1155085) (lf 8043645193033766928412) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8265096220299510841420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3211569) (lf 936856480001851424) (lf 3211569) (lf 3211569))) (node (node (lf 14161240211) (lf 954855486690852904) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1035951066443448416) (lf 12148170915) (lf 12148170915)) (node (lf 53332287299617) (lf 7969849198544423469064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506533) (lf 1044953871946547238) (lf 3506533) (lf 3506533))) (node (node (lf 1302559) (lf 981879283881033772) (lf 1302559) (lf 1302559)) (node (lf 1581232) (lf 1130534358286712852) (lf 1581232) (lf 1581232)) (node (lf 7584211047) (lf 1044928581433901068) (lf 7584211047) (lf 7584211047)) (node (lf 837764092583575563) (lf 1044953874765119568) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1335443) (lf 1035947770123173978) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 8265123232001670463546) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871693) (lf 1130534360165761072) (lf 130305886871693) (lf 130305886871693)) (node (lf 3383707) (lf 7969741122048971030554) (lf 3383707) (lf 3383707))) (node (node (lf 7527046286980976582794) (lf 8486511165991677591580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 112157300392012) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 7674539163777948139528) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506491) (lf 7674611236765148987428) (lf 3506491) (lf 3506491))) (node (node (lf 117110136348821) (lf 1008898682622050344) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228276263) (lf 138003608412254) (lf 4228276263) (lf 4228276263)) (node (lf 55531981545509) (lf 7674755336560062316552) (lf 55531981545509) (lf 55531981545509)) (node (lf 3441009) (lf 7305766433879904206896) (lf 3441009) (lf 3441009))) (node (node (lf 14966841503) (lf 7822284277342989189172) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1130493676758532122) (lf 1613893) (lf 1613893)) (node (lf 202317723713616) (lf 7674737324360576057356) (lf 202317723713616) (lf 202317723713616)) (lf 954862082686615563))) (node (node (node (lf 13221568645) (lf 126452897726564) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915941000) (lf 8043699256020504772672) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 1130514570432561222) (lf 7449731147) (lf 7449731147)) (node (lf 3195157) (lf 7674728324857902694426) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 774711501998358568) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 8855446078252865290324) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905947) (lf 7969732104954111623176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457357) (lf 7969930278730879074340) (lf 3457357) (lf 3457357))) (node (node (lf 32437539397651) (lf 8855247897879028072492) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276699) (lf 1130525561388253192) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777095) (lf 8781325796003048243212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 8781532989073698357310) (lf 3416479) (lf 3416479))) (node (node (lf 15235063971) (lf 954862082821095476) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 138000520839200) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367919390896) (lf 7453250299084138692628) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1008908580441292858))) (node (node (node (lf 2751537157) (lf 756690506016423964) (lf 2751537157) (lf 2751537157)) (node (lf 837765199679471754) (lf 8265123235300205346880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178579089) (lf 138004280361054) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260709) (lf 972868784883023904) (lf 3260709) (lf 3260709))) (node (node (lf 14026940557) (lf 837761896781660200) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 126450683117654) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (node (lf 3391835) (lf 8191210143922015158310) (lf 3391835) (lf 3391835))) (node (node (lf 8043618172539944263818) (lf 918828889097732140) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1130525561656688652) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076801099) (lf 7674584201973245181964) (lf 61030076801099) (lf 61030076801099)) (node (lf 774711497837576203) (lf 7969930296323065118788) (lf 774711497837576203) (lf 774711497837576203))) (node (node (lf 99517413499043) (lf 981883681927544884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658411016) (lf 1130517866685792292) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691)) (lf 105560230330379)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557293109332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 7822338323837052616762) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 1130517867088445482) (lf 44535388921869) (lf 44535388921869)) (node (lf 25636356158) (lf 7969930271034297679894) (lf 25636356158) (lf 25636356158))) (node (node (lf 81000833945388945089052676) (lf 918820093004709916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 1008918473160179788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623764) (lf 7231799291609604079624) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3391797) (lf 936859778536783904) (lf 3391797) (lf 3391797))) (node (node (lf 10537312403) (lf 981877083784003624) (lf 10537312403) (lf 10537312403)) (node (lf 837768498751226002) (lf 1080987063388291168) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1585320401054597152) (lf 7453367386077380771848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457383) (lf 7969786166841337839658) (lf 3457383) (lf 3457383))) (node (node (lf 6375612447) (lf 1008900881645305900) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 1130494776001740822) (lf 5570650179) (lf 5570650179)) (node (lf 61030076833871) (lf 7969786150348663422988) (lf 61030076833871) (lf 61030076833871)) (lf 981879282806915079))) (node (node (node (lf 1089541) (lf 119855827992666) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 8855419042361449857082) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 1130514569895690302) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260681) (lf 7231889373497756303386) (lf 3260681) (lf 3260681))) (node (node (lf 253963) (lf 85769021325340) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 1008922871206690900) (lf 11879702695) (lf 11879702695)) (node (lf 12617996333166656798742) (lf 747672307484590088) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162439) (lf 7453277329477995986980) (lf 3162439) (lf 3162439))) (node (node (lf 10256777031044682629126) (lf 1035920280386322472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434217) (lf 1130488177992351752) (lf 434217) (lf 434217)) (node (lf 13134604253569890156580) (lf 1044949471886704648) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539313) (lf 8781505959779352690736) (lf 3539313) (lf 3539313))) (node (node (lf 10625756950164884652048) (lf 864790091213045812) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 1130507970409906202) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192107241) (lf 7674755338759085572108) (lf 132507192107241) (lf 132507192107241)) (lf 98962757812235))) (node (node (node (lf 11074183301) (lf 131948912345099) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 8043735284817523802176) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 138004280164422) (lf 1712209) (lf 1712209)) (node (lf 3162395) (lf 7674755346455666966554) (lf 3162395) (lf 3162395))) (node (node (lf 1140957193) (lf 7822230227550390878248) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 1035944469642133588) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275482) (lf 6272640657369000624136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375445) (lf 7010555472807673069606) (lf 3375445) (lf 3375445))) (node (node (lf 50031738707987) (lf 837764095804915756) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 1130485979237498892) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539325) (lf 1044943977952362558) (lf 3539325) (lf 3539325))) (node (node (lf 12013887651) (lf 8486457135990288580660) (lf 12013887651) (lf 12013887651)) (node (lf 5436399685) (lf 138002265882656) (lf 5436399685) (lf 5436399685)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059)) (lf 102263910383674))) (node (node (node (lf 11342520453) (lf 8264916049926136627228) (lf 11342520453) (lf 11342520453)) (node (lf 24741897609229) (lf 8855419045659984740416) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 6051162634893771505672) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3227943) (lf 909820588183601184) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 8265006128515753967656) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1080990361923141718) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338127) (lf 1044928581165465608) (lf 6510338127) (lf 6510338127)) (node (lf 3539291) (lf 7674728331454972461094) (lf 3539291) (lf 3539291))) (node (node (lf 18143888236565) (lf 954857685714108460) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 1130488178797658132) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630363545429098538) (lf 7453232280287582666764) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 954855489039663144) (lf 1044957172494745668) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 6641602578041397330052) (lf 1008905279691817012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829040083011) (lf 1130496976098770982) (lf 58829040083011) (lf 58829040083011)) (node (lf 958517) (lf 7305703369191469744150) (lf 958517) (lf 958517)) (lf 981896874993221643)))) (node (node (node (node (lf 1597573) (lf 123151745466379) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 918836585679126586) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 1130507971886301232) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3227907) (lf 765696601867157530) (lf 3227907) (lf 3227907))) (node (node (lf 112710479126669) (lf 1008892084881113116) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8265123241897275113548) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 8191029983444245594120) (lf 118761551708356) (lf 118761551708356)) (node (lf 3522871) (lf 7453232293481722200100) (lf 3522871) (lf 3522871))) (node (node (lf 117110136283283) (lf 92366090977320) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1080990361923174502) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101313232) (lf 1044942874816839688) (lf 15101313232) (lf 15101313232)) (node (lf 3391851) (lf 8191210146121038413866) (lf 3391851) (lf 3391851))) (node (node (lf 4228112407) (lf 1080958476085919788) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1130511268676403222) (lf 14161584323) (lf 14161584323)) (node (lf 16108085478) (lf 7674701295563557027852) (lf 16108085478) (lf 16108085478)) (lf 1035922479140667399))) (node (node (node (lf 4630585349) (lf 123154362826848) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 1035930175722520634) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062962225558880396) (lf 1130525565012131902) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244301) (lf 8191120065332397817882) (lf 3244301) (lf 3244301))) (node (node (lf 81605370723245044590002182) (lf 1080949679992946716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8265123246295321624660) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 972852292208558088) (lf 6510288983) (lf 6510288983)) (node (lf 3408201) (lf 7305766427282834440228) (lf 3408201) (lf 3408201))) (node (node (lf 14563860617) (lf 7527082324569524437036) (lf 14563860617) (lf 14563860617)) (node (lf 34638576115739) (lf 1130496974085505032) (lf 34638576115739) (lf 34638576115739)) (node (lf 56631493189671) (lf 8781623031379431981064) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473779) (lf 7969885249331675054128) (lf 3473779) (lf 3473779))) (node (node (lf 2617548835) (lf 7822338320538517733428) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1130517866014703642) (lf 112163408068740) (lf 112163408068740)) (node (lf 132507192074417) (lf 7969930265536739541004) (lf 132507192074417) (lf 132507192074417)) (lf 98963160465419))) (node (node (node (lf 188423) (lf 131948912394251) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 954868681233039424) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 1130525565817438282) (lf 7583965261) (lf 7583965261)) (node (lf 3473693) (lf 8781650062872800903194) (lf 3473693) (lf 3473693))) (node (node (lf 2214731785) (lf 810740298614734888) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 119853479051350) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 7305658325498614562824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490133) (lf 7969786164642314584102) (lf 3490133) (lf 3490133))) (node (node (lf 85232590957989897410068490) (lf 864785693166534700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 1130494775330652172) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 855760899175350284) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441023) (lf 8191327250706466537534) (lf 3441023) (lf 3441023))) (node (node (lf 55528894275619) (lf 1008905279020646452) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 138004682096672) (lf 5436399625) (lf 5436399625)) (node (lf 2023651) (lf 999881586956828694) (lf 2023651) (lf 2023651)) (lf 105562176667712))) (node (node (node (lf 106507) (lf 8264952078723155656732) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8855446067257749012544) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 7453115184498247565320) (lf 6107603027) (lf 6107603027)) (node (lf 3260715) (lf 999895880608120864) (lf 3260715) (lf 3260715))) (node (node (lf 3422773267) (lf 8855301938875533361192) (lf 3422773267) (lf 3422773267)) (node (lf 8855301943827497320592) (lf 1008926170412744794) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034212570) (lf 7674638242969750470664) (lf 15034212570) (lf 15034212570)) (node (lf 3408225) (lf 7969885243834116915238) (lf 3408225) (lf 3408225))) (node (node (lf 1279039888305635340) (lf 981879282807259180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592289) (lf 1130496974890811412) (lf 4362592289) (lf 4362592289)) (node (lf 16175177901) (lf 1044926382410612748) (lf 16175177901) (lf 16175177901)) (node (lf 92365687947271) (lf 1044949476047454278) (lf 92365687947271) (lf 92365687947271))) (node (node (lf 810742502000967812) (lf 1080962874132430900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1130512369261789222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2015464) (lf 7453340372176197894166) (lf 2015464) (lf 2015464)) (lf 112156897542155)))) (node (node (node (node (lf 1597575) (lf 7114244107) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 981886979388653626) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1130517867491098672) (lf 130306155323595) (lf 130306155323595)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 112711552966797) (lf 8265123215508996046876) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8855419052257054507084) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721043) (lf 6051225685288554807304) (lf 52232775721043) (lf 52232775721043)) (node (lf 3277113) (lf 1044926384021225508) (lf 3277113) (lf 3277113))) (node (node (lf 12147925125) (lf 981877084857778216) (lf 12147925125) (lf 12147925125)) (node (lf 12148048020) (lf 138000118751274) (lf 12148048020) (lf 12148048020)) (node (lf 7181475939) (lf 7969885227341442498568) (lf 7181475939) (lf 7181475939)) (node (lf 3539307) (lf 7674755355251759988778) (lf 3539307) (lf 3539307))) (node (node (lf 12819095707) (lf 8043618184630142189620) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1130525562327777302) (lf 15235342531) (lf 15235342531)) (node (lf 131957436235950) (lf 7674728317161321299980) (lf 131957436235950) (lf 131957436235950)) (lf 94567328989228))) (node (node (node (lf 4630814725) (lf 123154362876000) (lf 4630814725) (lf 4630814725)) (node (lf 792726454291169416) (lf 8855473085556978401338) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 1130517868833275972) (lf 6376005711) (lf 6376005711)) (node (lf 3211535) (lf 7305766421785276301338) (lf 3211535) (lf 3211535))) (node (node (lf 1433745) (lf 774711500656181288) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8855419056655101018196) (lf 16040583343) (lf 16040583343)) (node (lf 1777877) (lf 7231862342004387381256) (lf 1777877) (lf 1777877)) (node (lf 3195211) (lf 1044939578160955428) (lf 3195211) (lf 3195211))) (node (node (lf 14496743572) (lf 8264952087519248678956) (lf 14496743572) (lf 14496743572)) (node (lf 1414164371814629402) (lf 1130512367248523272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1612345298024710182) (lf 6051207673089068548108) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3187075) (lf 7674728344649111994430) (lf 3187075) (lf 3187075))) (node (node (lf 6644129827) (lf 918833286741590068) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 1130534358689366042) (lf 1630279) (lf 1630279)) (node (lf 132507057660081) (lf 855765297221861396) (lf 132507057660081) (lf 132507057660081)) (lf 954865381221548043))) (node (node (node (lf 1237127) (lf 7822176177757792567324) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 105559827857472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965201) (lf 1130522267685158992) (lf 7583965201) (lf 7583965201)) (node (lf 3211553) (lf 855775192826560544) (lf 3211553) (lf 3211553))) (node (node (lf 5436088337) (lf 7084387486198430908456) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766697) (lf 123152013983830) (lf 106114751766697) (lf 106114751766697)) (node (lf 1126021967331868826) (lf 8191102041038283653128) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3424599) (lf 7231979452087373643814) (lf 3424599) (lf 3424599))) (node (node (lf 120409073885339) (lf 7822338316140471222316) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 1130511268005314572) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404841) (lf 6125057699778824273932) (lf 132506789404841) (lf 132506789404841)) (node (lf 756690501989793803) (lf 8191246189211708604484) (lf 756690501989793803) (lf 756690501989793803))) (node (node (lf 55528894341157) (lf 1080962874132316212) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 1130507971080994852) (lf 5973254153) (lf 5973254153)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403)) (lf 1008911876090232843))) (node (node (node (lf 1155211) (lf 7527109337371195686940) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1035933474525855808) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 1044916486537379848) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 972881979022753824) (lf 3457325) (lf 3457325))) (node (node (lf 10403111059) (lf 918826689671823400) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 1080983764853358682) (lf 434227) (lf 434227)) (node (lf 1843297) (lf 8781442887394336833544) (lf 1843297) (lf 1843297)) (node (lf 3375461) (lf 1044946175365038118) (lf 3375461) (lf 3375461))) (node (node (lf 10537353364) (lf 94565114232876) (lf 10537353364) (lf 10537353364)) (node (lf 12953567408) (lf 1130512368053829652) (lf 12953567408) (lf 12953567408)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895)) (node (lf 92368037298216) (lf 8781623065464292442182) (lf 92368037298216) (lf 92368037298216))) (node (node (lf 3154452519) (lf 7822284280641524072506) (lf 3154452519) (lf 3154452519)) (node (lf 120410282221763) (lf 138004279902246) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 8781505945485701529622) (lf 2056411) (lf 2056411)) (lf 116557292945492))))) (node (node (node (node (node (lf 286739) (lf 116554944118795) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 8486367067296275890234) (lf 127005338427555) (lf 127005338427555)) (node (lf 119860392116362) (lf 1130511270018580522) (lf 119860392116362) (lf 119860392116362)) (node (lf 7449862207) (lf 7969885235038023893014) (lf 7449862207) (lf 7449862207))) (node (node (lf 42333143932933) (lf 8265006121918684200988) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 954875277900152908) (lf 130304007577765) (lf 130304007577765)) (node (lf 981901281160872082) (lf 6272568599774962565128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244337) (lf 127556502716448) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 8486457129393218813992) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 123152416669792) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457315920) (lf 8191210127429340741640) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359079) (lf 1044957170481479718) (lf 3359079) (lf 3359079))) (node (node (lf 2214846491) (lf 8855419034664868462636) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1130488178931875862) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 8781415867995595816972) (lf 7584211023) (lf 7584211023)) (node (lf 837764098019508268) (lf 8781623070961850581072) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1597587) (lf 1035947767908483083) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 981886980059775034) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323589) (lf 1130511271360757822) (lf 130306155323589) (lf 130306155323589)) (node (lf 3178761) (lf 8191102050933888303130) (lf 3178761) (lf 3178761))) (node (node (lf 7527046286980775231620) (lf 1008892085552283676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1080976068271964236) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 8191047997842755108872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522875) (lf 7969759141945038684196) (lf 3522875) (lf 3522875))) (node (node (lf 117110136283269) (lf 8855446054063609479208) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228177943) (lf 138004682154094) (lf 4228177943) (lf 4228177943)) (node (lf 1603345245797105732) (lf 1044946173351772168) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457393) (lf 7969849220534656024624) (lf 3457393) (lf 3457393))) (node (node (lf 999903581552459926) (lf 864790090273521716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5704884293) (lf 1130494776270176282) (lf 5704884293) (lf 5704884293)) (node (lf 202317723713584) (lf 7969885229540465754124) (lf 202317723713584) (lf 202317723713584)) (lf 98965106901044))) (node (node (node (lf 10000375941) (lf 126450683117579) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 918839883811356736) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 936857581996605510) (lf 6375989319) (lf 6375989319)) (node (lf 3162391) (lf 1044942876024799258) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 6862999535715749363752) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 1035944469373681748) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909840411) (lf 8191093033839028895752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490125) (lf 8781587017975575740452) (lf 3490125) (lf 3490125))) (node (node (lf 50029725442067) (lf 7084387488397454164012) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911211163) (lf 138004279656456) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777063) (lf 6125012663782550487052) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441021) (lf 7674737351848366751806) (lf 3441021) (lf 3441021))) (node (node (lf 11476983971) (lf 8043735278220454035508) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 138001460477984) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367650955440) (lf 7969885233938512265236) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 102261292744715))) (node (node (node (lf 2751602697) (lf 756690506419077148) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 981890278594658368) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 1130534363252768862) (lf 131956429430988) (lf 131956429430988)) (node (lf 3309861) (lf 127554489204768) (lf 3309861) (lf 3309861))) (node (node (lf 11879456905) (lf 7822284270745919422504) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 7114358870) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332690034775) (lf 7305676339897124077576) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440987) (lf 1044939578295173158) (lf 3440987) (lf 3440987))) (node (node (lf 8043618171440365453450) (lf 954857684774584364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935583406) (lf 138004279689228) (lf 105565935583406) (lf 105565935583406)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459)) (node (lf 810740295393411083) (lf 8191291225207982391364) (lf 810740295393411083) (lf 810740295393411083))) (node (node (lf 99517413531813) (lf 8855419039062914973748) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1130525563267301412) (lf 1663051) (lf 1663051)) (node (lf 1126035161941164210) (lf 1044926383081701398) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 105562445267008)))) (node (node (node (node (lf 1106053) (lf 119855827861590) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 8043699252721969889338) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 1130525563669954602) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 8191291199919214952470) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 954848890023739420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 1035940071327055948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308434414017740820) (lf 7305586267904576503816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3424565) (lf 999913472794427424) (lf 3424565) (lf 3424565))) (node (node (lf 12147925139) (lf 1008898681950879784) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 126450951569508) (lf 1482805) (lf 1482805)) (node (lf 123710025179345) (lf 7674728314962298044424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506535) (lf 7231979454286396899370) (lf 3506535) (lf 3506535))) (node (node (lf 2080595991) (lf 8855446056262632734764) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 1130496975025029142) (lf 6644392003) (lf 6644392003)) (node (lf 7449960527) (lf 7231979437793722482700) (lf 7449960527) (lf 7449960527)) (lf 981879286095626284))) (node (node (node (lf 872488965) (lf 119853881704459) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 1008908577824047162) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062963875027697860) (lf 936853183950094398) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3293449) (lf 7305676349792728727578) (lf 3293449) (lf 3293449))) (node (node (lf 385035) (lf 1080949679992897564) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 1035944469373567060) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 855758700152094728) (lf 1777753) (lf 1777753)) (node (lf 3211591) (lf 7969786163542802956324) (lf 3211591) (lf 3211591))) (node (node (lf 86871553228934) (lf 8855473075661373751336) (lf 86871553228934) (lf 86871553228934)) (node (lf 532521) (lf 137997836353544) (lf 532521) (lf 532521)) (node (lf 1603345245796859940) (lf 8781587002582412951560) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3359091) (lf 7305793455477668479024) (lf 3359091) (lf 3359091))) (node (node (lf 87046201075363972919820304) (lf 8486367063997741006900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 1130511268944838682) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192107217) (lf 8191264172823892541452) (lf 132507192107217) (lf 132507192107217)) (lf 1035926879402246196))) (node (node (node (lf 13221666949) (lf 126450951569419) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8265096213702441074752) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 1130534361642156102) (lf 6510223439) (lf 6510223439)) (node (lf 3195163) (lf 8781559990880253329434) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 810740297675210792) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 8855473099850629562452) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224209946) (lf 6494001586253917896712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391829) (lf 7231916401692590342182) (lf 3391829) (lf 3391829))) (node (node (lf 85231410240267290920763402) (lf 7822284272944942678060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 1130488178260787212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394310) (lf 7453178237092054122508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359103) (lf 7969930293024530235454) (lf 3359103) (lf 3359103))) (node (node (lf 15235113123) (lf 954862084163272756) (lf 15235113123) (lf 15235113123)) (node (lf 5973270597) (lf 138002668584992) (lf 5973270597) (lf 5973270597)) (node (lf 679987) (lf 792716001010778134) (lf 679987) (lf 679987)) (lf 1080966172666970123))) (node (node (node (lf 11342585993) (lf 8486276978811053899804) (lf 11342585993) (lf 11342585993)) (node (lf 26941055082509) (lf 1008911876358930496) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430928) (lf 6124949611188743929864) (lf 131956429430928) (lf 131956429430928)) (node (lf 3309863) (lf 855780690384781344) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 864783494143279144) (lf 1543675923) (lf 1543675923)) (node (lf 7084346957107568115856) (lf 131948912394326) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087639) (lf 7231916385199915925512) (lf 6376087639) (lf 6376087639)) (node (lf 3277151) (lf 7969876236634862157862) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 8486457131592242069548) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 137998641659924) (lf 105015844126878) (lf 105015844126878)) (node (lf 1630363545428901930) (lf 7674593209172499939340) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 92368037134376) (lf 1044946177512521798) (lf 92368037134376) (lf 92368037134376))) (node (node (lf 810742502202319010) (lf 8855446060660679245876) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979623499) (lf 1130500274633703462) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 1044931880639922198) (lf 2023655) (lf 2023655)) (lf 981896878281670732)))) (node (node (node (node (lf 1138823) (lf 9060515926) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 954865382295502906) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 1130511270421233712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3252619) (lf 855768595756744730) (lf 3252619) (lf 3252619))) (node (node (lf 112711552868493) (lf 85768618557468) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 981896875664425036) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 1044917586049024008) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178809) (lf 7674593222366639472676) (lf 3178809) (lf 3178809))) (node (node (lf 10537312389) (lf 1080956277062549544) (lf 10537312389) (lf 10537312389)) (node (lf 12148162724) (lf 137998105485324) (lf 12148162724) (lf 12148162724)) (node (lf 123709958062288) (lf 8781532959386884407304) (lf 123709958062288) (lf 123709958062288)) (node (lf 3441003) (lf 8781505956480817807402) (lf 3441003) (lf 3441003))) (node (node (lf 6375596055) (lf 1035922479409578028) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 131957436235950) (lf 7969849200743446724620) (lf 131957436235950) (lf 131957436235950)) (lf 1035922481355735084))) (node (node (node (lf 1409392645) (lf 123152013983755) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 102261695742010) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027648652) (lf 138004280098878) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3260685) (lf 8781415875692177211418) (lf 3260685) (lf 3260685))) (node (node (lf 1187979) (lf 6641602578033813061672) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 981901273710936148) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 127552475889672) (lf 6510288981) (lf 6510288981)) (node (lf 3457353) (lf 7453340379872779288612) (lf 3457353) (lf 3457353))) (node (node (lf 14563844233) (lf 7822230229749414133804) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1130500272620437512) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 1044957168468213768) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 7969930285327948841008) (lf 3506547) (lf 3506547))) (node (node (lf 2885984291) (lf 918833285802065972) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 1130522264061280282) (lf 116561454579844) (lf 116561454579844)) (node (lf 132507191877809) (lf 1044949472155140108) (lf 132507191877809) (lf 132507191877809)) (lf 864793387331960839))) (node (node (node (lf 319495) (lf 6641584557038233780252) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 8855392024062220468288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 138004280197194) (lf 62128917192781) (lf 62128917192781)) (node (lf 3490077) (lf 765702099425329184) (lf 3490077) (lf 3490077))) (node (node (lf 3288473609) (lf 8486313014205142695976) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783081) (lf 1035947767908483158) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610245001371) (lf 7453232278088559411208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3539285) (lf 8191147093527231856678) (lf 3539285) (lf 3539285))) (node (node (lf 102815008792731) (lf 8486367059599694495788) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 1130496974353940492) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 891789696731185164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473791) (lf 8781623061066245931070) (lf 3473791) (lf 3473791))) (node (node (lf 29140078370853) (lf 98962758090804) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 1130494776941264932) (lf 5973270537) (lf 5973270537)) (node (lf 2023635) (lf 1044925283570057238) (lf 2023635) (lf 2023635)) (lf 105558888153099))) (node (node (node (lf 221195) (lf 8486313007608072929308) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1035933474257403968) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933443) (lf 7674476113383164837896) (lf 5704933443) (lf 5704933443)) (node (lf 3309867) (lf 882809985133166624) (lf 3309867) (lf 3309867))) (node (node (lf 5570256915) (lf 7822338313941447966760) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497287824) (lf 8855446081551400173658) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123160269373598) (lf 7969786148149640167432) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440993) (lf 8191246172719034187814) (lf 3440993) (lf 3440993))) (node (node (lf 1279038238836817932) (lf 1008900880974135340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 1130500273425743892) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906480301) (lf 7010528436916257636364) (lf 15906480301) (lf 15906480301)) (node (lf 92368037249064) (lf 8781587036667273412678) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 810742502202318980) (lf 1035926877456089140) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291179273090748661770) (lf 1130514568285077542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2015448) (lf 7969849206241004863510) (lf 2015448) (lf 2015448)) (lf 1035940071326973963)))) (node (node (node (node (lf 1204363) (lf 131950455947350) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 1008908577555529786) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 1130522265537675312) (lf 114912724082829) (lf 114912724082829)) (node (lf 3416479) (lf 6272640667264605274138) (lf 3416479) (lf 3416479))) (node (node (lf 6346382602072256233604) (lf 8486484144393913319452) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8486511192379956658252) (lf 3154468903) (lf 3154468903)) (node (lf 48934106587159) (lf 6125012661583527231496) (lf 48934106587159) (lf 48934106587159)) (node (lf 3359035) (lf 8781397866791225835556) (lf 3359035) (lf 3359035))) (node (node (lf 14295408773) (lf 8855419032465845207080) (lf 14295408773) (lf 14295408773)) (node (lf 516135) (lf 138000521404464) (lf 516135) (lf 516135)) (node (lf 7181492323) (lf 8191246156226359771144) (lf 7181492323) (lf 7181492323)) (node (lf 3285391) (lf 8191264189316566958122) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 8264979113515059462196) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 138004279771158) (lf 14161633475) (lf 14161633475)) (node (lf 16040902830) (lf 1044942875085275148) (lf 16040902830) (lf 16040902830)) (lf 1080958476085461003))) (node (node (node (lf 9463472261) (lf 123152416636939) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915957412) (lf 1080966172667363386) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 1130525565414785092) (lf 7449747535) (lf 7449747535)) (node (lf 3244303) (lf 7674701303260138422298) (lf 3244303) (lf 3244303))) (node (node (lf 1302667) (lf 8043555127638289121320) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1008922871475208276) (lf 1450033) (lf 1450033)) (node (lf 1843417) (lf 7305649318299359805448) (lf 1843417) (lf 1843417)) (node (lf 3260747) (lf 7674728330355460833316) (lf 3260747) (lf 3260747))) (node (node (lf 14496743560) (lf 810742497637990444) (lf 14496743560) (lf 14496743560)) (node (lf 1414164371814563866) (lf 1130514566271811592) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1612349146650951718) (lf 6272568601973985820684) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3219847) (lf 7969876249829001691198) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 8486421107193269551156) (lf 11208532131) (lf 11208532131)) (node (lf 6912925767) (lf 137999715434528) (lf 6912925767) (lf 6912925767)) (node (lf 132506789224625) (lf 7453223277486374420500) (lf 132506789224625) (lf 132506789224625)) (lf 102260353220619))) (node (node (node (lf 1368199) (lf 756690505076899868) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 1035933474257289280) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 1130525566220091472) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244321) (lf 882796790993436704) (lf 3244321) (lf 3244321))) (node (node (lf 5436219409) (lf 8043618178033072422952) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 1035951066443415638) (lf 132503030833321) (lf 132503030833321)) (node (lf 1126021967331803290) (lf 1044926382142177288) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3473751) (lf 7305766428382346068006) (lf 3473751) (lf 3473751))) (node (node (lf 120409073868947) (lf 918828887755554860) (lf 120409073868947) (lf 120409073868947)) (node (lf 516127) (lf 1130512367516958732) (lf 516127) (lf 516127)) (node (lf 15638257833) (lf 7231862344203410636812) (lf 15638257833) (lf 15638257833)) (node (lf 810733698323546123) (lf 1044943978355015748) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 88253503491431971867082756) (lf 8265123228703135580212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352457) (lf 1130511269615927332) (lf 5973352457) (lf 5973352457)) (node (lf 2056371) (lf 7453232285785140805654) (lf 2056371) (lf 2056371)) (lf 105559827677195))) (node (node (node (lf 1269899) (lf 8043618171436002656284) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8855473088855513284672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 5682272789415183171592) (lf 14295916739) (lf 14295916739)) (node (lf 3506477) (lf 999903577189629984) (lf 3506477) (lf 3506477))) (node (node (lf 12013723795) (lf 954855485751328808) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1035947768177016922) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018385) (lf 7231979435594699227144) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391845) (lf 7969930279830390702118) (lf 3391845) (lf 3391845))) (node (node (lf 10537353356) (lf 1080958476085805100) (lf 10537353356) (lf 10537353356)) (node (lf 12953567408) (lf 1130514567077117972) (lf 12953567408) (lf 12953567408)) (node (lf 7584211051) (lf 7674611223571009454092) (lf 7584211051) (lf 7584211051)) (node (lf 92366090600459) (lf 1071984267951456326) (lf 92366090600459) (lf 92366090600459))) (node (node (lf 6912548903) (lf 864793388808405050) (lf 6912548903) (lf 6912548903)) (node (lf 981896882577490058) (lf 1130534359494672422) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056379) (lf 7305793441184017317910) (lf 2056379) (lf 2056379)) (lf 116554004594699))))))
set_option maxRecDepth 524288 in
private def p31677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc8348c25055e0dbc0d08644a0d340c45ff824b00fa065c13386030bfe0afc14682b504ca009430c8bbd00ee41ac83480db17a941ae2ff82b5049601f4132801b0d7e406406481a518cd41a614c80570bfe41a2818c24b032e099c2ff827f050a304c6128079052e1e3c0c281a50342319c5d08bd52032015406d903117fe086c834d02920cf0dc41b350318f1e0614125819704fe304c03c8285184a0a5c0d28c67203206845d0805517aa036c05a863b0c1e1a0c06380c304ce06fc81882c920c7084c104503197aa092c0cb82852061418601880688c8b0c8c5d046138e7a19a2125c24b017e418a125cb69032e41845ea80cf055e01d4301861318260a441259063018606940d0819d18ce2e845de816f00aa40648178645016a0a7c5ff906584520822831c19720724182125c19720c20abc35f801b01922da40cb8bd5004a18645de816f0c26304c3018291037e2ffc14f80570052033c81780750bfa06940d0840718ce2e8462c901901e6131c125461396d2065c8308bd5019e40bc157807504ce17fc2fe827904ca2fac0128029007218645de816f011618c4307864d0c260dac0d281a1080e319c5d08c5901e6131c0a846138c322fac0cb826706e22da401c8bd5019e40bc03a8bbd02de022c31986130cba06aa830c6030bfe0a3c1498081056a417282fc29320bb070413246bf832e17fc05d80bd06d60b841c2424b82a202d4327873f0c79065e0cb9051182601e45ea902f0f1e02ec05f81a5034206746338ba1177a406443480f30496033c06a80dd16d22d24631803f0146102420f842918b2310c263838902a20fd4328871f0d7d092e079805500f217fc2fe8645016a0924125814f14561934274860f0cb606b2322c0f300aa191282dc1ab20b302d482ad0230cb5413e098817ca07b00fc038501f8bfe17f480ec07f02c921a680e816f00fa2da23c7c5ff207a0d9a3c6c0f3016a191631d863d0c7e183c30986170cb6193c32481ad02a2139c0964619833a4002085c1ab0216197439f8644832f065c2ff861906dd065e43481968c33186415c82af17fe086c61246198bfe413c0cb861906cd065e2fe878f0f1a065c8288c13017606940d0819d18ce2e845de80f3203e31647e890548c330dc482886191825415e20483f4a0ab313c2538974a09f41448278c12a0a71d4439750518bfe07de04081f6a09f41141b888690c33065c03c9049017a030414a82b9055e2ffc61280570c31413620f8402a09717f427d50498bfe0dba823c083080d186630c8bd4a08b17fc1b350438a3a15ac820c6250e2521a62fe80bb017e06940ce8c67177a2f5427784e9098e407462c840310d225dc0bf841f0a2940fe3a987158e8a1c5281ed037070940ee06e81aaa07317fc81bc2af06dd40d63379033816a1874321503186f23092815c5ff0bfa40aa0fbc2b504c1065e2ff8185032e0dba0f7c1ef002607da817c1850bfe17f40c38189177a2e84816c07f2055065e0c285fd0182065c27d8c66832f17fc2fe819703262e845de902b81fa05a2814c2c9204f02d4812c68320471cf431d50218bfa037c16486830c1e18ec05a84390876405a30cc5ff0bfa036c16486830d12183c30c863b0cc202d480c8c6709ee13f40d7816b203a05945de501f977a2f5480e901900ee17fc2fe84c7130a2524127886b02a205fc0be864f0ca2011c05186130c32102431e86bf07ea02d41c480dd188610a4631501d82d605b40b78b8516d2406e023809ea03317f42238443202f313c7e88c58a02b17fc06180c506dd404e2ff90118176403e05e836ea01b017c15c900b837e0822804c05b20111c9e3ab85a70c43188439350098bfe01c405d80bd01ce401e1c2836aa00b0384038500381ce0bca800c5ff0bfa1a5603f816886d31d4c305436786d2031c1b346238c461a520e5c1c90396179a7ffc4bd0bed1a363a2868c8c4b18943a0c7410c013ff63a185069ff70efc2544ff98a121d0e37a861f8c3e1d0c30041c3838600aa7fbc1191feb0c0c18c4ff38d9e1d1437a468f823605f20e2c601038a1a3a7f8c12106313fbe0d284f89eef16141df8f769fdb12d41df8f7c8e671ccc2e846d18e761b427f5c319009a07c27f4c55b1fcf17bc2fa46e38ea21b8a2f9c55b0be53f962548fe38d9a1b663a886d89fc317fc1a5834d0612097a7efc73b0d1d0b6e17682db0191025604a817e84bb0ad412e4fdd8566097a7edc6090b4a1d3c3a887209fb317ac259847309153f5e1a5834f1fab02040e082b504bd3f4e1cc83fe9fa3020c1cc84069f9f19a439e8682869f17fc1a74fcd87a634827e5c303062d3f262f4852f1f8f180438081c58e761d1a0e1c1c3038a179a7e2c06107853f0e2f785f888bf10e422f450b89d2142a7e0c5631f7f17bc2fb423580b6039c11a80709f7b016c11c80709f77043c0f2802a87ff020c1ff4fb988de02ec27b4fb7967e131c5a24fad81060e4c7d64fb580c20e441e24fb380b63ec607480709f5f016c1e24fad88360ffa7d5c3ef09963ea630086e31f4f1d443a04fa5856e09827d1c1c704b91bfe3a286fe9f4309c47cfc6010cfa1ca43a44f9d8aee18127cdc7510e9d3e6608281628b0711fc240802a8b0316042c180b49f2f0b142d54f9586020d4c19d4f93838e0acc1084f9189ce11ec2654f8f858a09c27c6c3bf07c1) (ReplayFast.packedGroup 6 0x276c4f6847b09de442c479c4cd0ea61b963a286e48cd70cbc124424b975a40ac5c942498bfe0924472824b06a20d54335424b8492092c3a987450dca17f4124891d122a11ec27784cc8f3b1b8437d87588d9f1d14367424b8bfa2474125860c8cd70e04479424b89de2452124c5fd0bfe092451b90070f3a43fc81590f7182a2e4c02a8bc703124314063819f186a19ac6028265049600a45f88407053230b403d844320f119ae06d8079052e446461c859b0b3e168429890270cd6111c5f8854d18514466225911aa18b40ac87b8b93178e062402a8c150f3a17f42ff816902ca009400c802701f6060c88c8c05218a445c61c911b088a44762038c2ca2370a5c03c9078a22f180c064859b0b3e03942ae85c8a18b3054602829700f2036c3ce85fd080e30b488b82bb17e219ac0dc853104a6165433885a12189445e60a8c05052e01e488b8c38a23340ac5c9818900aa17f42ff910704ca027414a82b7080630e4616807b222f111483c510d84ca301287bc35921ed43fe8038bad06b2401c5d68a3721ef0dfc87ac5ff21e925362ff894d06aa256287ac35b14111e76301808100fa0a3c3ce5007946e401c8758baa946f092451b90f5049228dc87b85fd0bfe0d9c1b782dd034a26145dc84ef12f928de87f8bad06b628da87fd02b146e0d6c5c9832317e208c461b4a378bbe17fc4a682dd1412411451b902b06b22e4c191832b17e2268c1148316946f0d645d64249a1fe43d487f90f7222e17fc1248a37220206841b74a378bbe17fc1148ba5062e28dc4d15101970e0c8c5d350ff849244345d685ff0bbe0d6450490ff174a0c5c88089a2a21b177c2e985ff20560e04504835917260cac19189a317e2443418b511784921afc88b4a3783ba28da88bc5ff06fe28241ac8c1506f22f1a342c2570ce619c439c873f0cda1a1484a83590a620b3c2d08594a00f43dc2ff819d200d44562c28b12a21713ac306424986b6092488590f5222740ac888c3231725443e61684451871441e03f85ff220d442e87a85d317e2442c5ee910d845a17d2885d02b21ea01fc13385ff221640040638261180a09a41368c1516b608bc87c8138a21743d403f82670ba617fc0128263180a09a460a82310be944260ce836e84930d6c13385ff175a414487b836f175241b40d08249170e0c8c5d690f70bfe0dbc5d181a5177206845c3818506ce2e9c1c282e9045208bc2cd8ba5165a065c2259022a20f098c1308025018e4002882c1b304c5440e1808340a20307741c08a78a1ff0d441bf822921fb0c7c5d3502b833640aa87cc07f0bfa17fc87c50fb80fe17f42ff802f00622d6c5bc90f981f605e40b350f5a1ee17fc0ce90f506d543de15786bea1eb06742ff838505ae0dba879c2bd06dd1a7e180835b06791896312869ea1e32ea42b38bb2a1df3edc59650ed87aa3032875c2bf0d7d43a6223844321a9439e1118bd6a1bf03ec30c501b817602fc80d4b6f96de437c5a5816d169d437e0b9816f16d92dbe5b78ba302e22d42861d0df21862d5a85bc449088a10fc02d90c916c200fc80246178bfa302c7e88c088c1f015c14e80b50c7e185c336863b0c1e1a0c2ff90b7212943962fe840321921024871c02f0119438610a821d1661437e137826b17b1437632f90db8e7218aa86cc5fd167e3f4459e506180ae0874830508f8bfe01cc03b8079174e2fb40ce908ea197432c02a85ff0bfa04b41b38371036213f427a84eb17f5435e2b38bf6a1ab2fdc7e88bf4a19703b407990caa1a717f425384fb17f543462bf82cea19f1d4434f50cd872610da865c619174d43262fe80831fa2100c5af841f1891431e06d80d7165d41ee53e858520f5431683f82caa18709a45a950c197ee14dc62250bf8e7e18ca813d027059542f606d8bc09f4f17443008fa70e5d42ee7cd86fca0a7174482986fca1733f1c29447478e8e180285bc36706e2161416750b581ca42ce024809ea163413c853466b80f2015c0dc909504a619ac39f8670a15f17a4856c60d0e9f18943a750ab830e05bc05a808d215318ec39e8630a14f01f401f809ea14b21bc43b81dd1155428e2ff857f1475428601f80410301427e2bf8998a13b11142248c44a137185c31f80b4a133015c02c8bf4a12f06cc132509583720802826c07d0bfa4132849c38b2123129c1e0508fa0020ad4846c02504c9422e2fe84450892422660d8fd11831421e2b3838b098e0fea815c07f205542167e88c4aa10703b40798619175142065d88fd117653ef60218fbc859b0b3405a507f8e7e1a1283ec083019141ee540858b14fd41e606d8379205141de1bc8bcaa0eb23cc2bf88f4a0e7192439c863ea0e3089c5a342cd8c860b3430ec61d0d1541be2b38b98a0db01dc03c8ba8a0d7162c4a0503180fa05ac0b6809f008e2dc23c6c0550f19408e02a803301aa2f7e03480b52046189a393cbdf16620f445f046bf8bfe0e141b3424b8bfe1c9a0cbc6030bfe065c125807d2062191415c86bf051a1c9e0e382648d7f191415c805f049601f40cb85ff0bfa0d4415f86bf06ce0dbc16e82e3034a06741048c67177a00a42038c59098e247c393860a807b06dc03c8429083e310c62c803d07120032834c531078140be1b881aa8d7f40c4322805f17d6092c35f8213044a40f45a44645a0622fac5ff82170c8a40bc5ea464597fe)) (q (ReplayFast.packedGroup 6 0x450489a802916aa05fc5eb840702de08945fb84c710c1432e84782a3016a18ec31f873d0e72196c32490ca96e741a40c280c7017e17fc1308bed05461e340b5816d02de2dcc80d8b54a2df031c2cd85b517f945b635f915ca2d7099c80d516780a608648b2c03300d14576191915ca1b7436c343510d81e601dc8b0814ea1c7031c05f85ff036606e48864647825602bc0d385fd22ca30c43238c2707ba30cc28784f48c8f02bc5d680f300ee04ac0d380d5030a02ec0299167025a191c39e86310cb645ac0d684fd08d2102421490e316b545ae05d80bf02da05bc5bc8b5b008e45a621480a0a2cf030c2fe84f50a1e30cc25291631851459606183d507b630a4613916387220f0a8b0c5fd0c9e1cfc32e915f835a13f427a515d86422fc28adc033044a01a28aac02f02de022a89dcc13226a2faa88cc07900ea01ec5e18b571816185c82684a70a2a30342818814a1ff0a8414b8c14a1273154358cfd1080e312c1c983d1187d02be87f819f033a02bc1908c348c97031c22084451896319c319c54d0b3d0d5e2b38c54815f02bc0ce8185018e02fc02985fd0bfe192c89d8bf1178241a487c86b117da441c1328267004a00a40e08167080e2f5c0b58bf700f60d5c39f863301162d548a08bef06ee0a6c111902886af18f432e80b506ae06aa358c0af20d243fc0ce8bf12276050c1248185018e014c03c82a1016a18fc39c86b122322fdc2b38bff0b3e14c48498bf5229715145fe50f9805e00c45aa90f916e5446605780bf0bfa3f442038bf5072643a61e88bf2a0d317f4874464b818e192c359c44b088e4064356d1190b3d192e89b90ff033a41a435686b10d661cf439c871f0c6218fc3259155180a452c1518c3922b3433461b51578552304a8aac32121fd45461bb82cea23f0c846165069a1fe0674029911f064241a2393c0bf00c617f45f18fd1080e0e4c3935069818e030c05f85fd185a3f442038c2900520e1c25390690421447e89b90ff028609240ce911f0ace453e1908c04a23f43fc0ce8053223e453c8a885312126454c2a683211851454e1908c38a2a3031c06182110b3e06fc5f5514f80f644dc87f819d030a031c8a8859f00f644dc0298531212615346148bcb229e30228a8cc3917aa304c8a7c2a12045447e06380c300a6084c107853121264464627854b18d144662a690cd189943fe815819f173a06745c980af171a43fc5cf90cd818e151c2cf5097a12e303a848c44b203141565e985b517a90fb65e68fd1179507f63038c1283f72f0c89a8bbe815f050c124819f033a061406380bf00a617f40fd8327015e2f1c61a8213043a08640fe81ff01aa30545ee8c37226a301403c83ed06e241542cd8c390896159c05a8c2d0c7e3f44203873918520e1c3589090a0ab16d42df8c391862112c28180b520aa06c21f6d135180a02ec06380bf0bfa180c17b911f0b6a16fc61c8567185a100c866840683f7067481580530bfe2e245c980d5054a07ec1c1902f043a0ddc1f6866b86b61ee21f6d02b171206745c98377033e2e743148185018e02d431d873d0d060b3c2d0911883f740ac3358b4d005e067c5ce8629033a2e4c1528b8901aa061402980c7229e02d431e873f0c2218ec39e865b0c4e18c40a18249017602fc2fe85ff00d2084c0fd83ed02ce05ac0d5808b06e2099c17743eda0562e2405f85fd004e03b407d8407001a2dac5cc83ed02e60232335d02b033e2e74314819d17260a945c480d5030a014c063914f016a18ec39e865b0c4e43e45b5803100d2084c10c8b8b0cd642ca8a7c07900ea2e3c8a6d141169918a62fe8443088e2e647e88b96815f067406380bf00a617f42ff832721f62f1c06a80690c4e18a439e873f0c76191c319914b015e0a6414f8c15180a441c8a0826504ce2d6c012808b02d6059a8a5c19d178e03540cf8c35030a014c2fe914b16f203bc09684a718523f44616807b088602d28a5c19d178e03540cf8c35030a02fc02985fd0bfe43e407d8b5b02ce01d40b580b5088610f422390e5185940be60a8327172119ae0b5902b030a2e2c5c4902f0cd545262ff82af2211451e1ac8a088b2f16d42cb505d8bfe2f6c600808120b94516158859aa287450c5de5135838244d28a1c3371825450603e85ff04f6098289fc5b50b3542a685480b4a27b1cfc31e80b4a27703545e0513998020cdc60a51378102446a89ac5ff010209e413150dda1ba06aa5b8c337029d2d2e017803116e22d2c8598b76a26702ec1775131a1b618d2897c47b09ce1332896c05f0f1d44ae03c825082cb01fc2fe85ff055a0bbc05d80e302ca400407d8182a0b301fc2fe85ff002201340249058a2530aac132511b8bfe446a893c7530d431d1435046758e3e19d2892c19d05720daa891c50f22430f545da511f81c60a1417750b380fa038c14290b2a237071c15982648cef177c18c461b8cee0034378861aa23340ac0cf859b173a43fe3038ba0a1ef0ab410450c5802200fc82cc18302cd402e82c81ae849309241ac90f5200f0d441c047e78b6e166a3c7c2ad201519ae06380bb21fe0bba124c66b0bfe09241b38bad0fce17f42ef85ff200e431418c4249a1ee09241c08213202a0e143c782af033a06845c3832320162e9a87fc285030543de2ef8317200d4316087811902cd401e12485fd0ba60cb44f285f7097e) (ReplayFast.packedGroup 6 0x6e41328616a30f308c2a28c18a3032dcc10e821922ff02bc03291850af6031c2cd917f230146165d59183a27e2eea8c0d055178945fe06380650b36167c2c6917b184615142d98c1907aa30728bdc0c70b36167c2fe85db0ba617fc89f85b70aaa2fa428a8c611fa244d42818c571822131c842c33714492dce80c80c700ca167c298838f034216345b9818500a6092c5e390e3186a01dc06a90931632087484250938bfa110c2238c2d211f3f44614501980ca0e3c0d09019054a0a64842cc1520bb44fc61b501980ca0e3c0d08bf1053645bc5f74065871e068403286698cd20a9c1548bf08cd32ffc1528c3880cb19a41c781a10b1a02bc0c280c7017e014c2ff806517fe2ef45ea8c3918ce406403b80b50c761cf4313905d182609940e0916717d541760578bbd00ee06140299019016a18f439f86710c9e02ec05f85fd066e06e4128826710d2054c2638c591fa2101c627839303f70f4462140658cd20e3c0d0858d015e17f40328bfb186a2ee40fd8c0f066e4174222844920f7421462a505d83f6303c0dc80af177201dc0c280bf00a617f405a863d0e7e19c412b8567212507ee0578bb900ee061406380c3017e014c2fe85ff04ca00a40d981c1080e2f9c62a8219088a2c642988537078a312a032c669071e06840fd806520f6423c063917f22f6087410c905ca2ff068430390e2a2f7112c0c2805300ee02d431d873d0d06068458c8607018e02fc2ff8c05182a09841338585059545362638c1aa0f70e3c0d080af0c0e2eb2032c38f034207ec1c1844b015e061403c8065174e2eb45d18bab037208741bb907a83f7112c33480af017e17f40fd8249174e45348788fd1080e2ec48aac39307a22eba8a6c0af030a031c06180bf00a617fc1329141226a00a40d98b4f174a01d410c8b190a6214dc1e28bb083f7112c334818500a601dc05a863b0e7a189c032914d1782459c0fd514d889619a40c2805300ee02d4032863b0e7a18c41c781a10c0e01dc06380bf0bfe3014130914104ce45545ad50e58c0e3012032c44b0cd206140298077016a18fc39c866d0c7a1cfc35e863b0e7a18c41c781a1017e17f48a68fd10806101c204917b07261134826917f230201945af816f21c9460603b8bf316aa00d40b7808c80cb01dc0298537212a01941e890ab16b945fe5e5917d87a22f228bdc38f0bfa0684225818500a601dc05a863d0e7e1af48a68fd10c0e30c41ea8c28a29b01dc22585fd0bfe181c5908c2d098e0e362b38a2b07f60ce619c838c864b0c947d346298bfa17fc3148bc6a06b159c5154669871e06842c680af018e17f42ff80d501ae033406c8ba3178e2f445ea8bc516a22f3c8a0904d178618a65e683370ace131c515438f8b1a2dcc0578185018e02fc02985ff170e2e345ce80770cd218a41c78b8f04ca00a40e08b8b043240d45d082a722f62c6406b80cd229a2e428bdc0c30a6214dc1e28b96a06b2dcc0578b870b1a2e7405f85fd0bfe031c1c78b8f04ca00a42038b99098e2e340e08b8b04320984314866900ee0614029859f0b3614c48bd8b1905322e442db82df17122e6c28a850312312c6681a8200871f2dcc2c68b9d0c522e3433480af170e01dc0c280c700a60a7c1c78ba10b3e166c2988b19040219bc3788643016a45ee06b80d9172216dc5cd4b19843a2e4489f8b9e871f2dcc5c6829f0b1a2e7431480af170e01dc58c818500a617f42ff917b1732131c2b38a2b06722e2406a80b50c7a1cfc35e83fb071b0e341c78fa6a2f702fc2fe8fd1080e2e5c31cc39307a22e522c6cb7303462e342c681ff16e6068c5c6858d043a2e445cf913f015e2e1c0d28b9304322e2c89a8b8f066e19a403b82a5171203540c280530c722e842fe85db0ba617fc12b8a3b0ce2156439f8fd10c7a2e6422280b48c73068c5b98b8d0b1a08745c88b9f227e2e840578b87034a2e4c10c8b8b226a2e3c19b85fd0bfe18e42b3857f147a2e642df8fd117360f545cb513f818e44fa31cc5fd0bb6174c5d085590ace3f445cc458d96e6068c0d28b9317120dd45b981a3171a19a40578b8700ee06945c982a5171203540c280c700a617f431c82010a6216342cf8b91174214dc5cb8fd11732111405a863b0c7a1cf439f86310ce245ec5c783370ace095a2c6c669015e2e1c03b8b8901aa2e4c0c28053057e0e0c87a8fcf1742163483d4669818e02fc2ff81b3037209945c7463980a62dcc0d181a5172602bc5c38b8d1712035403b82a5030a031c33786690de21cf432186830c7240bc1c182cf21ea16842c0859b174118e60d18b73171203540578b8700ee2e340d28b93054a0614029866f0de2190c05a866d0e7219cc31c80c70bfa176c2e9917b171e06e419b82570b1e2e842cf859b0b6a16dc2aa8b9b1fa210e45cc517b815e068c5c380771712035406380bf0bfe09848a0826722aa2d328bcc5fd088a11241f651778ace301283dc2a700a6035c05a863b0c7e1cf439c86830cda0b3c10085a10afa14c483d4fcf8532031c2cf859b0a6216841008fcf059d45d61328bc2a2e706945e34b7386462dca8b8c7450e631cc42e8516d84ce09425b9cb73178145762fe85ff06b62802865c4ef13fd423e3038bf096e702bc0c280c7017e014c2fe85ff01aa45740d28323174e423c5fd906922da0d9c8b78bff16e60b748658bed04ca))) (q (q (ReplayFast.packedGroup 6 0x45a65c286071705459605d80bf0bfa100c0508b61098e2d925aec04f008e0f445ae50cd80ca44dc8188351017e17f45ea8bc317a20f443148bc90726101a832c065018e030c0df9064972b02bc032913720da41d40c280532062420405a863b0e7a196c5ca917d22ca304c5e190cd22ae019489b816b02da2dd40239169187d45968188b9522fa02bc032913720da41d40c28053210202d431e873f0ce20cdc8b2825104ce46028b2d031015e019489b906d20ea06140299081016a18ec39e8627071e031c06181b322ca08228c0d031015e019489b906d20ea06140299081016a18ec39e8627077a0e3c05d80c70186176c2e9916505e6083c2df854ea2cb014c1098229046245945f4517f837a06ec7d3517d80ca44dc057916f849243c45de43fb8ace0fea8b4c0bb017e45a28acc60718b1455e84b909d815e019489b8ba9030a4272866c065226e2f0c0578ba9030a2d5c0b78607181e42760d18b8f221a0d4c0d550978c0e303a840c2a122ad2e560329137017e17f4201841b209a10245ca8c3f87a2301a5cad031172a0f443038c42972b45f41509075015e019489b906d00a62e540d18bb9187e42045b24b95854241d40578065226e41b40298321172a2d345c39081806a42aa83ad031077a019489b80af030a1124223843b129a2ef4609819718ce318c8268c3903462da419b8bd5174205bc8865071880e302a818c38f018e166c2db8065219a0f546305021a2e62f421c7c38f20421afc60a43f385420cdc004800b02aa0fcc12b5021871e308c1c78065219a30943038c2103460c845c84feb8c0e30821c7cfeb00ca43341c78bd29fd70e3c35f8bc72042019489b86bf071e02bc2ff8bd517462f0c1c183371412159c7f55021871e1afc1b98bc69fd702fc2fe8bcd1fa2101c5e5839322f918ae7e88c548b03019489b8c05015e41b405f80530bfa00cc0db800d04a60e1c1f6c56722390e3e1bc838f00ca031c2cd86bf07060fb42c09137203202bc836818500a617f430185ff1fd618ac5de8c1322861acc5008a09051e089c814902107e2318c8268c588c5702bc032913720da0614029862a9fd702bc032913720da06140298c390c57161c11390288b03031c2cd8065226e0b1416185811872301483a8269186e08b45ee4581858a43d416182c5018e166c03291370bfe160446e857f182609a45f5822d18d1160616182c5018e166c0578065226e41b40c28053228609342c090750c763044116873d17b2189c8b243ed80ca0e3c35f8383226e17fc1f6837914162a04126835b18090fb60329137018e0e3c2cd86bf20320e0c057818500a60de483685ff059a282c540858f228630e21c7c065226e031c061860307da0e3c35f85c3070640643158feb0519253684e8c4f088231624a3cc3503462e4a315c5a1015e019489b906d030a014c16589472062068c042817f0c5609ac4a68647172525362ff83770d662534166858f177918ae05781a300ca44dc0c28ba9180a2e3c0b7835b22190b2e0298033044601a431587390d0e0b2c8a88269180940c60329137015e061405d8947034641c45c58bdd174a2d4c8188bd9066e4432838c065018e030c7f5c1bf045a08224a3cbe7045a3faa2c6c63b01690e3e03290cd00c641c41c7894704d6180c03290cd0b92031c2cf854d0b4202bc89b906d030a014c626858d16ce11048268c56a0d34134616494780ca433489b8c10871f019486691371822180c03290cd0b9244dc834828f209a031c2cf854d07da1684057906d030a014c14b838f034a251c840837717622ecc22082cc871f0194063859f0a9a4334057913720da0614029838f189631542209026a1030a5c3018065219a172489b9069051e41342d080af20da061402985fd0bfe0e0c4a38377066e0b345008a0907e2315a834c065219a44dc05785ff21d60e0c4a38bbb0d6630424a3d15900c91ace1bb8337128d0fb603280c70d6616840578065226e41b40c280530d7e406411383ec9fd7177c0df8feb03dd406687f829b18092dce05a90270c761cf43419151180a09a45ee458da26e304414b83ed816a18ec39e868306f20b3a1c7c06320e101960578185018e02fc02985ff0b1a0e3c0d080650b36168480c83ed174e2f045f88bfb20d201dc06a8b7307062fbc1bb82cd04ce2ff413085b317da14545fc83370a06280a5b9c3ed22de01921f6d019018e01942cf85310b1a02bc05f80530bfe2dcc1f68bb917a201dc06a917f212e460461083771f9e06cc0dc9080a303031c2cd859f0bfa176c2e9913f0b6e155462f8fd1087231528bfc3ed00ca163410e8c2122eb44fc6325097830a02d431f87390cda031c05f85ff1632425484b508184ca303a1f6d019018e01942cf8531015e061405f80530bfa17fc8c083ed17460354812908104ca00a40d98407163201ec5d95081a0da2ea40dc8b18a04b17f4221844721010fb68c09019018e01942cf85310b36061402985fd00ee40948ba917b1632110c22383eca2f7035c06c8bc50b6e2f3a8bac0c7017e17fc0d981b922e9409606a807723022dcc80c80c700ca167c298859b030a014c81281b5163210f48c4913f0b6e3182812c0d500ee46045b99019018e01942cd85a10b1a0614029917b231245fc05a8377204a0b3a8c4c0c70b3e02fc2ff8443088e461c1bb8fcf0366) (ReplayFast.packedGroup 6 0x2e5c6048c2901e62dc201ecb5d0b0200f4059d17917a900f60329137000a2e0c0598147029205ac1c780af20da02ec061805302da05bc01e843f088a43245bf8b61188a42cc80d8be304ce00cc0db82510ce61ce430a800d07d30e1c1e1403d82de02cc0a381490bfe18e44348b6908720fc41f48267050a318c50a825517d600f433990178e7218525c1c617088a304a5aec6ad034a019489b858116ba2df6840916496bb1ab40d281a30b0205240b58005071e02bc032913720da061405d80bf00a617f405a863b0c7a1cf439f865b0c9e19c435e87270f1a3f445ae8bd522e62f341f9856707ee0954204808904ce02945a84b5d829205ac0d181a5071e02bc032913720da06142fe816d02de2d7427a84fd03620d643234b5d96d62d3485991808f1b05ac5e5816d02de2df45af90b3203645b45f0472780ca44dc8a78b8e8d5b00141c780af00ca44dc836818500a617fc0a28c5d0d5a069c2c08197054602d431d873d0cb61c9c3c6906717a11e363938065226e00140a280af0d5a069c2c0819705460e3c62e906d030a17f42638b5d1fa22f343c68b9896bb00140578065226e41b40c28bcb0f1a2e5a393c0af00ca44dc836838f000a31740c28053028a1ab40d38581032e0a8c05a863d0e7e19c42fe816b02921c9c5c18c4a8e4f05240b580af00ca44dc836838f000a31740c28053028a1ab40d38581032e0a8c05a863f0e72192431e873f0ce217f42638b5d1fa22f340b6816f16fe2d84859872720352d760a38185172e13bc8b446ad80ca0e3c0028c5d226e0514057906d030a014c2fe81a1029a0cdc15080b516ba18f439f864f0ce216040a7800704ae1ab46258c671fa20d5a356c0050d59317606385fd18ba4244625864b0c5531762cd86330b6e312c21e8c4896bb05ac0329137000a05140d0814d05420cdc057906d030a014c2fe80b50c7a1cfc338858116ba312c6338b8397a23f440b6816f18aa2e0c5b285672036099c12a4b5d829a1ab626386070c7317f480b4581800a019406386ac829b17f46148c351fa2131c61641458c2e131c607400596ba00148188065226e17f42ff8145029a28ac2c081a5180a30e48ab8567185916062fe81450bfe0534515908720ea40c41de838f015e019489b906d030a014c2ed85d3034e43340cb80b50b1615fc8c48a29145a43b42a780f30b7e0f545cd414d828a421c0028185029a16040d29173221a2e4a2c0d08720ea40c40578065226e41b40c280530b02456c05a4581829a31740798638829b421c81881470b0206948ad9096828b0514843800520ea40c40578065226e41b40c28053029a462405a916b219b17f40d390cd032d46268438005071e02bc032913720da061405d863b0c7a1cf439f865b0c9e05440798b93171206945ce81ad09fa140c5cd846f0b7e2e7a0a6c145210e001483a9031015e019489b906d030a014c0a68c5d016a456c8b5c1a522cb30141518c38a2b7019489b80af017e17f40d381970546303c2638c0b080e0e4c61f4c5d800a06142fe863b0e7a196c62e915f22e5317631f87390c9218ec39e865b210e001405781850bfe069c62e9067a0ce06aa31cd087017e17f45ce84c7173218e42035087800a41d481880af00ca44dc836818500a604ac0d08947180a30e415180b50c7a1cfc35e9157210e30b28abc005017e17f4203915587a20e4c613414582920514876c581034a40c42c081970342019489b85fd212e43361518b8f181e129c2c88ad8a12f16040d0838f00ca05ac0029075015e44dc836818500a602d431d863f0e7a1ce4313864918ba05bc8329169094e2d948598be720470894811506580a62d34859915b171531760c2805320422e245cac4a7025916060b5800520ea40c41c780af00ca44dc836818500a6301461c8bc7054605b40b780b516f22d6c31e90b320361cfc5ee82670c2219c42c04005800a2d72393c267015e019489b906d04a209540db8beb0ace1c9a5c0d09718252dee114878e96bb40c405780bf0bfa45f48aa8406800b02bc032913720da41d40c280532062420405a863b0e7a196c0028b5d1826455c5e14b5d800a2e540578065226e41b483a818500a640c484080b50c7a1cfc3278337029e03cc1eb83d518ba2e6c09980f117012d2e2048402800b02bc032913720da41d40c280532062420405a863d0e7e19c432780bb017e05ac0028b4b16de2d4c19b83d102aa001c078825116f6099c025809e96a72f0c0b68b74969700140b58b95015e019489b906d20ea06140299031210202d431e873f0ce2193c1c780bb017e2d2c19b906502aa45940038b5d04a2099c04f83d516c52d2e5ca8065226e43b2002c16b015e019489b906d20ea06140299031210202d431e873f0ce20e3c15f814920ca4594866800500662d2c5ec8b5322d60942866cb95219a13f48c483d5179d46260578065226e41b483a818500a640c484080b50c761cf432d8359036143362fe84f5219946065c78b4d1716406c8b6c1b722d945a6029812ca2cb05bc5e18bbf036e09b412850cd871e40c483a80af00ca44dc836818500a6420405a8b95029241940a3816b0c7a1cfc338861106a2030c05f85fd0c0617740d390cd02da05bc8b480f916ba04cc8b29181092a0ebc203802b086606cc80d800d04ce0e2c1288c0aa30303e42ef83170251)) (q (ReplayFast.packedGroup 6 0x32403e8b61051e09ac3c34b5d9836302c1a886030bfe03945e6838316a72d84147878d84d61aca0a2c5fd0106051420145818c0617fc040826104ca03240e08b52829701741a8819300ee001402985fd0c0602bc12382a10296020c7e88403080e03242cd859f005200541c980cb0b4210dc04b80e30b92445c2a381f108ca31245fa8bcb183210f410e8b7288cb064c03b8053088e0f545f28bf9179e307410c8b728297131c628859f07aa31142a28c56815f131c0c98077015e21a4032c0650c2d02be2ff8c0b0102446c13281b303821e3200bc14b015e005c06282bd0b0230d200bc0050bfe005c1b78c34802f17fc19b8581181e006c00b8264815f05240a5807700a602bc5ae844d08ca0a5415882bd056e18546029093182a0334017826b2152022a232cb5d000a17f42cd8b7b0106100c2038465170700740644b7b96ba166c2d984c718ad2d7605785fd0c062d740418403080e0e4c21b808516f60af430a83d502992dee3018b5d010617f42018407072610dc00e8fd1015e001406480e316be0f5461890eb18392d7e0a690eb18312d7605784c716bd02be26385fd0bfe0cdc057801b002e0074062826520e1160603b80050c0617fc19b8c0f0102446c15b826110d209945fd8c55036607041528be7043216045ae8c5e8b03014c06c84390b012d7e00285ff21e630b20a2c465019102be263814b00ee001430185ff066e02bc0a2808122360adc130826503660704434878d16bb166c06485b716a7039414948698bfe020415b8265005217f4203478d80a631445fb8be301b210f415282190b03167c2988b18815f0cdc032c447077a131c03b80530bfa02bc226872718162f0c2c0808308060354017840921560a5414d80650b351c9e2ed85d30102446c15b859b0b3e16cc2aa40af898e17f430185ff007a020c201840700520e4c21b808507aa160415b8264807b0f546284005818e02bc00280d7019a036401e8bab169e2ed482687e722f91aee2cd8633183216dc624464798ce129c5d0462996d241346314615986a30c45ad84c720d116066078b57181a131c8268c0a871f16dc5ac8c21209a4532032cc010b6e303201ec00501b2033406b80d500ca44dc2fe8bc517862d445e7904d179a00f45ea8567071e0d4481084c700ce24741188bd2871f001406a80cd16a203645e7904d179a019489b8bc3007a2f542b385fd0bfe2f1c1c78337071228ac5e483eb085228521c7c00501aa03345a880d9179e41345e68065226e2f0c01e8bd50ace035c5e280ab015e41b40618bc70c520cdc5e881a3171203cc1c78b7b177d0e3e0298033036e186c12b403d800a0354063917b0b35001603280af018e17f4002803d17623f44319917c807b00f400280af00ca44dc8368185018e014c2fe85ff0d7606940d18b7f0b020e3c30a8fd10c8e1c9c327873f0c7a02d4818910f066e28ac886858f17a91c9e0a8815301e60cdc5c94647818e019400281a516fe02bc89b906d030a014c5c18b5d01690e3e2c086bb0346069401e80050bfa17fc393838f0c8e3f44818910f066e28ac2c791528c8f313c5e5894d087e05bc864438f82d61c9c2c080c700ca001435d81a516fe068c01e838f015e44dc83681850176014c2fe80b50c7a1cfc32786710d7a21a43c68fd116a603cc0aa83370c8e2f1a5a9cb9317320fcc1fd478d98520cdc3c647278d7606940d187268d7700f400280af00ca44dc8368185018e17fc2c08b5f16fe06840cb82a317862e3c84186bb02a2193c39f865d20cd1aee032913716be1604063800516fe065c1518bc3071e185c62e803d015e41b405d80bf00a605ac5a9816f16ae42cc0238bd9014200cc112840900d2189c39e86bb0b220fe25afc58100ca0e3c0028c5d007a02bc89b906d030a014c2fe80b50c7a1cfc32786bd210e06840cb8b5f02a200240798b97171e3f441fd8b9896bf17f45af8fd1071e425c0578065226e41b40c28053016a18f439f86bd007a408c5e6909d07f5408e2fe8fd102d602bc032913720da061402980b50c7a1cfc35e863b0e7a189c01e838f02de419484e83fb16c242cc8118be2a13b030c1f44b5f82d600141c780af00ca44dc836818517962e5c0b78b5f2166408c5f0509782d602bc032913720da06145e18b8f02de2d5c859902317b1421e31e873f0d7a19c4327906d030a17f4843815302a2002483a8337185230e47e883fb1859421e0c280bb017e17f40b5907510d2421c6148bc71fa205b40b78c2d16f22d6c2b3804707f2102405050878bfa17fc19b878d14563f441abc60706ad21a65ea8c3910d20cdc1338155000e094283acb81180941be3038c54a0370cdc2b384c70992095c592917e96e32e742638b988d5b319c26386388167313c3038c4a807b00140328185018e17f435681a5034600f45bf8b71203618547e88633221e0cdc818910d016540c65d08445173118560d181a5000a02bc032913720da06145e591610c29406e89b8c090c662e0a5bfcb7f05420a8c614863318712dfe89b8c05181218cc8404b71807a1ab40d181a5000a02bc032913720da061406380530bfa02d431e873f0c9e19c430a8fd10c662d745b8814f000e03cc12b906f17412dc6356803d16ba18ec39e865b034a06142fe833722be2f1a5aec63b0e7a196c0d28065226e301484e8bc28c2b) (ReplayFast.packedGroup 6 0x17fc60c8bcb07062c5e1bb8a088f0f0aec319859f0a8e31321fbc2ad0c66166c2da8c4c84ab014c2988b19043a461a0ddc59b0b6e16d4630414f866e0a840c880770bfe13241f9856707ee095c3e682550812001c0db81bd0376099c0a7816b01123e9c58b8b1b0092029a314c59f0a8e172230ac2b10b36167c2da85548acb18ec39e86271826020488d8bff22ce44ea299c59f0a8e3042278c4f1188a302421c8727189113c61de84410876302c3938c50898b0a6c1528bee88cb180c15b859b0b3e151405785c8880b014c2ff8bf51812306404082b704ca08740d9820087d717f40a2c00509f500f61de8c0b0e4e00f200bc145002e025e2fe8096802f051400b80d517a10b2e5fd8c670bb6174c2ff8c4b0ab20a8e29b8a3a82970aac8a04017828a315400b8c350d7e051e0029038802f005c0a28c67088a01dc0298191055202d431e873f0ce2051c89b901b181d051e00b814518ce111403b819100a60aa405a863d0e7e19c45fd8147181e159c19b81b904ad051e0a28bfb002e319c22280770322014c15480b50992051c610821d029616842d18c5f054602f4235840905950c962b28fa68597111405a863d0e7e1af42bf858507ee002c58c42a3800a02ba0a5c08105522c942ff902704ce098c0d98b190a660c920a3c0810c7a1cfc308863b0e7a18c40a2807700a617fc155914104c209945b28267036600bc165808b07d6051c0064145802e00140a584c5028a119415180d5019a036430a82b9080a1afa151c4c5002e052c0a2846516e60a8c0419091032601dc02985fd016a18ec39e863109e21afc60a814d07aa1a1430a44f1802e424403b8193098a052c0a2846516e60a8c02980b50c761cf432d80050bfe0ab43588be517c111960c9807708ca0ab45af8465055a18a2232c4f108ca18a630390910542014c05a863b0e7a18c42fe8fd1189e30941ea80830bfa18a4342c26b16960b2a232c607170505160a58017028a1a1423280d7019a036430a82af0f0d119600b814b098a05143428b73010617f42038393052a3f44848819300ee2f24157846516ba14dc8744bc997920532342c0830bfa101c1c98fd10d0913c606680d90c0e18a20a2c14b000a051406a80d701b21e1c202c6b1179d05162628017080a2dcc15185fd02963f44848819300ee014c05a863f0e722fcc23282a3010600142fe84e907aa2f8c7d681450806101c00e80c909e2118c2c58585161911965b98c2917ea119460c4bf3802e424403b8193098a10145b982a300a602d431d873d0cb6052c00286b117c62f962fe8fd1000a17fc27483d518520dac1b881b117951ac604185fd0d612f8e00285ff17c30dbc6184405802e052c262819300ee0cdc303840497a70e4c5dfc0e3086d101620280cd01b218a2202cbff03720a842fe8fd10106424402980b50c7a1cfc3388251170630940fd826b07262da42118404970717f47e88c4f010600141ea8c630d6303ac5c18406898b1ac40a580830bfa13145df82b5080e45540a64bc987a2309a5dfc4c50296020c2fe85ff04ca00a42034b7b8afe1614851814911612dce0cb8c38898b052c04185fd080e0e4c2624b5f81ae03643c3c787209a3072358c0170bfa052c7e88083080e0e4c342c60703f707ec627460f80360322165c02f011d052e26380172122064c03b8c590596052c60586b1185a0ae415786850c1d1ac6263801722b1052e1658017098e052a342c0d517990b2e00b84c7000a17fc8ac82ca8c1f2fdc60d8465843a183a0a5cc59056a181c6164065863e2fda00bc5fd00ca005c04bc0830d61005e032801700ee014c62a809708ca0a5415882bb057a0adc6108bfb186a303c06b81b9043a06440a583f10d09052e0298b190a62052c2ca4465812e01942cd814b8b66319204bc06518aa1324592801700ee014c62f80d90872025c14a82bb057a0adc5fd8c35181e06e40c880b50c7a1cfc33882570ad20c9204bc06518be167c03283d518961514632406580ca025c15b82bb05620a5406084c7032601dc2fe814b1fa2100c826841b098a1e1c23285b3189a0f44620446580a616542988b5d17ea306410e846496bb014c223909b09e11e1e06b80cd16b113c6029866d07a22fcc60b81b9043a0802262c4c7187e185a0a5c2b705760ac414a80531816306c5fb80d7043a052c232c1b90b2a14c42788b1880cb025c15e8065029a0f546184065812e0aec1588295018213142638193002e01dc2fe806508ca3f4420383930f0e0f541ed8c3a8f0f1e1c6244b2383721f1610e8b1888cb014c5918c5118362fdc06c843d0372087405a8b190c7a1cfc33882570a3e0c92032c097056e131c0324097898e001404b859b0b66315c0a2c5fd0289025e04b80050bfa180c23280831fa2100c203801d0726032421b80e316be0f543c3c3d11879119604b84c708ca30b22c0c5030f891196002904885970dbc6164097898e00142fe80970b360b2c0a2c083080e00740a242cb8b36052e2d98c56815f17fc04082650036160204bc351000a17f430180af048e0a840a580831fa2100c203859b0b3e00a400e80150726168406484370196025c07191170b92151c0f8846517c22f2c1658c188297052c2638b7118a20f546228633064e2fda0a5c4c7002e001430185ff00ba052c2cd85b70b0205146058c1b16ba)))) (q (q (q (ReplayFast.packedGroup 6 0xf6c8b18c428d7717f45b98c29180a168c7e886ba943b181c5fd498380ee014c31cc21d06b240a21f9c6391826450c1f98a2d08aa0fd2398c5db0ba6313c2ac88288ad302cc07a852b982a30941f58fea81eb00142ff90f3089a02cc31480050bfa2bd41ea80f50166005c03b800500a617f42958c2917e23f44232821d053230b460280b5037218f412a873f0b3e165432786bd018202f42d0902704ce09ac1348b5b17ba0124051809f081205ac1fc824d02a514ae22683d501ea15ec059801700ee014c2fe86030bfe0a6c05a863d0e7e193c33885690b921cc419b8a2b02aa0f6c003825104d2260c514851f0a721c1c3a886fd0a56289a4c1c54504aa2fd2398c0b3089a180c2b485c900ee014c1ea80f5053602d431f87390cda101460480610a8a0f6c1e28391180d101600282b708ca167c29884048ad301dc02983d501ea0a6c05a863d0e7e1af432780b3002e17f42ff85950ad20cdc0aa8a2d0012001c22a825507ea43522b4c3d50b2a14c42cd82b700ee014c05a863f0e7219b405984050a8a304207bc5a106b20b3a07ac57b0166005c03b800500a617f42ff8c1518322c7c0c88fd108ca306c3198c0122722fbc26281b91456095405a8569145218f439f85390c9e1c240aa874501ee03d439848318afe2bfa414c5a3067118a630186288d7730b42b38b02887315fc51643398bfa2c0c2c58b0083772e4460f813316ed02ce00b80050bfa0afc059805f226e0ab40dd833908721aec4148b73088a0fdc07580c90b1e20c2414d091105110e619c82ad077a11041fb86b1089225321fbcb2518a10ce621d843f087218e43198b25188906ee05982ad000a2c8405982ad000a17fc1b781bb067202cc156913700be0afc00b80050d7628744c18b2707ed28766188b7301d61ac450e80c8964f17f42ff8b7e87ef4394609435d8c0e0fda0ddc0b3055a00142ff836f067202cc1569137002e01dc002805303762df405a863d0e7e1af4593835d07d6025a1aec07700a602cc89b82ad067206ec5be80b500be005c00285fd0bfe0d745bfc3370f86181c06480eb18c52c9e6028c3116e61ac42b28c2c867302cc156800506722c860c88be095eb13ec0c9433981660ab400285ff06de0ce23c3c50310450ce6059800507aa0ce43c38983209630d250ec5b71859260e89b8829802e0014412c5fd0fdf13ec1fbc5fd0bfe312c6078c671fa20cdc81a8c54867301dc02980b3055a0f545bf80b50c7a1cfc35e9137002e17f42ff83f70fde0ce21fbc3f70165025e00b807718ce303c04b856518a91fbe272860718711f9e20687ee8acb0e2c1fd43e995ea13ac56c438d8bfa17fc51284eb14390ce65908c0518522dcc7e88c2d0ace30fc19c8a2a86bb181c2b241938322064c61a424f889a140c28a85fd0bfe289457a824f06ba3012059c0052072005c00285fd07d202cc61880eb071a11248878535211d0e3605980050bfa0e34315c4fb18690e361f480b3186203ac590801700ee001402985fd0bfe064c224866916e602d431e873f0d7a14d461480611fa230b42db80c905560e3460245b78bfa02048bb88308a6b2dcc5f885fd0bb6174c2ff83bd0a6e1564412882915fe28a4064857f05562c0460282d5049a260a224c2b10fcd02ce1f480050a6a412c2fe85b72122319c22484450c5602ca2dbc5fd0c2a0ac42cd8fd10b6e317c2218c508a6b0fac1f49031187a064403b805307d240c433480b5002e17f42ff8535077a3f445938c4d066e0d5c5154c4d80c200143038c5f181e03ac6304b27832201dc02980b50c7a1cfc35e86710c9e005c2fe85ff18c6159431c80eb066e06e41f983f50f86054c1288409011205ac13380a516d114d600b80050bfa176c2e985ff0ab202cc29a8537104a2bfc51483370c0e15fc6078c4d160114d631e873f0c9e064400b80770bfa17fc5938565066e055451480f701ea14d47d35031856206ea811c53706b628a2810ca2b02aa15a407b80f51f4d406e39f86bc87d30fac1f44c6181020aac0644be98106100a1f4c01700ee014c2fe83d518ba2fa461a8c29032601847e88c2d18c219a45b980b50c7a1cfc35e83e9187d3186158859b0b6a30da62ec5fd087a10e483d4be997d20c7c61e4c4d855631225f4c0050bfa1854158859b0b3e01847e885b50a6231245f48bfd0322005c03b800500a617f42ff82a5016a18f439f86bd18ae30441fa840d066e2d9c3e180e301912fa65f48bfc989317fc040826118830b940644be98016064403b8053054a02d458c863d04321cfc62b8be90c9e19c41f99135182130fe1fd83f5180a10340a58b5a987b2fec3038bfe98772fb40a58b549873113428a80170bfa17fc6338bd50aca140c8424c1796b6052c6024bf38322005c03b80090716055419b803c97cb196c0d84be3816a41cc09641458bb6174c14a859b0b3e15542d98bf90532307200bc5fd028a005a5f0c5ff030e0dbc5e34bcb8bfa411a51ec5a10b0a28f2498c92f0b1624c25e4c92d0afe24ba5dfca3d0b0a28fa51ec5ff214628f25c1c603010a10342198a158bfe28542c58a1296c7017c15680c896bf2f0c0a58b5096bb2d8c0a58c0c8c2b176c2e98614969708c4630414f8c9e19c435e814e8c530aec314859a964b020c2fe8407072600742018603055a1ac45df80c88c670aec3194b1b86a2) (ReplayFast.packedGroup 6 0x25a07ac5fd0bb6174c2ff8c1d1862318c5ae83371456159c2c58c5114523f441fb8558816702cc224800301ae005c0578c148167000c06c80cd01ae005c2fe85ff183a30c45ae83370166019c5a588de80cf019c00140b398620c7c5fc400381661afc00180050bfa03d4849862a81eb005c05980af86fe025e1ac915c807b17f483d400b96e60e0c5ea837722b900268458c24800f21a423284f0800702cc35f81bb01ea02cc00b8077000a014c2fe8145000644dc80c80b50c7a1cfc32786710d7a00f40578097000e30c45b98c291fa230b42db856707f60fe4004800b08120544129816b04ce09ac5ad80e50149001e80c814500ee17f42ff83370f8605540a981fb000e03c40b5825104ce09ac134835d0c0e209204bc0af007a03d40a2807700a606ec0598003226e406405a863d0e7e1af431d873d0c62005c2fe809718622dcc2b28c2d010641343428b5a812f02bc01e80f5028a01dc02981bb0166000c89b9019016a18f439f86bd0ce2193c00b80050bfa17fc19b87c302aa054c00380f102d60944133826b04d207ec1ae860709f6025a1aecb8516d22fac02686ba83f717fc2fe8a2b0c06171421c8c62815f00f40a2807700a606ec0598003226e406405a863b0e7a1a0c00b8c13180a40642fe837f06e6089c8688a6a807b051403b8053037602cc0019137203202d431e873f0ce2193c15d803d015e167c2a38c36815f0aec02f80b3002e01dc00285fd0bfe0cdc3e18155000e094413586290b3e03242a380e516cd00f615d91370a65000e0a281bb002e01dc02985fd007a19a405a863b0c7a18fc39e873f0e72189c32786710d7a19b40fd80af000630a45f88b731fa20874616909507f614c41c48fb5184d000e00b80f50cd2051403b85fd0bfe0cdc5158155000e094413590c90006435c5ff4003828a01dc00b833702aa000c029821d00d102be0fd80f5028a01dc029803d0cd206ec0598017000a17f41ae8c3118522fc460280611fa202bc10e8c2d017a0f2404080b50c7a1cfc35e85ff0a622c640d9800b04c60fd41338409204e1684235435d807a185c0fd814500ee014c01e8669016a18ec39e86830376005c10e835d07e6101406285310a5617f42ff858b0b0a28ac1aa82ce8a570f24627435d83f600f400b8c1307d60d72202c081016a18ec39e86830bfe2c640d9835904c6099c16443f3810206ec2ff83f283f703d40a2807700a600f433480b50c7e1ce4336863d0e7e19c432781bb0166005c1de84050a5607ec19b8bf116e6087429b909483f7174c2ed8559002e01dc2fe85ff14561f0c0aa81531452001c078816b0b1609445c281fb04ce09ac0278b690d77039404f452b8ba600f42ed83bd0ab219a40a281bb002e01dc02985fd0bfe14ac5f88c0516e60874040853715fe2c640d9857f04c6099c813452b807a14ac30bcbff07d62872295c017016603d401e84050ba6176c1de8559028a01dc0298669016a18ec39e86830376001410e8617015e02f407b85d30bb60ef42ac80170bfa14ac29b8831067114ae00b80b301ea10141de807700a602d431e873f0d7a17f40fd8fad18b20e2c29546178bfa17fc8118c1287e70fcc13044058ba6176c1de85590bfa180c5fc85c518c614dc4188b00807b05140598077007a101487f86170d762fc40dc82550b2a1c9e2d98c368d7701dc02980b50c7a1cfc338864f037602cc00b85fd0bfe0cdc3e1815502a6001c0b5825104ce09ac13486bb0ad3014c05a863b0e7a1a0c10e85688c2f03d40a2807700a602cc20290ff016a18ec39e8683007a06ec5fc8c31043a06e42b4c25501ee1652202c145007a02cc0028405185210ee2328c04880b10ec0a2803d037602cc03b8053053602d431d863f0e7a1ce4341866d080a185c5f6821d01ee01dc02980b50c7a1cfc35e80b3002e166c2ca80bd04aa11ac0059056828b06440c38bc6807b00f40a280b321fe06ec00b807700a617f42ff80b50c7a1cfc32786710ad22fc419b87c302aa054c003816b04a2099c13582690d772d5485a8bd68ad318fc39c866d0c761cf43418053043a425429885950b4216cc1678359186d051605980f5002e17f42ff8c31066e0dfc1ac8a00807b0ef407a80b3002e01dc02985fd08761c9c0a28c05032202d431e83d10e7e3044603864f0d7a16cc7d68bf30b3600f405e852b87ea1024235443b837603d42ff8bf9181a30c41528081056e09840c883f384ce260a0ddc0b30d7e02cc29580b301ea30740dd82bb0b3616cc61141bb816630540c88b1f002e01dc00280530bfa17fc26280b50c7a1cfc32781bb18320fcc2328c01227240820ddc0b3182a064407a8c1d002e01dc1de8727227205541eb80f101e606ea07ac0f508760fac62e43f38bfa422207ac0b30d7e1134059860301ea17141ea8017000a17f42b48731226e1aec1f986070fdd0fce07a8731226e2df403b8053002e0f5422680b30c0617142b486bb032202d431e873f0d7a19c432781430bfa17fc1f94731800a17f457a80f50cd215a422680b30c0617141ea801700ee014c2ff873116e62fc435d85a3105208740408531204e2c6413391048e6303d4334807700a602d431d873d0d0615a422680b30c06171400b85fd0bfe1cc42d18607145a0d54167821d07d62fea398c0f5002e0f5422680b30c0617142b4873100c2)) (q (ReplayFast.packedGroup 6 0x1ec0058bf1226e3014059856716e60aec076801700a600b405a40ed888218cc614402d80a618ec39e862720c601a2005c0030012092c005801783122f1a005c067001230540018bad0bfa17fc03f800502d203ec5bc83ed20c2189c39e863b053201ec02980b5088618aa004c0090bfa3f4400180051796009c1c99001175e0f445d84009802e002489b84390bfa17fc03f800502d2009c076800b005a3112096c4fb18a900b602f83c28017005c0049137087217f42ff807f000a05a401380ed0006092489b805f0016159c1e18c088017017c6278c690a960f1a004c0ed002e019c334802d205600240ca818b17110026033801701da19a4016902b07ee005c334806701da00b40018249025a054c004844507e2002a0a9d10704ce01ec002901f02d60fb48158053016a18ec39e86310c4e054c12990f901162d54034827f21cd094e03d805304ce18e20a9cb91064e2fba096d02b02a60e22016c003000a2ef421c8bab17662ec45d3807b088a101406b800300a602d431d873d0c4e00b407ac327170d00b610e80d7000600b407c906116d900b603080810006014c8b38069174a00b401a81c100560e445d740ed802e019c001824901ea44dc21c902b07da094c84083eb087217f42ff807f000a05a4076902b077a2534001824900a6095403d80b50c7e1ce4324825105ca159c323812c85cb014c5ca8c0e84a309445d0425580a6302c5cc8c5500f2129c5f14145983630042b38c2481eb101c2fe800509f6005c334806701ea01fc81583ed0bfa17fc002816901da0ef44a6805305ca02d431f87390c92100c00b80670cd203d481582e507da0ef44a68145205e441c133825485cb174c1de85db0ab201ec62c8b9918aa4304253881a84ab08741de85d30bb61564029845f2052409c29b83532145051607a83ed077a253402983571702117c60d8079037243043e240f5800643f200bc067000600142fe85ff01ea005c02f8629057618cc5d8807f203e05a406480fb09e1005e20380050bfa13ec03380f5002e01fc00285fd0bfe05a400c8027028a2fd48a583c4828b019c07a801700fe40ac002901f07da17f42ff8169003203ec0a282b7004e131417283f9078a0fcc0dc807904aa110c1938b9c828b0014301859f0b36032427885c90a8a0fea00bc4c5000600142fe8bb3174e13ec0018005176211945d481b900f62eac06b8017177240942b440f580ce00142fe85ff01ea01fc80f8169003203ec0a2862905760324278c0e50305051607a902b080e019c1f68145056e0d5c1fb440780060014202c5fd09f6005a1f6c0d501ae2f121abc38b088201ec26285fd0bfe01fc002816901da40ac02980b50c7618f431f873d0e7e1ce431386110c920d5c1f68403971a434c09643ed8bfa17fc03f800502d203ec076902b00a606e40068031064e2daa1abc5fd0bfe01fc002816901f630045ba906117d905162fe85ff00fe00140b48019004a40ac1de85db0ba6167c2cd80c904ca14c42aa80cb0b6613ec2628003002e0fdc029807b08820f546068bf91646307207ac003176603d407bc2bb0b3e151c5dd40f580ce000c5d580050bfa03d427b83d722462eda07ac003174e087407a82b7175206e4220807b0536035c0298017016a2c6431d85310e7a165434180f681eb0ef400185db0ba6167c2cd85550b664482059d0ff20323002033c003049200142fe85ff016603d45d68b7300fe05a401383ed01ea019c1558c0481eb02cc00285fd0c06051489b82ad01ea101421c844d0106100c2038bd316c5054e81580030492159c1ae41458bfa001427d80b3000600142fe81530106101c01390010289054e0598003049200140a980f505562e041ab845fa0560e2207ac5fd0bfe03d221cc00322dd10160018249000a2ed45de86b121e100f6303803c87f72fd41fcc327172d0fde5fb83f3864e2e621c4cba106f70c9c5ff435d97da0b961938b8e84a706545d08b9904a3159c5c74153800605165de8607177102ce00180050bfa17fc158815308920ac400180050bfa17fc0a280b30892000c0fd83d504a20ac42cd8003000a017c3198b6305b62ec417582e502c90946158859b0166001430a806105b6025a0fdc5fd0c0601fc03e8083169e10cc3f38bb283330a945f640b38562000c00285fd0bfe02cc0a9c0f5175902ce22482b1000600142fe85ff016605165da80f580fe407c0b4801901f603d406440b3800600142fe85ff07aa02cc3198145176102ce2fe844902a618547e883d50562166c2da80b3054201e4001800500a6412c00b8c5d016a18ec39e86cb18ae16d42d0844902a615ec001824907de117c632850320a9054e06a80d9179d02ce00180050bfa17fc05991371752051603f901f02d203ec5b180f581c6060a033c003000a17f42ff8bad180a01fc03340b38562001430a859f0b3601842a28c491821019e8468168802f06540cc8b9d20562ee2001c0030d7e051c001c00301ae03545e28153000a005c00180d7019a036405980f501aa032c2fe814516b62dcc03e904d185a159c41680c900ce247416882d905ae26145818a6b06f61aa4355872d1f2d06ee5f88b730bfa176c2e98559185214dc57f41458bfa001400180cb0bfe005c0a983370f861f040648067028a237a0a9c00301ae03545e28003019a03545af414585ae) (ReplayFast.packedGroup 6 0x180c04082b70bfe098413281c10526006c1338247000e13140c8807702a601940018b33165e431c870805706ee40a20a9c003166e019607080c8807b0014032803d00062cfc063859b0b3e02ec0618383179a03d41ae8c56807b0194063859b0b42167c29880bb01860014262819100ee17fc1c1800b0346025c01e8335066e054c01f807104260c941e38bc1217a2e341bb915100aa282434583f120650f1e19b819100ee015c0dc90950cde19b437887390c8619cc12b83f1016a036c1c4c32717110d7601f80ae866b068c1ae403d800a0e0c03280c70b36002c0d186030bfe0a3c01e85b318220c9419a8bc10f1a2d52192d02f17dd002e002831f001502be2ae807080cb02bc03242a38bfa17fc50090cb18a903d66058c1b0c0617fc5a940af800a13140c880770bfa17fc1c1831f17da2fbc5e0833706ee036c3db8a0914020fc426380b517f618ec27b873d09fa2f92006c6030bfe0a3c0bf800d066e02bc07a84c717a21e345b240f58bfa17fc500894906ee09ac5a840af8bfa17fc5e28b59184205bc263887e801b17f46008b571786303c0b78377098e2212005cbfb098e02ba004c5150bfa30045e18c0f181a0ddc263850314c900162ff8009017e031c05d8185000a2eb45d98ba700f6015c152918322de2ef489a814b04c209942228ba5169e099c009803900160c940678ba28017000c5968409081a2ed47d982df08d5001600480c7017e000c2ff80051672002c60283f704c9002e00280f516e600245f88c2d001a159c005911084a730c4616860316b610cc0bf840d02de2232005c003167202ec0d1800b029907ee009807081eb001482e8008800b00145fb83f304a6001462c80f500110016129800d0012031c05f85db0ba617fc00282a304ca00a40fd81528547001412982a286af159c8a342a38bfe0d7419b83890ace0d641c08a0883f707ec2a88fae8543131c30382a084a7002489f8c57001244fc12982a3066b0c9c5cf403d8c0617fc219817f06ba0cdc19a832717f22f0401e8b54866b17fc5c48b9b007a2d32158c32717d9094e0048253098e0e0404b4253834645d201ec16f081a21f2016c515000617f42ff90ef168a2d04597850314490036004800d185a00b401e41bb86462fc2016cbf10c2a2dcc61485370ba6176c2ac85fd0256251c5e384c70376159c6028c17029605bc0bf889e801b002430a829f005a002430a85d30bb6156484c8077018e02fc2ff800504a6091c89a826104ca099c0d982b117ea2e345e08c3b17ae0e2c079816f0072033c006835701150ac60018327165609545cf42538ba6176c2ac815304aa094c5fe40058012068c1c08005012d00b60048615005a0a7e5fb8c5907e603d60d1906e805b002430a86690ba6176c2ac894d213201dc0c285fd0bfe00b407a808502960e241298c3b17f22f0419b856701ba0ac45154253864e094c19b8b8e81eb174c2ed855907da0e22016c0090c2a19a44a6909900ee068c1e3829f20ea44d41c08097098e2f9c62f8bd102962d9420680d3007242aa004c009174e2eb419a80f4801317fc016808105560994001800916720fde61b81fb81ce006c00981fa825b176c2e9812c8013412c1c0800887db0a8c1938b9b169a0d6c5c143eb81d6032219ac5ff005a0204155833504c90f1e0018b49078b181c5a24357a02e18d219ac025003604ba192d0a9011d00b60168325080a2eb2192d04b032500b601682e5007905360018b39077a01842fe814d00e2010401f90a116de2282172c31f05450b2e1ac887a85470c845c642538bfe0c9c5cb8ba104a20a8a0fdc23b00e1054e0018b33064e2caa096c07104761542033c33509920c9201ed11117e100b603381fb22de04b482583bd04a6039c02e802d0bfa00f46168bc7029a2dcc2db85670192413c0a988a102de2d6a01ed04b077a45bc83682cb007a0cdc82580e700ba17f42ff84450ace1f2451587cd098e053c0648bd10e7e18f405a80cf02a62d92165c33720960ef4073805d0bfa17fc5ea86ad0f860324827815310fe05bc5b442a18542319a096c5d30bb6156412980e70bfe04b46168bf118522dcc29a85370ace0b92096c5fd05963164303812c859717f427d829f866e0a7c2b3860705950a7e2e985db0ab2319c263829f04aa0a8628a82a118c50b9651d8149209e22c2158d13d029d0a862fe85ff066e181c512850317a90a7e3038c6884ab08ec2df856284a7000c2fe85ff16722cfc5a483370ace28ac82590ee83f71124158805d0006180c129824917662cb45da8ba301ce0324825807d03f614545dc843307de140c3f942538562019c30a859f209615146328449209614541de82b100ba000c2ff825321de053426380e7066e31445e685810191094e224904b0a2a0ac402e80030bfa0e3419b8b3918622f1c0738503104603220cccc3101ba2f1a0a3c003165e03745a0406780ce051a0a9c03f01ce0174827807105a2429a0a3c5fd09f641d2033c449181a0ac40018b3501ce2ea4605805d0bfa2f0c82580c90a2a303c2638786805b00b4150829f17e100b60cc8c04802f43f45d6400b847630da004c09700ca0016263831f17f5000e00286bf000500160a38003800600142fe85ff00122eb403f8169004e4474001800904962eb42fe85ff00fe00140b48019004a019c1f690fb0492))) (q (q (ReplayFast.packedGroup 6 0x4312033c00520560b92004c043046900160029137001203dc8b74065a23e2e6201ec02907710036001800d168d005e08c8676801b0ab42a385968013001489b805f0006180c00b8009167230b460a8c05001a2dcc2b3803d01d201940388041008600fc850828d21862dbc438406580062ce41198c36807b00246168005226e301400b800d16e6159c5e38c150706180c2e28c310b460de4540400d857618a4393859a8013005c1c18005226e017c00186030bfe002459f8c1b179a302c07a8377066e00fc0708a090546003462c857f0b16282c50380af0b85003601f913700be180c15d86290b36053c7d8822b0519002600b8383000a44dc02f86030bfe0194006800901d2019c19b814d00e208ac146803d03662f545f582690d6502d60df81f080cf03a41c1913700be30046098bc306ee019c01f807104663042033cbc3163a17f42ff817f028a2d5a004c005226e005c1c18065001208cc0068067036631a2004c005002e0e0c0329137001a019c19b814d0012017c03885fd017613ea033c6030b8a17f42ff8c0118262c745e18c0d06ee168c5408a6d00ce282a004c00905420cdc6108bd106ee0fb2006c005002e0e0c0328191226e02cc836805f0c060aec31981470b3616842d9800d18220cdc0a68fb1042608ac04b828d032606640a780b5034e2f140688b50834f036c0678b58833311041f88b1a832717fc02c87b720ee30620a7c0e90bfa01f4051846109e902d605a863b0e7a18c40a78bc517b62d640b7803904da022a0a7d0c3204d05362fe86030bfe010401f90a1008a2dbc21a887f11060fbc43e400d8576166c2d080e90c6606441c19137016641b402f800d010a01f406481a7012e131c1c78bd11896192c1bb80db00b20b3413390b0828f001400b862880cb44dc0018b3700ca0aec314859b0b662d1a00bc00500be000c2ed85d3055a053400b8b39045e053c00b8c2d000a44dc602814d16e6159c0018b3901ce08bc5e3805f207a094a00bc14d000a0ab402f80030bb6174c00b8b3f045e051c0a7c1fb029e16fc2a7820b00263eca0a3c01700062cfc002814d0325005e002913720da005c0a68147045e017c0cc81fb01ce08bc15681b90b7e053a0fdc0e700e200541e141b980be176c2e9854f03f6082a0ccc005226e41b400b814d028e064e301814f0b82039c11782ad00be083c057801321ed053e073822f055a0e0417b4147832244dc5be82ad00be000c2fe85ff16922cd42228567066e1f3451587c9029e1cfc31e86af016a051c1f581a31656064c59e8199000644dc59a83370ace17fc51f8a3d0a962d1a0c9c44500060e2c0c981998b7e2d1a0c9c5ff0f92000c2fe8a3f0b0a0f042528fb90a1e2d0a0a6c005055a166c2da802d01ce08bc02f81fb21ed00b60018b46802f001489b906d00be000c2fe8193002e2ce46168c05178e30d411780e70886131c0168b7316fa159c415814d1852159435e873f0c7a02d4067903d16b500b661a844300062ce45e39137089218cc61881991852093c2818059016a190438f86ef09e6129c2508b93026a30ca00bc005226e005c62a8c0b066e456462a8bcd0bfa17fc224851518a2140c51284ef143d005e0029137002e0e040168bd1181e0cdc1ba83ec805b07f419b860707da0dd45ea4017800a0ab489b85d30892005c073822f07020bdc2da85f4802f000c59a83370059001e0408fa4800b005c0038bf1000a305414c8057185a01dc2fe8bc7030e036c0dc8b73221e02d431d873d0cb61a0c14f837904360b3c2d085a318620cd47dc429f978e061c03b8c1501b62fc402b8299221e02d431d873d0d062dcc1c18c2d00062ce42fe8c35098e0a7c0748c371f7a0ac45ee81b506f22c64167857d14d50a7e61a8b73178e30542fe86030b8a30c428a85030b462bda0dccc15178e036c0c3838317e20a6402b807706f2086c1ab8c35053e02d42208c2906ba06e4871843a86bb036c02b8fcf20950a7e06d82990c761cf434182cf0b420a7c2cd82b718090d5e03b85fd0bfe110c26390290fb628045358267049a3e946024325856e167a158c0031672016c109821500e2010c5ee429f8c7e1ce4336863b0e7a196c06d81870bfa168414f859b018e0d7214fc29900ae168416385950a62425213fc35b141506ce2ff833706ad054e2648fa68017000c1e24007800e054c14f8153018e02fc0028383000e17fc00581a3056209840d9827f06f6099c04b84c5032201dc192837701b643d41f8838907ee2e3402a83f287ef43d402b83f38afe0b321c4cbff17d6015c10a902885630e0c01e82b106f70e245e042b186ee43d4128837b0ace0ac21f6c5fd0bfe280450484c7078f159c6334153800a0e0c00384c5032201dc00185fd02a62cfc5fb8c1b18b22f3402b837701b6456462a83c7010a13dc19a86610e3e190434480b5216e161c1099150878f306c5e680db00ee17f45b0817f02de222427b858f09fa402a1aec4f7066b13f40d841b38102180c2ff905f04c1054e825800a828b05bc442887b00ce2222032c0030bfe2d2459a8b2f0ace0cdc58b403d8bfe051489c9146800f001401e8081056e17fc13281c10366006c00980070176167c2cd806502a602bc11f807082a7000c5998b2f218e438402b83771f9d0196014801b0026000c2ed85d3166e02bc1e18554800f) (ReplayFast.packedGroup 6 0x11607380450c7519061bb818b025918fe0f781f1060a0c6231ec2af05e90e761ce839b0bcd18ee11d80f68c73393c29b8e48838b07141894635855e0db2319c1a106d918c61c786648b7b16f4302462b8b7e11ba1b2c1a506c918a61b180c88c2f0c640f943eb855e06941f546158ae61812308c0f9025d18060d6808d0be742fc32e45d1808603da2dcc397076d16de017816f0259165e312833a8b1f009c097440f881e02322c6c5b90c090e461c88fc48b0f00a41da4581857a16722b4c1a1025d159615e836c8aa30af41b2454581c203da29ac391076d0e5e1cb83950bcd0a2e14586048a671d3c304452f8806141a296c3f706f514ae08e8fba8a53139488c452785364542287c5ff1fad02be02d80ae8007000c87744f387be3f32278c0031f6d01a6029806889c717a4296408f80ea023a045c0750115080602b820087eb01ec1fa408d80ea0232189c5ed062512462f58490891f17ac247448d8bd61232245c5eb091513862f4852e89bf17a429344dd8bd214a226dc73b0e65132639d870a898b1cec36e44658e761a4a22fc73b0e0111263a2867a88831ce434d443b8e7a163221cc6ab0d4d10d63558690880f1aac34044058d561962201c6fb0df1100637d86ea87f71bec37043f98df61b521fbc6fb0d8d0fce37d86b887e31bec32b43ed8e521c621e5c7290e190f2639486c4878f1ca435b43c58e521c0a1a5c75106950f0e3a8871287831d4438343b98de2199a1c7c71f0d390e3638f866087171cfc33143898e9a18021bdc74b0c010d763a4860086af1cdc2e8434d8e6a17421a5c72f0ba104b606a805302590d2602f90f6867302047ee425d8102097219bc0e908dd029e03e80a6814701f4051420980be082219ac0830801084602f8210841b017c106420b80be082a107c05f041d0996040826484bf020412f426181020982172c0811f45098e0408262859b17fc1a542b18bfa1372151c5fd09bd0a862fe84e0853f17f426d412f80ba04ba050c07d0141027e03e809e814b01f405242578bfe0d32129c5ff0691094603f8f9882c701fc0b1416180fe05820b3c07f02cd093e2fe84e2849701841e4400d87ce003211ac00321b108be2f785f283fb0e647e241fb81d23ef20ddc05f1f2506e60018b488367000c5a241a780062d0a0ccc0031681064e0018b3e82cb000c59e415580062cea0a8c003166d053e0018b328297000c598414780062caa0a2c003167104b686e806881eb1ca433e40ed8aee0a32059c29b01b60ddc1644067a0fe19c202cc05900cd01c603b8070812f01841e5407182aa095c33a865080cb086c03240679dc20c8c6fa4065843e33ca02cc31f0642377a006c00522920014157807b0bfe0dbc809901506ce02fc0c281a1034a016489a814b20a2051c0bf826705c6004c2cd8197001a04b403280ed049101960029013202a0abc2ff836f06ce016482882e30b3602fc0a3801300f606140d081a5226a052c133800d025a065c0328066801b000c0068b2a80cb001415785ff06de0d9c02c905105c6166c0cb80bf028e004c16e814b02fe44d40d281a1202a404c00190ef07de064c0968a152202052407a4059800a0abc2ff836f03420d9c2fe85db0ba6019402c8071028a025c174823b0b362c0c2a880b3032d025e00282af0bfe0dbc0d08199028901c60328165049101660328249000a0abc2ff836f034a17f40bf805900e222845b781a7026e144c1f4407182a2001202cc00321de0162032c005055e17fc1b781a503420d9c80a9013028a019401f8097029e45bc2cd82e900e1025e00282af0bfe0dbc0d0814506ce176c2e98097000a0abc2ff836f034205140328199807e40220a7c4c722ea053a032c005055e17fc1b782bf00ca46148b74065800a0abc2ff836f034205141b385db0ba60594032809785d208ec2cd809680cb00140bf8165055e17fc1b781a1028a06941b390130bfa01942b386450892166c28a82e3033221fc126886a833306640d3406580ca2f0a0d3cbd102de2d920ccc5fd071a09344c0816989d625d20b2c005055e05462ff836f034a06845b884c706462fea0a2c00316560c8c59940f5898e0fbc5fd8be7042e216a076c5fd01da03d40a48b7b116903d62ff8bbe81db0ce4059c58515fd025e2a8819700cf15fc19c40658bfa2fb45ab816f10c2085c6088fbd17b101660018b2f049217f40bf8b2902de2282006c003165a2cbc8778b31165203cc01c816f019e022c0a886310e7a1932002c0052056019403d800502860924006816501ea084c02c824b178e305402a818922262fc489b822b016630145ee856704d22dcc076907880b303d41098005001a05940a1824906fe025c1f88067226e08ac059832100f640ac5c48b91028a0ddc02c40f5800a059400280f500b605a405d80708327180c7d9843282d3001407a805b00fe17f42ff901f02d203ec802818282cb40ac0018b3906422caa0a2d02b17122e445c5818b01b60ddc814826704d2441c5c74059a26e01643f18b970c660942006c005028605140b28213146e08bc0064165828a44dc02f80050286180c1c0816504921e3c87b8291001a004c0718070801b051489b8003167e2cd400685671691053e1e38c0e829b009c00883b6828f17fc8944145800a019c0a181bb049503de02d807081eb010403f85fd0bfe)) (q (ReplayFast.packedGroup 6 0x2cfc2b0846f10fd2cfe3b7877b077e2ce2315c0b900be087c1138f010c563b5a59ec0c309f12cee05c846f0ae611a21f0cb3d1676030c030805f00b613e459f856107c23c0466e8ef70b7e3b5c1138b2c87c32cec59e80c309f22cfc2b08531095e2d0415385bf097a0f825a0c06100b634ac7b9821f16592cfe29880c50172018402f846f0b3a3c047b985371f152cf659d80c3097a13e405c805f00ba0074007887f08de156c4048845076e0eac77883231c0521fe02f805d10fd2cee7f380c309f212bc062805f00ba2ce459d836d11062cfc1df8b3c967f0d643f04b3b818613e459c84af0bea17bc59d8380967b030c27c805f1026206428386f31f36182429b8f0696770d4459d83bf166e204a59dcb3710712ce6030805f00ba38241918ef6966f1834297c52f0eb12cd61df8c8e966709e41774b319fc6122a597c06100be0efc77c4b2d877e1dba595c3bf0eef0eac775476d99a6089c76743e1803a003c1db805b07c22024422877b0756086c10f8cee87c3016c1f08537077e1dbc10d821f19f90f86595876f0eda1ddc23983ab1ff60f841e386de9657018402d821b043e33c2342caf50d092ca62398ffb0a0e1b643794b2780c2017c02d801d001e3bcc66c83d1076e3bb243fcf010646383a153c0b910fd08060da82a704012c960c5837520b5135626a86949647072c1044b21817202dc1c9804f00550406080812e963f17fc3024b1d88fe0ed258dc3ab1633147426f4b178752137a580c4e91602172c2b5903f0c11065e2c08196960313a439c8a3695eb12dc1d586b08913172c24484e2947f1c8c2d54a3d82fe05f402380a288330d741e4841894771bbc2b54a3789d2132a516c577013a0a3a025c04b014d28ae1bf82bf0b4d28a622f8724944f3f1c3934a258a3a42e250ec45f09b901f603e807f02f528562f283169417159c76d49839bfa25361918ee89293147c7d349478bd6214e180885291ef3bb41918e00916b076427048a1875a3f22442c08300fe0a8a2dbc1870b6d220e6fc83231dc921fe2d9846e90fb114c283487b897e17da435c74106b6216e7cd860a8e6b0d6c39a485386b60732427c3ad09bd0d5e1ab83f90915211e1fc835690770eac2454831818202fc1b783808303041c0c0482d871210140bb46d788ea123221ac4350dad20ae23e82a0905300bc034482786ba18842d2482587da1a8a411c35d078a137a3f3c1d90e4d16a61ae86210b511f6e28e84dc82e31f9c3ed8dbd02e235523f3c7e71c2d206e0048384901713a426647f79c8239f40b78d968fe701f403f817e8fdf136c3aa467b8cf61d1a35ec6bd09151f9e6dd81731a951f6e0b6816f1a751f3615681bf0452082a3e4c04b0145165e48283a911ed0da630f8368839b09342cb40f3839a073c2f3405581e601520efc219036a077a3e2c11d06391f0e071827b01451f060ce834702c11ede3db8cfb043e3b623dbc21b044e337a3d8c3ab1f911e6628e84e28f1f01442dc478d8ea2032403f834e8f0f1b4438b43f5898e0fd2045d13101151d4604082b501911d3664c85671921015602a8be28e9706dc136912a8e9302f42cd4067852e0b24033912a8e8b168c167473f833603f4097473d833a0d1c33a425d868e097239dc351048e094a39cc4010eb21cde2bf860885f3038c05142f185f202f41784735849a15fc78b43eb87d60e12399cf9b0c111cc625f85fa87d70fac28c472f89d63fea396d0070e0d1ca61908de28e4f146c26e471f88e612c424647198a36161426e853b0e270f0437e470788e61c1a386c7530a361bfc26e470b88061d62383c4b12216123436887548e0712fc289470182320c6237cc5d906311bc607d81608dd315fc30544138de2104c20183fb07f212bc25f883b097a202c40d84eb08e63f6437485068de3211c2f4837a8dd312bc1e684a88dc30ad41b646bb88fa1252339c4b90d6d192e1cc80968827104c32587988827211c03d80750de218142bb85750fee214c42783a90825192e37c88470bd2192c40583ab0d75192e03a8079092a179433986e901ea1b8432582748de31be42ee86f1092a0eac40546fb892a175c2fb46f9908e0e94378c84f0a3a196c377c4df08be1c5a35dc6bd0d751bae2f586bd09211b8603a807904ea074c18b441388aa104a36ec04f07690eee348841687670ecc00a83ba8dab107c23346cb88b21b1e1ae86210b55104e20986910cb51b1607280a28d7b0fe41bd46bb9fb2206a35cc3c908291ade23e84968d670c0c1a746b18d9e1bfc26f85cb0915134e27784d28d5f0d5419f46ad8bfa1812355c30306351aa604e81828d4f3e7c13a469d86ba0fb42b8469b878619e2349c57f0add1a461e186c08d171b3c27586858dea141a340c15d056119f627484ce8ce701dc03d847108fa19ca33dc6d1091919de17483848ceb0ad41b542d585aa3102339c4d1104d19c6092831a8cdf046c24b4273858a09ca336c10902ed19a620382748ccf115420a466585c60e12331c30304a50d0617f83408cc3070412f465d80f601d4328465b80f601e43264659824a0c7232bc2dd06fd194622b84148c9f06a40ba464d8a3a15c2325c1dd0f61192623a84d08c8f0ad41a3910883db00440f6434d87960d322f9c1ab0be6022a050c04b014119166d985371b45190e0cd80fd02c118ee081830302c1) (q (ReplayFast.packedGroup 6 0x2a415b8335073200c2054c6a7081220ba018c0a900f601e42dd8553006102a603d80790b8e02bc018c413172600c2048c7b50d4e102433f87b50d722e1c00086690d4e102403a825f03ea0adc15583350b8e0e6404880a51aca35841ea8c6c814b1e4c5d240918bda01ec03c8ba08097154c1e184130063147c2b840018f6a1ae431c86690d4e10244028b990af20004072851501c2038c05e866917321a9c204807b00ea01e4018809100963c7c78e8e6d0a061e445c58836809702f4334833904be098401481c1043100c603d80790096029c009825f1e3233a41ed8f1c800319a45cc86a7081215e435386030812028c024803f014a05ac2f680a9000202b403d807500f200c478f8ea319d21e4c73680690c5a0e340d685030fe900c620480a3008e012401f8013014a0ce412f8263056a0adc15580310f262e9410e858d0481087620480a5014600fc024804700621f242e383bb0932179434d82cc806305ac03d8ead198236fc74a8eb7043a00c472c43bb80f601d403c8793174a1574209851f0f160eec2b84b9f82ba0a8a402c7b50d7218e433486a708122e7c0728be9066a00a400a8393073e0ac45cc8849014e05e424c87b50d4e102405381f510092e7e3538409170e2e5e0518b95802a0cd25c4c15d100f0ac42f2834e900b1a9c03c8b890f163aa475285151cae140c41b83ad10091e2e3c583a7100d1e2e0ee878a8f27076c0eb8792971301dc03d807500f2105c71686c10d920574867840706822e525c3cb990cd31a9c03d807500f219a21a0c07700f20d02424c0bd105f097c33fc029066918e635c87b50d4e01ec03a80790c7219a65cb867f109118e63da86b90bda01d403c8b9f0c7220bc0e983890cd22e1a417c07900f63a8c03a8d7d0bda1a9c5c484091746029c023882e974701ec03c80771c6201d46be8179105f0c446e24639973e1ed435c8b9b0bda2e2403d807506722e8c05e825f04c2004c01481c1043216ec0718db0843301dc03d80750432353c6b185ad868e20ba10cc6a7081201dc03d80e1014e1a6c7118e1d04322e94120855d0b5a104c04b86388d3705e41a3869a97471ed42f686b917120ce45cf8b9b00f601d45d18baf175a07bc5d58db0975f01d403d85bb1b612eb603a807b1ac601dc6a7819f16d6362c10a8ba51756090402d8751105f01ec03a8d931b1635641c18377105e1e225d5c07500f615742d684130b1636ca5d1c3390d4e102405280a3002600fc024804704be0ad4155869b82d601ec03a8079174608645d587790eca2e9434d4bab8bda01ec03c8241174315745d08412974b1de40ee876484330864660821d1d59086610a821919e52e8e74a8ee11b823b4c7318cd7044600c25cfc7b50d7217b43538b89081201dc03a8079066a2fa4014801507260e841cc84d7173e35247168e2f0d8a0f347194ba18a3e1a725cfc07700ea0ce4131825f017a0ad415b80a3059a354c6a68d470bb22e7629b855908252e6e2f686a7171210242bc4b898aea2e244264b878d4e01ec03a8b99170e1e4a5ccc6a700f601d42ba8b8710992e5e42a85750f351e2e1d6878a8d731ae43da47df8e361f7a35cc6a70bda01ec03a835d0d721154353482f83ba1f7a40ec07b103a3e444174b9580ea01e43e3871b0f092e462f6835c8e37077413a452d8a5a105a33fc1dd04ea2e1433f466780f601d45c8871b07ee199a5c9c5ed20811fd635c835c8d4f1a9c2f687f50ae621344249041172301ec03c86929717196c0ee86690e391a6e13a869b0cb51a9e35385ed171615dc5c4879a971b16ac15f8384971717b45c487f88d4f17b403a807903ba1a9a3dac7ad0f6a17a45c4d0410cb52e1e32d871b170b0fdc1d484169707146c58b4b818bae17e25bfc55f1fcd2df6156820e8c8306fc1064031806219025bdc303059908a6114912c96f318440a04599856e16625bbc3ad0f312dd61ea8b6896a3039c17b4557869e09e428744f38aae34b42798d328aaf2d442ab408b805e022a26aca290b4d041608284d48be707040f84523833e1bc2058c523005502ae05880ab02de09b401c85f28673071c19c408b819a022c03440d581aa01a25b9c2fd1f4d2d8e02e8b6307a20f547004b71879a34aa5b7c01d001e10841da47438e8614325b6c0cf0be52dae03a807b1ad92da67af83db1ee92d9e030805b16cb348468a83cd1a592d8e02e805b191a051e1e68c9280331394061805d00b6007400c85fd028e2f2c80084a70006203a5afc24d1f292d762c2853896b716145acc3590c152d567af83dd1ef52d4e1e883d71ed52d461eb83d51f09080629b8200969f34841e78d14969b15d43024193801a064a2abcf7507be3dea2a9c5570baa154a02ac18f00a92d2e0ee84e0969315cc19a4b3987562cc62398b311ff50f8659c84bd07c12d1e28d84de968b11cc7fd43e187c22d145a383e100c2017c1ea83db167a3baa5a3c06100ba00740078323076e0f541ed8dfe968b2d14061805b003a003c27c83b71a252d161f080c300c2016c1e684f91a3d2d0e40f85610ab621fa59ec01d001e0eda59ccb3907c2018402d8b3d1a620f547bc4b4188e6122a59cc3e1167a0f4c59c4b3f896e12cc409487f8ede07fc40c462b907207fc3b843e180be017402d8b3d07c232541918cdc87c30f842fb83e1167a02e42f785fb0c56) (ReplayFast.packedGroup 6 0x2286023888f81c6027a439c359215921c61a782cd056a097a41dc1dd117d201e0a187f586a2095a3cac4ef15b91d2e7ef845f06261b0c2714705899214e2377c10702ed1b7623e84950d6e1b261c986dc8d870e940838498810f021c327c573163d08fe2b082e9047d186e2c5860b1141154e4b5896f0aa6259a2e6c8a1207e0cca2e0c4730b230eac044452d83ba3f22245c5eb15421fd454d44798bd62bec3fa8b06880b18242e0850687e312dc41d43338b1618220e2c4750d7902265e986d30915021e5f48087163e15cc2ba83e717c207141998a89111e25c40448ac903ba17b41ae837b01ea0f241f8827504ee105412382bf089a201c0a185151586193c1c28a548667071458f808707ce0ccc45685ed0aea0f9c7f48bda866717b43a083c311422f420e2cb1f0aea15cc5f08087126e26d44398089139617a42b989b507ce2e12043cb1f0ae615d41f38be1010e21c42b985750bd60ccc2968109038a101223bc35d0e8e0f147ef840f8626173426e440582121b22199c5eb154a27cc4c9808902120d741bd83c907f21054573844d0e3e1454583408787ce021c1998417163e15d42b98be1080a17ac1f3835d07da2f3a202c333126a021c58f85730112103c0a182b1073e0cd2199c935010e2c7c2b98aa283ab2f1c3824087963e15d42b98be1126a3fa4000857507ce1b0c28e8963075a021c377886e810f0eb42ba833307ce04242028087075a17ac821835d09a60dec2c8858b078a0fe43ca8b77091e07543a5847708f2186a4b1c5eb0ae615d45e189628d8717ac2ba86c3132124d658f893507ce3fa451d841717891bbe37788a0978b17ac2b98bc4947717ac36189f0926b2c7c2ba857307ce24fc49a83ad1fd228ea5f1c4eb0c112f860258b88947715d449f851d20d628ea5eec2fd06951a9e28f858b0d4d2f6e4b68bc312dd1e4e20183fb07f211cc275879297b31b645ebc32109552f5626c85e68d7b17ac35e42db85b60e125e9c3c516311706226857b0b8122b62f688ac970b2e141bd4bd19fd22b1a5e0cbc10e8d2f3e4508fe9115525962ec85f4882f0eb42f5837b0e8e134c1fb845f082e09b45bb46c98bd625944c983ad06f60fe4247847312f91b0e1ae83ed1141101608484170d861b243688405091e19b4238814305612f362b085f4954717ac1ae83ed07ce22844568fe9154522b60ee8a249143147c2c5856a911b147441147438bd61d0c3a3487190f221c444688ad03ba22820e2c1dd05fa07124a1c1dd16ed14b62f5894313e627041d680890a592f1e1fc8490978b26f44df8bc38b16410a5e0c45f162d2efe1a8837e977b11cc33d4bbb89d63fe25dccf4f1e920f3479f4bb79a96354c3038d50976b17bc2ac4bb389de42b25d8c4eb15a92ebe25e8494975b2104275881e97571a540bf4ba9855609925d3c027208d2e2e0638b8a974b0ad45d1c19d06d52be62c58af8974311cc26d4b9d8922122c1888488973713bc4ea4b99889a16925cbc2170a752e561fc870497270adc5c5c2650052411a3c3c78709192e1e0a182cc96f3146c41147f59f521fd25bac2fb05992dae22c85a496ab16143044b5388ea2dca580c2dd070921a64348ad091eb17bc2a748698b0a2b32424c32b065a23d2417c57f0b162b3a416c4e909d62aaa402c57f0b1627e23fac475146d1e4e24584a9079a141a3c8c4010eb204123c5cf9b02091d160d48ff88e87117c58d46b996f204fa353c3bf0a711a76084871e8d370eac7ec467f9f8a1562334cf9b0b8d19162f681090cf5182e1f687570c1518e61958a608b8f161430545b183521d0a2d7c4b5156116b64fd89f713b611647bb455d8756138a2a9c58b1fd91516893860a8a4f17a4269c51d0d39103e2f5810910590ef615b859a8777068c09742eb81be1d12172c44d16e909765a98b54848315fc58041df8066077a10ec0d3081d086623d84d2835b036c293410586b21832057c0770bfa01ec5d98fd1176201e45d49137174e21a45de85db0ba62e72056c5fd0bfe059c013901d208e067400240198186016c03081650bfa006427d81b28153067c08240a5807e1512048c2b305c900c6212828310922e5a000c6b90f6a19a45cd8639000200c4054807500f636bc3da86b90cd2180c05280910b1a36c2052c07500f201ec6be8575067202f412f8261002607046b180a505d60862054c57500ee01d403d8d4f00f235f46d7802904be097415b8d930c0e36ca048c07500f636b40548da30aea01e46be87b50122358c0f781c1015a097c15b82ab0b8d0246030807500f201ec6be857500ee353c05280911b6602b42e38c61033a181c6c940ad8aba025a054c07500f201ec6be857506721ed40548d63038207d402183d518e902a61de8b6b0aea01ec03a80a501221914209855d0aa502462ba807700ea01ec6a780791afa16c42d6800680631ed435c86a708122e1c2bc87b50d722e1c00086a70812180c03a80790062212419a8393073235e46bd80910b1a3612048c07500f20f346bf404b97d20cd4014839f0d02098a018c7b50d4e17b403d80750062012c22687f4809700043da86a7081201d403c8d7f066a0e4c1cc8d79079a35ea018c7b50d722e1c33486a70812180c03d807500f20ce45ca8031089a16bc2c68415066a1b041cc804a80631ed435c8b87067219a435384090122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c44a8895b12b20fbc2e68f9112ae1b9411786f5095e21f2138c4e90bd205ac282861f07121d044d887e514c21f8c37a8753080e1b8c0ee910b0c123e442d482a9088a091c138827501a21034592850a882313a42f48a491486147423d90ad09a23e9c1e4c35102862dd20b4cff70bd2060404383c902d210442f4861f06ba1d4c1e2810509d625f456c81dd16ee1e6455583a508f1104619589b8879317a44d48a4514d6254c0ee835d078a0f245bb84108b330eac35e45338302021c29985990b5b13a42f488728b5344bc403910a8b33021c0c085330bd216a42cc89848b5317a416285a91536115c36345a98bd2166630f87230afe2daa299c5e90b3222342d085e9058e29845fd861f0dea12d428342c78bd2187c3a984e90e6d09de16385a6830306040a185ff0c2a021c13b86dd0a6629ec57e8ac715d114ce13b80870bfe18540c081431fee16a429986dd0b5a1c5c4eb45ada25e10043ac837b0c1217b42bf89f28a671b7457d89e10afe17b429945a9935a17b431c42778302050c2ff8615010e17a42d68277154616a47d4912f1016133455984710c1516a67fb832b13cd09de2f4827702d305a443942778bd209dc274861f0e821d4c371912f10161334238860b0c1215fc55842779fee17a430f8753020a17a41ae80f5078a0b14275897d15b207742bf82770f32410c2d48085074a0f9c60d45ad8bd22f4453185ad14d92f462f48599111a1d04371912f099a202c238860b149522363a7888c958f1e448974aa389d213ac56d488d8e6e29aa2d6cfa9225d060604385ff0c2a06047fb86dd0b5a17b443986388e2f17b436e88728c731b7453c8bd114f516b64fa89f30afe18243a9861f0bd61a3c4e542578bd222320c0c0870c7217fc30a85ad06a20b3412b82fb048e0d642f48599030225444ad89530e2e25622d6c0870b5905a627481688b5b18e419585e90b591fbe3a987878bd2187a31ccff712fa17fc30a863906a20b3417d83590bd226a44d889b3134e1c5e28e873708f61fba31ccff712fa42ba0c0c1dd0301182e08d84bd092d16b6856859989d218e22a9c60b09bb14742b64449877a19fa1cfc58b213d021e043804b82ba30842f2834f073e012a043c15d18421794043839f978a1b82043c15d1842179423e8ff7012a0b341a8834f048e11c415183e7010e2a8c2cc846f02fa05fc0838085073e112426e84b70b5911260ae82a3020e07f41f3864d0e2e1b442248553096e12322a9c64d0e3a101c611871b0aa51126083815d054612bc22444dd8b5a12343668f9b09b916b630d8ac688930f9c326878708910e7e0fe839f0b5911261f38c23089219341f687572216186c557404b82ba012c1514c23939e186c4e64c1f82ba28dc3708571183d30860ae8681178a13e260fc2a3084a05fa60eca290b551a1622c8684983711342184c19896e305e1d58c1588ea0222609c1ff0a7520ae2478b951631104622983a908221e641f381dd129e254c0ae882a838b0eac0e24c11896e1642606c3ad04b530261d681c4890f17fc438834f004a00a424380f2980f17a45124c05972a1382600c5eb1f8e2dda5ffc45508212ff619588ec97f72a0422b8a488e571cac2834bf98e4a169a2d4c2c50b51101637a875308092fde16282c311d510be1f383a5085d2fd61ba90ac97e70c0c2878fca97e31b8c2664bef896e1a2e3458fd8880b13ac2024bed865a24325f5c32d12012f9e19688f88e57100c3954be5858e22fa5f0c6e1017628f2370c34f0dc20b325edc2c50b4d2f4e1e0872097a315fc2994bcf874e3f62406c1c11019202e23a880a978f0c241294bc5817e15c2327c64f0ae22e1627c864e84b711cc35e41d18036074412d80c8946f01fc01088709327016c02f82428aab046c2a7c4bd170a125a102c5550a9e08142cd497d89d613a44e9450587de14b2280c73f027113fe27f8f510a0a39fa27fc50109fe39ea4b8ce7d1e9e140c7aa44d18e821b8c89784d114860fbc530480d8556097a3fac3ef04811e3608d81828c7313ac52c4571818e06947f0452d8e821b8c1ae83ed09d219f451b81430b9615c485682470fe9137630d910b0dd22bb2265c4ef0c11122e1ac86e888f312f44c944218abe17d20c0c5ed0e8e0d747ef80f5062609d4042818087ff157c7e1439f88422f1422484dd07fe0e7c34083e7099611e41d6848a89bb2f14210844909ba05745c482b10bca0b344388351056a006c04a878d02fa0d8c08387070c7113761f38421178a112426583ab08f1132e26e84cb130913761f3897c89970f9c2968478889317b44b88ac903ba132c5c484490095132e1f38abb0e8e1d04274845f0dc6132c2e584dc889320344b8893515a205745c482b11562091c2f282cd06a2442c04a87530ea211241b18f8f14a92f162108ac3160e0eac296898c954717bc0ae8b8907fa0ac419c83bd0bc219fa1ffcbe107fd108649a8aa308422f0e2bc8b1e95472a8c23e8bae97630efc5ae4aa397d210845d8497d8bda2a8c3a385cb08f6117c573897d03ba138a5d8cbaf170b175c7ff47338e821614275873295470dec2008a3695430cac535442188422c7a51dcf671ee60f4469549938236126a4c8c575163d24d632789348dbb13a45d8464f810e193c25e86dc92c70d6488548c183ba076c46049358c9e2fa2456c36d1fc1) (ReplayFast.packedGroup 6 0x21c60d282cc90b7216c7868d8d04da3aba42dc85b04d209bc6c0485b9ace09ac753483b82a243ac002482d89f20a8a405c0bb08d1201e063913285df0abc177421d807608723fac1c104c51f8e86f83808f87067434a41ed804a07b23ccc39300551d3e15a82648c3300a401286190e972f2c00247378bca0c6238dc4610d891c5e15e859e80ab129c02a468f99ea3cc41e88f328d0b18a4380464f877604e2326cf271d7609a47894639817a02ec1b54113822600aa314c305060e00aa30dc1a3027d183e1ac835b11b916a641685a88c130d543069127067d173e25b84b51389173608c831c8a8b0d542a2833e8b5b0dcc1ba8e728b532ab42778ab48b3316641b983791cfd166679483751ce915c61ad89fc88cb11943aa456d88a60e9c25b8f6486c30d84314456b89060cd2243c57f1fb50216042804b095e144c243851909f605740bf842b163d14ce2308518883b1074302413b8e7e04ea296c6610cc5142e7008c8d07aa37fa1e1c73f02f9021604283c30d1e1cfc08d813c898702f405d836c880317642fb43c3809612ec04243398a3a15aa16dc3c3062d0216042804b038b176443d41438af21812042c085009617fc3028579028607140ab815d0671091e5f689d2838b28dc166887106c6006c16d41438bd22f840ae8143038a091c2008c091521071654d8ad9181a2aea0a1cbe102ba3fdc2618143038a292c23cc32b1389050e5f0814309de11ec2f484788987130c55589751516274c0ee8c0089871414526832b138d121e0ab8bc488f32fc43a044018bd2100219cc4fb0e0506061e586de812b14742f481dd05fa0602042c095010a17a40e2824788022ac2042c095182e17fc30a85e9010a10045594085810a17bc2bf824712ce11e4557424789de0aa430481430ea6091c1a740858982121c0a1857f055202144b342a989de11ec4798608812b17fc30a82a9012a14b42f7833915b22aec5818aff07560efc28d85850d621c2429c43398a160ce42e08ada86730ce4261450b8a1625a2296c87b0095142e19c8abc812b0574166836106c60252282c4730b3113461ac84cd8e9e171a261c5c112e90aa62ff8605183e0aa4550870113c90aa62ff86150c0a307c26684c3065617fc30a84cd0bd2134423982a915b5136e2bf836889a317fc30a85e906f6187c1fc8753091a041c18c848b13cd13365368a6b0672254a261c5ff0c0a18542f484c2812b28dc0ae8871012a183a261cc1f157a2aec1548a4c88f315f4042444986421832200c4ef080102c629080b0880311ec1bd8bb308020d445c384cc888b00a40f844178f3a12aa201c5cf0999091e123871509b90f0e0f181e900550ce62bf8084810f15fc39b903f0ad902162f4861f0e82289439183c30b4e09a426e404b810e012c0428555157d0216201833902ba021219cc5eb0096021c5838af108ea0ce44f482fd12922c145bf832d12410ce6025808715e2100c5f98add0286401c19c440790b61c82201c04b010e29bc7fb832b13d1012e043804b131a3fdc4f681dd0bd20d741e2872716160cb45bf892482a7211c247404b809614742f4808702a63fdc201840712ee275454681dd05fa0fbc3a38fa7082e11c43a58aac880f14742f4847b09de3eac5b989ba82a7021c02585ff0c2a3fdc201851d0bd21d047cd815313aa2b8c17e857f0e6e3e9c261904282a71d047cd847b09de3e9c17e8152880714744ef898115a6077417e85e90e8e3e9c222847315690ce623d84ef11e61832154c7411f36122a0c0c34b0dfa1f6a04dc09b0305054e39b89ee80970574025808597e62c7c2688c210af2179404a8a37059a21c41b183610c1d012e0ae8c210bca28dc166834f056a22b40ae8c210bca0d3c19c8247059a0d4451b85ff009618540a984830bc2175c0438571089205fc151808507ce193438e84070e36186c4c5415382ba021c2ff8c210096179430a82cd069e0d441238ff713de15fc2a94087810e054c7fb818105521b742f683c885531b742aa838113960d442f590ac830306040a9c08708060aa40a9444585fa17a423c84710e95054e2aa8152858f076c41d415382a617a430f86db0ea60b1c27490070c190b1e56c8abb09d6442c258847317ad054e2f485ff0a3a1d1c1638615088a1414296815312be077450e44458bd20d741e2844512ea2aac4a18a8a888b19dc5f38beb075a12c412d42c78bd20d741e2861f0ea61d1c28e8445058e14b40a98b531565111628e85e9088a25d45f681dd16fe1c9c56b444589d61cdc2228abc89a3057461085e5059a0d8c5c284f9173d11e617e84da888b0bf45d04403810e3fdc154897d080510467f489e2880717a41e4d00721590aa60438ff70bd2057461085e5146e0b341a7887106a2006c1e4864f05510f261b18b1f02ba15e404a875085532e7c27290ac84e312dc3424181810e05746108b1f08e2175c2f2847d059a0d3c4388351002617dc2fa838502fe05f425785bb0f8610940838b9f09ca18343a987590d9e100c246850708b22b2a0b4d0bb0fb5021e043818102d213d413883c91fee1b7415488730bda27cc1f787f518a624d44fa42a9855226f21e4c6dd1fee2784154c5ed10e509c653c8a4714ce0fbc36e850517d2314a0b4c1810a663fdc0b485ad04e1054e3a086e30c3e1d4c885912f0792054a138c4e90822)) (q (ReplayFast.packedGroup 6 0x161426a87e695f32be457d4c1b923a147448d4c1787621262606c577052530265518af68e732ebc1ed8d1c899f15d42bb846a87df0fbc39c84ce87e7146c1f9457d8afa1692600c73f05992fee126833a87870f0c09c4bf38bb21c025f8c0e5013d2fb60ce817a8f93108c3e44b339f3a11aa223c41b08d50aae1558b3287730ee43174055888e01525f5c4c109f52f9e0e0827904bd2f86079826497ab02ec2374aff81b22bfa5e8cfaf002a03da5e2c54b012d2efe02d80e701910a6e0c5829b08751a262b985c2816702cc1bb818b0d112ebe5d78d1107aa3d925d7c3cd07a234a25d0c35906b62812503c359140d2e7e00a80968253013c0944b8787260eda441ce9d044a337a2a1c54311050d3e1a7819d04a52e1627b8b6b01910586081816096ef0f541e68d1496eb12fc27a4b73802600a41db4b6f824a01f206fc11900f9019e06f806696d702fc041807f10592da6040883096cf17ec09b86f98df217d25a9c13706311d363a68c868d6733342b38ce08103020403f86b2967f079c2e64b3b804e120c443c2a1110e0a7a597c0a502712cae1d68b1896070b740524aff8a0606340d84ad98afe21aa56bc45913b924f686d82ce9183234c4f481d91279075e460898903ae2482563c41f157703942354429a0a6137a050c42901412ad60d28512955b02940a0416982d21ba2550c86d16fa170a548ca6b0ab12a3610481c9062d29ae15c8b22949317a47e345238542148c14f45878026161a521c305062d28de1128227183a1382438c19f10e1229e0c78187190106be28181ae9147228c11188a6882f105c30640e188e6442c27584b1082d00fe01f80e094570124362474b8e960e4c0024a29968211cc7f2433b86b60c0419d4a258bfe2f541a74a1d8b0a3f6a503c35b140d26e615c8208856f0adc132498d931a085c1108ed8931b3acc10d8e9c930b15842fd49818bd6187a4bbc4b90bf1228e01988a292e30af42cd4689835e0e3434448a98afe332a164c26b052e0b22453d0db059122960c58dcc9147088c034489581d611aa445c4bb0a310ed600883b4910f067c0b041b780f201dc6a44067836e09a403343b5804e0ed2186c029004e0c32440c0e707090c3618683968ee30c8c3b84875865e0cb44d544ff89fe25c2159c1c705660822146c575051921b615d820e807b014401e81f4908318a4015810f063120f61a88723145520e622a83a907e7169451484de85d7048418e41f990c6221c33b8863110e07e41f982ea89bb176418b42eb9152228c453857f05d615dc43684dd0e461d4c2d382450dd1137637f87150fb613740ee824d10ea3f2c44042eb9152229c2bf88a3111615e416e837f06a21ba43a987570dfe1c5431082ea90571c34122858509aa1c9a2e4c719063e1c320fcc1f907e6218a1a6c34d0a7115060fe855887e7221c33b88a916fe22940e9858511460e1439382bf09a907e644381f910c50f8e1e58756848b0d4441541f991462dfc452851b0a8222a417485610b9207e42fd8245089a1c3c257806307e622541df83e28a832dfc452851b0b0a150415f85a70e4a1c842648f9b0a760c7c2e3454196fe22942a08757177e171a2a0c5850a360f141e5823f8c42137c5ae83cd0b4907e65bf88a505d2158411f85c303f215ec2a083bf11291c3638685c68e0b1c143aa41cb8396083241ac1bf04111e9e04082b3019114fe0ff853e8d971b3c35a42eb8b4a0bac58c462b901e1e9c19587d50c56203c2fa82a70f4e17b400c8605070a16ec15f86cb103d11c6238867a901f203c1534813854e0f8427587d4895311cc254480f89d60f823b8c3211dbd18ae3b887ab0be201843158b3b167a2d9c5b482e507a23da2401c2a709d613a440747ab8186016c35c477780c2017c02e8dfd1bb214dc6f947718bae0a9c06184f90c560f8427584e9101e0a7c5b78bae8c570064302454386420c7c6f244a3821212421a5c2ff0695102e389853c854f0a9c2518812854f0a9c030805f00ba37742058de689470a9c1f0806100be129c2518ef5097a200c030805f003a003c41a83b70eed0a9e19187ab054e1dc4315805f00b6090c06280c30172017418f854308de0ba41b68dfa8a8718ac030805b003a003c279854316c51eae315806100ba382a315c2a70ee202e4030805d00b600740078561081611bc7028c8f07b60f7c6ff8e070a8712f41db440b854e1dc42af8839077e204a153c21300c2017c19687ab10260a9c2ec85ef1fe220e43158803077e2cbc59f85f11de90a9e40982a70426018402f801d001e17d47ff855b10060edc41c862b165620d2153c83d054e3f9a175c40b06710a9e175883d0a8620d4030805f00ba016c00e800f07c23ffc15383b71026200c1d5850b0646129c775483d85d603142ce482b857e0dfa175c84100c2017c1758bb50bde20d42f185f7107a204c19687ab097a0c64401810708e60eac41542eb87c2018402f805d107216144bb8de905d63bea4bbc3e100c2017402d821f1932348c175c4a710250a7614e82ea92eb079c18b495f8976125a4acc1e71f95255e25d851292a306a4284494989d218324a1c0c70b3524d612e8d3281c3038405145ad8b5a3c9c1bc8e7c8a0314040bd48f388ea123a46ec4eb1ff922b68758150911b046c339487d80fe02041a7479981061e62439c1190305) (ReplayFast.packedGroup 6 0x3d8c2638e4680bf043c02ec00f05b5016e0ac810c8037003c5c4868104b2121200cc00f0246044a007c77b001e03140618384801f1dec1f084e50eee12f43c0801900ba02e400785f50bae0184401400f8ffa031402f805b001e006c59e8561102e07c43b783ab05c61db205cc5a1018a2d0c43f82e91325017615380b9103e11bc22c8b2706462cf402e401d87a23bb200cc7770f0212f43fe877b054e006405c805f003a003c00d8b7f1fce07c41db88170ab62ccc02e83ab103e0c8c22c8eec8f031dec40747778ef60f8415384eb018a3efc40c85f70bae1dec1f0880309ca074c40b806110562eb23b8c0330d41018600c801d053e2d24302405d80c2017402d8b630a161e0470246718ee20c6a315c1250eee19c2061c0c5018618ac7e587afa06e0e023d5c225043e3a6a3cbc217198d1e061ed8c8e8efb0eac28d8b948ef712fc3d547778bca125a3b8c5e509310bd604e8c0c858b049439b8498847b17ac5de40c58faa0314061881306da08f42ad856106b20bd41978b2d0ef508f606280c306da1f541ac82f5102608f41978c370abe0f543c082c50af6101a17ac06100be017461f42c580be01743be857f130508f606280c306da1f541ac881300c2017c2ce823d10a21ddc3b883bf103d08f62b187d506b230dc195805f00ba016c4a687af05ea08f40f38797058a37ac1918ecc85eb21142b180c50172018400e800f046e0bd41a282eb020e0edc40483ab1e720f5c375494d80be16144a6877696bb146c1df84df0e262d7261fc7711be530de02f805d00b633441918c8a90270314061836d1026017c02e89fb86420c7c6f3481380be01743f0c9fb1dcd0d5e23983568fab0314061806100be01743ea88130bde0db43f083bf186b1dc46f9831f1bb9204e43d881297ff17a45bc463f80a218fa5f0cecb043e33b25e8c30716ed2e6e090831d1fe20c1c1c28b77801204e44efc5690701059e0b3813892fb0ad44d848c191820b961728b771a4123066968f6907a23dd2344c68908d1075e0eb88c08457272c1d389bc837f25f45cd89de8087010c0df822b1675128e7b58f7b079a3e12189c4a302120c4a5e2c07500f6353a1b5c0bf01020daa2d1cf710b463cd25d7c07900ea01ec6be405580ee01525c0c37506f237aa242c485090600aa147c603226e0a3a232c4650651229e11280d4914b0ea45ff4195961213ac5744191914e326c0c48c7e831f06440c78189032a385a0c8c8a5030e06446e848a5914a372a1a2c1e70639082e1198bc50a9600a45e880bd041505860ce834502c12cee07b80bd041127ee1918dfa821b04340bd49f79fea0d9a4f9c0430c7d27b60d08381100d040e0b0810301860b2431449e581d611ba4edc68d12d5273e03c80751af5213e1d681d5109d27060cf9001004e2f2a4c0c6f30a0d20a661685588a1b014429a42cb86b60b2a066c0cd1051023e067808e8833260437a85eb074e114c25b86eb0a1a05cc20c44358bd617b44d24105989e0412189c435062526c62ec85df0bca2f820b3c0ff0ad1040e081816691b30d6c885411f86b61832088c111023e00aa3c9c4b30f25170e2b085c285930ff459d40d181a20b2243cc5770d591e9e02f87a6836f01d40db4309833640b2050c0e50141074618481d086af17ac1ab467f8bde19fa0e1c04d03851ce639c8baf07ae0f4c1e78d0e8e731ce443c83dd07b2346a43ccf5907be342a39cc7391eb521b625c85108b6313ac59b4547988221b44e08547139e0e9c61b86bc8a8f21e446c886d08ce276c4f689c113f6115c62089f7136212f462d85470b6230fc4f2487993b627cc43c8c4111b227b44fb8c51136127ce43689c1186a12f45c0860a90db23644f985e918a6315430f875311b227b44fb886c98ab30ec0254c5390f2310446c89ed13ee26c44ed8c5189d6258c627c70b12a131361df851b03fe14f2625c2e70709310662089da94530eac5144c49877e13ac5144c4589d60d6c85649f793b60e041a888d913da27dc88542b783820ada621c585080d310646c84b513d927de4fb8752987f21e423e860a91b3236443d49f78f0e27ca29fc3bf0a7d23664ed870309ca23644fd85ef13ee0efc61989f28cf717ac33d4b95972a1a6a61ec4b902030404308849687d70fac1c0466f897619ba61dc577163d30e628d8c1291b312fc46c4c3788e6276a61ac55b13ee27cc5e0c5e90a362f025cacb9509bd236646c89f2962f07fc77c48d993b6236429989c091b308bc4fb83bf0a362c5c37e83c10a7a17ec2b081ff11b11ce639c8f7089ab08440dd825285870b0c26a4c338a362d54618c3e316b9101e20385a487e716141f9421185720842613c19d06d9100620083168cd319a437e4b9d8a36213a4b3c30122e11a3625b84b512cd103e0ee86ff0d1a103a4d1c4b707562e7247ec3ab0dd521b64ed89b113461b961aa910a8d43062409645c385be170a2a3c4b509ce3ff2201c54710d90cf63a986a10dca100c19e4597984e165c47e403b805e00e401d8cbc985b0e747e24597874e165a614c04f0b71309e1d58596927b035c06a83791279110e6a38e1f04da386a1fac44307e91c5e7c28f6b07b634ca192c3250e2e094a612c0fb02c5308e7468e4d02de36b256bcad713a93086441821f042e332260fc5d31f393076014826295f7009400881f089ab))) (q (q (ReplayFast.packedGroup 6 0x36941e88d9c85af0f6c1e88e0484bf0cc41c7862d01aa03341fa408d8c5a0e3c198405d809e014418e402380462dfc1098371061e202462583310d321a5c220838f217e184c32f862d011a17ec2fa8b0116d216542eb85d90baa027c02e8317063204dc1c08385055e3f5412f8bd50496160c1d1425f840206440fe8b64840303346db83db1b3d02365bf81ab011a27941258738835708e4076c401026e0c72046cc4b10122dfc10983711602027c1008385046e0b5c11883171f960c742f285e3060a26c45b4813307020f840b0899303fa25c4064818501da0344553808d019e06c40d5845302de3292100cc4b08dd03b606683f501aa228c047c0351abd02360688aa70076033c047808d02de110c6558ca304023272068cc6b064631ba011cb7f1f6a0ecc1098371061e202462580ed0662027c1db869908820e3c01483932036197c343862d04be008c25785f70802174c11b82390b2a0dfc7ea8a1501a20f5c1ef80cd1b4903461c383d318e633c40688ce6870f34bc692856719d5097e0768b7f042617ec2fa85950ba6176418c813707020e14157825f142a0644066829d880e0f546db41919a4e33b42b38d388047008c081c23b0709008e625846f18960ecc0768809013e2dfc7da821306e2008c20082370b2a040c0668db507aa369a081cd2919ee0a7469a402390120edc1c98c4b076603b404f84330c060e541c38027004600a45bf8fb5042617c41cb86ab0206221c551831d02660e041c28211057e064406683f5114635941ea8d6087eb356c1ea8d5683230ecc204837103222a9c1fa85c1113613d4653816f18f10fd622e81b1035611642d58c2307ea329222ec45d019e31da553cc81064632b22d5c4590b552a8e11b838484bb09745a7488f8af2223c21844079efe3dbc2b38f1a833306640aa83cd02c90ebe2bf8406822b0ebc08a489b9546226a544c5e30745285e1e086cc92db285c126896c83ab0eac0ea8b1a950f0e1425f84010012204a50ac4270c0927964f2838491372b8c2778c088e5715645488229142916ae39585aa8b8322bc44d85c1112128e6485892b0b82245a386c70d159928ae48481ff1599288625784011036204a2d7c5af096e12cc57045af8b5e2b0a50dcb7f097e0e041c28351057e08dc18b82fb141a2bbc58a8b1315a210a628d85e9075611cc2144a0d8e422b845618b0b0efa2c1a502cb0d15de1c1c56849fd8756301434d472188b216ac39187211f36442c5588af515cd264e12583a28edb2c1c38ac5eb06ba0f141d584df0b961af2217c385070240dc157876c86731bfc38a8b19085e0ce24c7ca210d4e28d2372cae50dca28d24c1c3730b4d118e04f84630a3125f61ad85c6891f137c2e5848e824718ec09149798a3e162c609486786ce001209dc119030605f401f813a852f0a5c134886692df294452e8bcf148d045608a83188527114c4e1429185222ea41494659950e115c55f463f8cb2049431f82c492ab2c4c5ad8b0e929b2b445ad8acc927b2b345c18a888afb11642be48e592de2d7c50c48a781fe0c62442c97916be28821cdc0970736125208ac5e50229017e181805e869717b41a5401b910a006a0d7c0dd035d228e01988a68b8715d42e1487f80ee2f121a1c34312f9014e0298bde83a300840e8429b844e24f206dc0db053502ce06d80b290cf035c45148518bda2f720d7c18d035d17862eb85e081db25d44ac81e705ba03b44be837c85a30ea454442659e9a34241e88f42817302e417a82d104c921161d583a9141921064c78b0d17f628ca1b5c0c106d51cde090873712bd208e21681828d570c0c2dc8c2903d21aaa08ac305022a305c16d405d85b60f84012805c903f2b444b98bfb143520660ae86e0902f069481b42f9850a0be202fc05f1fe9204e1c0880f8d72068409f480983d21f1236ecb411135148e36e85228d030c0c3408ff49007285c564896d16be29420e1cfcb0606070a091c6f10631006609181e903c60062091c317063a048c16d401985b6006418c47fd8ffa253a3eac3031f961f54613850e8ffb27f45fd8a548fab0c0c7e5866104a51e6601383e088ff11fc35b479592aa29e45fd8a048a5b031c1b1852c8f0324944728867067a2472327c701023217342ef864e8ef70e9c5534777928e28e23b7c0c70edb02ec17947518e0e245a2a8c19d0aa11a16014801503e1148e3ca8af0893704f409f80411f6511fe23e852287630b1c4684159817613e2093c1a910bd045609381148223056424b8495075e04420acc47f02b204441d8849a822b0454015468184b20c5a19ec35b129213a40a4833c8c9f0c1c0c18b4d0c2a28ac01f864f0a2919c604e817e8cdf1fcc1f5c3eb0a2518ae0be8309027903ce0798262893317a441141c38386143a173c2e705ae0322240c4990ce2120423f81eb03ca00aa314c1250c56126c24b8051163917862f085e5105112ee0ce817c815319bc08d84bb0a2602a40be41c382c6309457d86aa801f003c0e14111801e04421f5c00f07d502c600780b08b07003c83e452b801e2e12242c00f0d090f86007884086c3003c3cc42e9801e0d8216dc00f0c510b560078750854f003c16a4259801e14aa064c00f019100ae007802a82b3003c2c1411398760212086c6211719031608c86a8818712fc28c40b98aee027414840619eda) (ReplayFast.packedGroup 6 0xac218acac112922ae2171c0410639097612e83ab02d22b0a170ca11154a251c4b042d79f6a13ca14eca2f160e1cd44c442498492265213cc77b1595097e1d483ab12b9097658483ab158909461d483ab150909265658777162508062fe8603000a1d2c18a408d8f5e0e12032c065011907c6078810a80a3014412441df898e349a0eac25d126905860ea816107a20f6c7a341d59e7a33fc1ea8f3883970f6c1ea8f2e83871c5c0e183dd07b234b20e1cd1507be3da2055c45511f5003e00780ab10360c72007c119001d04565b78125022906461d58bee82cf2f54233802707fa2b1c5d540ab801e046405541619a020f34681400f9736003a0a3c32301a7142c16b8147191d034605b80c105e5032600e821b0c2633c434783cd19dd027e66a83cf19a501761918c92809f0ee40ef40399a262dc468f4023809e0eda007c0230072003c01180ab00ba047418b83050bbe0dc43328677070a0e04176834902c2027c61086150766165c7438e471b3e16dc68a405d804602ac33b805c8157059c1c0407f80fe0322047ccdf0646325a02ec023070a003c7f385f50ba61994026824b0b7a0924460400f8046003c01cc81b063a010433b8190801f008c33b800e80430344125400f80460dc41878a870ab6003c18b8fcb063a10042f285df0bb20c1c1828831020e047425783810266072c0158665070a0d0c0b082ed0b6a16fc04f824b00420dc401c83a507660b2402e8a2b09221b3436c808f042e087c1918c82811f2454492892d123a11cc2738ffa80bb0dc47f78781015608941c34039803a28ac04784430a6a0e541d5821707ea2312010c24b020e00841c98039071e034a01cc38f0881008600e838f00720e540ea8217120e23fc1918b34801f0e1401182e315f62ddc01182e300ba28842ad804d03e20924014809705c601340f880290ab61f342df85bb0e7200742f88a2b001e2f2c302400f8bd60b8c02681f1005200840838afb032611c400740658436087c032408d8882089c2c1405d80460174332808c836706cc10d821f19ed06ce66d82271da903b613c8cda819b0334191831f1bed03363948ee280bb0e1402e80cd15f62dda066c0230ab60174198804d026607c412485f3070a00a42dd85b50b7e42cc1b88097061e10dc19a801d01a6033401780350401034e191874c80bb1994011c0d3150e03b402e80230bea3f9c2ec83170632078c08383810386101a00ec01d05c103b602e80ed0802008c50d40ed95460176409805d063a0e1415f838106a2008c25f8107095e2814390876d15850176076805d0366092622283b6836706cc07683b3005a3e720d9c0ed00ba008c2b183b3076e00a40f888790366177c34341b3876e0e4c25f85ef0b7209245ba84f107d206ca076c0ed004612fc7f385f50bb20c640838381070a070e1a882bf141a2812076c2510ac617bc25f8afb085e3fd404083030a5a143c026838103861f040588385144a03b44478b1e84a3158c12f85ef03d617fc7fa80810606043c1c086810162179c1c28363090609442ab425f866212fc14e86030bfa0e0435f825f2166064c18ac43717d10a762b1833103d60a7418a838517a20c6218ac31501a10a762f7829d0632178c2ac897106fe0b4c2cd4331845240341bf429d821e0e041c282af06de25c439580bf016109e677783d11de9097e5ea900f08dd02ae0558cb8811b203c046837c840335e46cd85671b4106d613c880c8323220407b40d18a9230b2046c13f13da1ae2011c3710046034c06885f50bb20c5c18c804d1fce19042ca8a8707020e1485982af01da02340da8b8717ce06420dac24b118102360268595061e06d47ea808c83c33be41ea8f02836b0c3c13c808d811a3ed41db8393053a06d4017825e811b23040fe81b5011a08020dac21f17c23c242b38efc81db0abc2338bd501d640dc179855710f23092069c81b01d9034601180d30ac500e61c78535072611042a081b5042e0cc434c838b03c200e406845419982332c2b38cba8a6b110c170803b072a06d410b81e10c620cc21caccbf19860f3465e438f811e0e4c1c7825f005e00cc69e83231ab9023e309825f005e00cc04742e18d563362069c38112e20b82055c0d3193e333463780ab19590e1e74983d51d2d0b86170831d062e179401185d90bbe0e041a1811d150e178c7e58a910a6a0e1c217438f844a087c74f8e910ace3a521c3c3170bb2178c2f285df152207f45358161080212bc1b8830f04ce27947f7824f070e226c51c87ab0f2e11021c3c38f08820e1c1ca8697042e22a21c7c57f0a8200cc11283310d320e3c1c5862d03be035473445419d820f6c76342e187020e140b3811d021e197c0118541016e0b8405880b503e200a43a4867e8d57334c1e68cd48a8325c41c2802302ce043c32f8315055e0bcc0f585ef201a1aac2ed854103251aae15785ef185a2ed405880bf01020dba0b3c167063101960328cfd0ace338a34bca3908b224841d589028d0f3e741d9465f8046158a066c0cd0c27087c00ec01d0b830f6c1ea8eea803b0074779444398e231dc1e68c7281a731bc66c80d30885160e7648a0b1da5117667783cd19e1110e6428c9f19aa015466e44418d66335a203c24304220dfa1facce504da32f2011ca8700450e566728d170ace3432066c331071e18b403480cd01b2)) (q (ReplayFast.packedGroup 6 0x94c1a7836c81bf12f44c2409781be025c1a140df9e7233fc1eb8f3e8173186c35c409787ba0f3c680407d9cf20de4792405f9772017c79e83d31e71017e1e783d91e8d006602f807d0c9e0064181870100bd020e6e883231cb9006602f801916fe017c04186ad0496025c1a283190af20ff441180de812f046402f408380fa017c08c84bf0c5501f602f8ff700be006402f825f00be01f44b2870080fb025c02f802900fa02e460e8b7f001e0d9c0f38083022a08140a1809700be00a405c8083022a0e940f38c1d001e17340e984e1078a0d9c102835c8107017c16281e7012e00a403e80b9183a2dfc0078367040a020c0a1c249053a0d7430f86210ea611642d2857f12aa29e2041c16700be020c03e8097005202e45bf82c503ce3074007836702863d147878f3b0356159c2d787148287079c04b805f16fe0b1401480b9001e0eac2e681d302861f6c13241ab905e21a20b3c05f02ce0cc20a1c6ff0e461bf486783ab04ba207c132857d0285059e02f81e702ce003c1b381aa83cf2dfc00781e7074a0c120f3c00f00be2e845bf82c505f502e60f380b8812f2dfc1258096828709944728a52812f017c0078367012e00140a1809700be0cc606f870085b3175c2ea83a282870ecc09283450285037e2f28a88812f01f41d0809700be0e4c162800f05b2119c06f42d988ce01f41d0809700be0e4c162800f06ce0d4c0d5c1ab02c1090e5f985f881bf0d9c1a98f4d070e3d4a04bc55f11e9006606f801880fb025c03e408381060e6400c40a786ba1bac35e83c5091101f60078367014e001402f82430c0a01f4216887280fb017c38081190bca178c03e83a30031029e12181e900be020c00c83fd0b2a157c2f780a684bf2fcc5e642438486017c4048701023217942f1860b07660e8c03e84848487017c08c86f900be2cfc38085d9179a04640418019002a157c2ce80bd0146060a102c5e904bd058e1ad835913fd025e5bf824a80bf025c040805f004e0b6409781631f9617ec11c813e82c712fc10280970102017c4ac800f0486009c1818163090613e414f42d9812e25640078243818e1f52102c205012e020402f802712b20c0c00783fd0faa031c0b141478946051c7b483d31ebd081604b808100be00a47fa89590606003c1028bcd130a15842f7813709aa090c16c87d4828f0f641e78f74803b051c00e42d1826e2302102c09712b22f0a04bc09712ea081416843159a123d4c1ea8f4c860b2e845ff8a0685d7341c7a583d51ea10b4604b81e70802003c04b81e705d60d144ba85d9179a0c545bf830508ce0ecc1b3813705a10c5625f8400860b2e8417dc123140e0b862f483ab16f10b2674083791e5908162ef8f9c812f025c1028251897e2612102c0970e6e003c10284bf0802074c3fa825084cb1c34568425186ce09445d0825f0e8e187c1c484c90ea610e44018ba10b2a0d9c3ca8955131e22145af84b3073e3d5a128cc071f920d8c1d5851b1599081604b84bf07fd048e1ac8570812f025c09181e9979a15cc0f1c5d30c09048e1c781230492003c5d08809012e07a41ff859506ce08140f187f50592097c14e838908b210e440184b71eae3ff42748af8840b2e841b3831d062e041c08785e50bbe1764182833501e6097c14e874707120d7422c86d1087218842d2880315f212dc36b412390120e3c00780970bd21d047cd874708be07a41ff812303a6078c39382c9140e1ec418a41238bd21d047cd838908721d1c368845f063a041c09183ab091d07a61c782050492003c5d0809716fe1654257836704ca078c0f487f505920942132c38f040a09240078ba1012e2dfc2ca84af06ce0c7418b810f023a17942ef85d9060a0cd40798251853a1164128825f8bd6300c4b68ac884a3148c7fe4205801e17a43a08f9b071210e41c78b7f095e1c54091c81f0ffa122c4a640a78a423f441024097871e003c1b383b3012e074c3fa80a7130a0ffc233859506a6048c124825f053a0e2421c88030ada0b82091c5e90e8e117c1b187270a3a22c4585893d08322aa2053c00f02462e840538bcd0bb20c6409b85ef0ac20e3c1d9836704960992091c0a7179a176418c8137095e025c1c7800f179a17bc1a985e90e823e6c3a3845f0bb20c6408385d703a60ecc1b3825105a2202c091833085a3092c0b042518e4e0e2c2ae8314814f12bc04b87f503a60e3c007836708ce09445bf8595014e092414e825f0e8e1d043688f9b12de171c372425f8bd6196461742519742029e1b1851d1f921c541684097871e0ecc0078367063a0c5c08e85e50bbe0bec2ec80a701e62f34233809707fe16541a9825104920a7422c8eb91e9e3654788826d0d19094623385e904be09441db874707120d744ed845f0872188449e881f039a15f450c43b784be12dc128c5e9071210e41bd83f70e8e117c4208251076e363c5a38f3d04ae1034554425f9d76365c789825f1e7d025e18b85d9179a119c007831d071e0ecc1b3813716fe0d4c0b085e30bca07f44c98096876f22941288b47153d0b2619a82c9003e0f821c7c121063217647ff438b8bd2172c28d861f0cf61d4c18a4387879a3d0a1a9cba1140e292428d84df17060eac422835314810dbe7a78d0507aa3d2212fc26d04bd0d8e2f490b882c7058c37043439a0a0f447a4433585922dac015433189f2) (q (ReplayFast.packedGroup 6 0x2d1a050c47302a5019e2bf806680af03940d6404f823208340cd81b30c1e013c1558d04809f0834009819b0366183c7718057009e3c9c14c80d70b5a39f43b58859019a04843218e410fee061c05086270c5a18bc21d838d0c3a06c416784ed08a22cda050c06301aa228c01a8ebb1e7e0284286836e809f06cc0cd860f041a0c3c0098ee31cfa013c066860f041a365c32187f70116099c4038610809f42cc4508ebb04ce013c45141b380260aac1a48013041a0aac17a819b023206cc165831f19b6089474c90b3027e35c4321816f1c490aae106801305550d26732821f19690bd6771821f1a09066e7fa820d16f6066c10680130199066e0cd8610855704c4066428d8ba204fa0d3c2ab034d0836261820d008303dc00880410ad204f2107c8d7065623c2106c20d018e1ae2106c633027d004e10684c31372004c07b880e841b0dfc200837f0706083c159820d0c9a0d242fb85fb0bde100c7ab82f5051a24c2106c20f0c1e08341598bc6869322dc19588b8841b3efc10642278452290c1a4420f8706083c113822506fe3aba1c1cfbf16f9083e1c18fbf041a083c00980bd01ed0e0e67b8221198a0dfe7df864085870d9c8068fca856f0b0c1c182b685870b0c52742b792060dfc5278b7f056e25ac3328253157d0dfe48180190656272215bc3e7139217b419682b706fe2afa1f3c2c3001e293a1c1c00f065a2722161c32b065e272400c890284a72b0456282c304a625aa161c5e90586240c00c89c906ff077451342539582094c26f890284a716142f482530cad0bfe1c28381055e0bca17ac5850afe24b2173c3470e9d06b621584cf0d89036e0d680db0d050b5e2609046856f240c5bf8ac0851f0cac4664235a28a082617a82b71459080e2598b4482d317fc5c59000824b049424040678dd21d5c310855302d2019c1d741c989d612d44a841c388363eb422384670b0e0ecc1da8b210ce506e616b81c2834f0c0c2874199805e00dc63e415589d614bc5f141518406072408a40b58bd20bfa016c231154d009e4fd87e0802b0e040d287f305cd0036191823118dd002e00a80290aae00340058027032620ea013c14f0bfa176c2e985ff002a009c01483e71fa20d8411a8199005a16fc2d988ad037215640a285370706281a005c5fd0c0626e41a48209028a001406382bb17d206e42e2846109ee002a006c0150aae17f42ff8027005200344dc8349028a00141bf81511fa20d8430782210332052c563828f0169003600a85570bfa009c014855b032600347e88361046a05540cc83cf01d611bc25f81a68ab700542ab814f0ab6054410d883b0372053c2fe85db0ba60f9c7e882350ab214dc5e4455b92e20c7c0a245578bfe029407b80e9202208021e0c4ab0642442a0f3c5851f360f042e3831f03cd150625f887b0a8217ea16ac1a505a915262f584408a8317bc2b1453b897e19ba160c9870582247a29ac32b119d14b60fd80090b890986025826083eb07040fa80190be5110e2218b5489f721c427d4521818e1482291c81909f5148605d82f68a3b006415981150572198a287c115055e198a163c2c711dd0fd605e846887c717a41fa4039947600e41ea83db1eb90cce2758332872b13ac22c839486670ccc1f186a68a171e4c1bd450984963de222dc4b50905113e1368f0a886f12dc2758793086e2ca43ac86db098a116c2278be322161b3c37b85930e3e14240848b2489e713ac1ca44f18bd617b44e843958a0e1c2c5aa41cb83960884113839489c317b446a44cd899a08941108cf88713115458442ff8bd617b44e5424d88e612cc33d42458bd21d020e6c24d05fe17a40e6824507111106258844086230eb418843e5896e0f920edc1db13f90e2e27585b1048a16aa1a9c58506a61c942d382210715137e2c284df10550f961d58af508b21ad451b83e489bf0d4c1108bf889ab1c8c5c643c989d60f221d8c9d513fa2722163c3ab11cd07661d882c703b224ea053c5e90756029a266ceb1044e331a251c3ab136912461d58444891f2c6c38986a688bf19a45a343118bd23f243a3831108be1b4424744778a3611da244c47309661642242c4590b61120e22c88dc88ef07741b1447188b21172236c5e908bb16144134445896e3122207cb470dfa1bfc7cd87230b0a103a221d0bb168d11062758bf5177510de25b841988e61cba207c9830b8d103622c84eb1439102e2f484cc880f1d047cd833287fb12f41ff43f584ae3f245bc854703ba265a1f4c1dd07bf17a423b43d982362ab43c643d38dfe103c3618b4a87730eac5a343b7900a151a1d1c31109210e7e0678600822f02740bf82dd022e195a0b3c57f0dd20ebc0b3875287272e9c34a430b806a1a8208bc6471459026e08b809a859b0c2c166438b84361c621c4c5e903ba3e821c3c51b10a10d9605c851286a7146c22f84c9172e1c9a1a7c51d0afe20e21a5c51b17610d16074846a858b146c16240fb82fe060c07d87c286872d1c45a8940867311cc1a543358a260df40d284fa8663040c0a04305817611b217cc10f023a00aa024c04905f10bee00c863e858b07fc20587e6853b07641b142658a3a147c494425f803208343208a4283971a3c0e5845c84bb163439c425386a20da2124cba306ca0ac2102c3c10e81079e28d853a82cf113419c406780ce169a0a1c661022b) (ReplayFast.packedGroup 6 0x86610686e70da21ef423a83f10f8d083603b807b0c923e443ff420383aa208440a804100ee01ec10c86e70da212f415b869b106d075600780010d5906ae32d883682cf01ec03a80790ca21a44349412986061472050c51b0141040e2ff8866810f146c14e406784ba0752020c0670bf6021c00780410206275c2b088cf0cca044649c820d0a8d040e043800f0082019c1ef823f01db0ccc2a34087801e01040768067010e401c20589d6810f03b40338585008210340b3824504aa06ac2728b550eaa13142648087040614fc46640ed801e01044fa854701da019c2478333047e06ac4e840ed8082003c4ee404181da04a420d8111025203b4020806704ca106c0818ab315d20eac28d82fd0bda2b8c1a484b707d22b6c427897f10f22a4a081c265025203b47df8103066a12cc25a82530223021c1224103825203b413285fb02222b2c0338fbf0662094c08182448223019c07681290bf60efc17e8265008210a40888279061e371c1b4866f048a09545808363047608e4037837d132a0b5442d43699096213421b8b08861f3efc125411182223efc1258f5a84cb044437d41298bf604a42fb85d702220f7c2b08067065a1de43ba89111242125421b845082530cb42fb85fb0082019c2b083df0bae0444094890f124a123c24a82b6825315841f48665117a0ccc46241118222111c2fd411184ca03b4187806700823efc7da8ae9077e044419a8dc702522c241998b12825319bc0d58128866b2ba425a84b3161206ac565426580ce146c1d2849881db019c2c285ed01d9044608883b4848b02e412a40ed86d2187c41e409f83ce091204ac0ed013e0f741eb8eea810f040c2fd40679f7e01041e4809500ce2614043826506690ce61a883b8866b2c044cc42659f7e0f2404a833500ce2614020808704ca17b422c83b1160225ea132c5ed15be2c144c5865706a20dec5d983f915e61a6c35d82b6810f021c1f48b04810f17b41f48ae508b62c42033c3c900823efc03383e9065a24a2033c095079217b47df83391246244c62283390bee3efc04a89231186244c33280a709d617641b888e3125a0994033873b010d0ce619683c8866b17ec230833506de04fa19ac5fb08c20502033c0a7125a019c4944095812a0f7c0d5c4630bee175c24a866f0bf6222c09f83450386109c0228b1f08fe0cd204acfbf035602541ef8ace812b06ac1e48fbf012a19945808338812b02541efc5fb0ac20d2a04ac1ab1f7e2bb44cc84731f7e0f2458a809516210ce6196892e835706ac1e28b91079106ae0d585f70bb221f41f541ab8b420f2402085f71f7e06ac2f683df0672307c1f1831115510f8e595857f10d6284a1efca3515b22c3a19cc30f07c60f7c1f482450a4a25ec19c894a835717b450c835b03560da21e4c00f0791118e2fb85d712be18440d1825487933efc2318fbf001e27c400784810bd20f2411f448189023efc4ec8b9b155d12067df8481001e2762240c00f00821204396823e89033efc231c7b307d509567df85fb0a2e0e1412a881288c301141c24331881a0ccc56840418082041c1984451856e0ccc48444478ac20102198c3310bf501061c08813070a039c020443b8f261d64803910a88370cb405344038bd21382200cde10a6e381200fc12f004a007c008879887cf17a462243b9896a12121d8c4b511b904965b781248223009400f811102990e0e22c8af5147d029e1d880a711b60d2c49385ed0792245a08dc383020e029c46d834b124e212408d838112160d443a843838a9e0e0a1d8c0a71092236a1c1c90b122e0d2c05388db0bda142c49340a7814e041c090890b0696249c25b88fd1255029e1a58927063a0c640e985d91ffe242c25b80a712550dfe0be81830e7e2cba0b4c5fd02d10dbe07c89de83e7186482c81f286c7011c231434f8bba17821a5c4bf0a32144c05c8fb3093600441dd434988ea211c4794017802e185217acd09043e3b9a11fc23f02ce27bc33282f482cf151c4f48167069e26ea0b3c2f50aee2c7c0d8835b02cd08fe11f89eb040a0ffc25784bd044a27a2155c4db0a8d08fe15589ef13562d6c4f4851b0b0a1d4c3aa87570dfe132411f42ab8556264417a42ab86920aac15b89ab06b20bd42ba83670696234c2e1857b16b21d4c36789e90d3627521a5c531042607fc5508ee685570aac1a4c56104090aae4ea83bf05ea15d4298824b01be0aac46942f593d2075c4f782f513d627541df8349097a2d7461983a50d7606fa1a4c77d056d075e17a89eb13d2146c24c83630756075c06f82b685eb2dfc2f789e903ae3ffc1d842cf8afe151a112c715056d08363f3871312f1081643a8bfd11a5076e2f6837a836717447e541b1836608340ed81b10bde17ec1028fc08367089400c81b285572a8458b4205946200644cf85ed0ac228bc5198a1f040a0d2a106c20d133e0aac0d9c1b311c1083610682ab8ac20aac0d885fa85570064112c99f0656280a0edc1b10bed06ce007832f140506c650f84bd03660adc0d881db14621b4c1e283b9145d06ce50f84bd056e003c4cf8fe71462089436681b2844b287c15b847310a2146c517420d865a23820edc2b703671a6c51741b1801e267c15b81b10abe23820d8c1db145d06b67458e8707a232da0aac57f02a9066e2f7855f12ed054e2c2834b17a6169206acc390e26))))) (q (q (q (ReplayFast.packedGroup 6 0x19c3d180010f1201d403c80310ca9019e00d81d500021e2403b807500f2019c32a865301ea433c34f87b901223f2a033c00703aa006c03b807500e61f74377806680e7075400d800700ee01d403c8177020e3fd43dc8073067610e43ad910b0fad006e00d800106561e0c00c832f0ec9006e00d801906561ed200dc007065e006c0d4834b0ee5006e003807700ea05d403a80790caa03d400d809183a609d200dc32f00f2194c8678f950ed20cac7e58766800f075400387610036001c0ea832b0ec101ee00381d500ee01d43b087a30cda1f4a033c1c50631006e3af8019065e1d72000c007015a006c033807b0c0a000400c832f0efd01ee03d80790405019e00380ad00ce2d3442a4067800e02b45a6807b00f2149c426401b8036001c05681d50fca1f443338b4d0fd5006e00380ad1f39001e0ea80670036012c003403181ea1f7a003c00700f60d9c018809106b230ac03d80790f8e134c3e54091800e00c41b3807b06aa30ac03b807901c900c603b87b90fba1a7c21c875b11b21f5a003c077000e139401887b90d3e449c08f4031800e139403b80790062006430482188063001c272807700f20cac30487a0800f01e4003803101221ee41b383591e290246018800700f20d9c1ad8f148063006c03b80790062104c04887890f0a1abc35183ed01263fa43cf409380f601e4349879a812300c4209807300ea01e404887b91fd21f3c13986791f361ba43e5409180e601dc03c833f0d460fb404881ab107d02460038031082601cc03a80791fd20d9c6bb86d51cd6140c788407386b219aa018c03100e601dc03c84eb0f7e15143eb40318a62192c003809900620d9c30380791cd6300c0498f110a06055a018c07500f2273c29b8d690c0e44946bb40078132006c03a91070122001c5d28261045e031c0ad84d901e617bc097864b082600c411c80af0c0e35ac29b8d90815f36646d58d45094e058a018c01b220e00c43024099803602bc003801b015e024403b82630052073c33f84130c9602cc0ae81f700ee390c03984eb013105760fb809100ee057429b86071c4105760fb80770c0e38f2059ce551c4e14dc72540af80ee01e471a80af0165055e03b80790fba06c4072c6250d5d02ce03c80771c6e181c1b38e2a815f01dc03c8e350af606dc03b80791c2a01cc2818e330127107c072846880e701dc03d80790fba06c441f86af104a15ba00dc01b016621fc03a807b00f235f40398093174a364a049c07b016601d400d8093015e36ca049c01b00ea01ec059807310fe15446c98093061235040ab8daf0132129c6d1824b00ea01ec2a683271ad902be0ab80ae8167055c03980930036057405981b700ea01e45ab85511aee05a430a823482d301e403a81b7061234fc6c18fd3139e129c04c40b380e60d9c00d81570165057603980931726057433a822f02ae006c03b8075176d057603980931715055e04984f480e73154039809317d102ce03a80791b0e360c3038d7680e7006c03a807b10fe01e46be83471b26055c049807309ee02cc6d782a71b1635641bb87d909d21f72059c07500f601e46be83bd09ee36cc057c6071b5d024e2fe8f9d012502663eb83550f7d024e2fe8b4d003605fc0ae8214803702cc0578b4d0036024c04e80991042088c277881482cf0cac11f409980f605a43f682410ff1024e03b807b10861fac419867d09d21e4200dc0b3013a085412981670fd61fec2298359013a094c049809900ee01e47198e3f056a067c00d81a50a55059e04c809d00ee01ec03c8167048a095422c8e4d1c6638fc15a856b0491095604e825508ae0d543dd425580ee01e4719827b06e638e2129c6d5060a20b2122c07700f21f443dc865d0d82433c88141678036139412287d102ce1f92122c07b00f2091410187f8848b19743c586c0844701dc3f8883f10860fbc410416980f601d432881670d821b8c40e415d82ba05a210ac07b00f21f7441f884304071a4c1f68757091505a60b48453033f01dc03d807500f2067c3f587cf0d5e10541fb86a4833f01dc03d807500f2194436090cf02ce1f2c35787e482d301dc03d80790fa21fec3fc869304821c743f6843902ba1abc3dd40b382f205a4302828b063a0002033c1d500ee01ec03c806702d21814059828b0506067c718817902d2080a0cfc169169a2b1c06140b382d23e7405981b7175e09145f48bae816712fc289807500f6094c43f81690c0a0a046b1827d1b16099c39e8d9310fe067c03a807b09fa05ac10a8d6d1ab2146405987a7044603a463a421589fa05ac03d8075042a02cc6ac425382fe05a47ce825302ba2fa2101c31d0405094e117824589ae1c0a11ccd731b7214dc6d4422f97160e4a0b4c07b00ea01e42fe80af045e2d5c0b48b60845f02bc30c85fd013a08bc1738be9000908be057902b00f601e45c78c0b0a522704607406780f601d403c8067015e441c5ab8c0b209a270428a40678c0a08e403384bf030610ac28c4067897e080c31483b304a600fc122822f00ce14645cf871a84a708e40c142459576146211cc119040508663dc832f0ed107560ea820d897e01020b4cba702d102b605680ae8407000430241d583aa080c007820d008212f4400843b1021083602084bd00020834376843904720d0458f82188473083437386d10f521e9423d83f10f59) (ReplayFast.packedGroup 6 0x2541098027003612f47e0401b812a0e04197801b14f6295c53184891501006e1c08095042615040138563065e006c15b84591f7e12bc525815514a9006e1c080950426150400d832f00f201ec06684b314b501ee53784af044901e61c0832f07ca116425b8a5d02aa29e2032c095065e0cb44d989a5135a0f9411f4037804e02541098562803700dc00780370192032c03c8213004e02542b185410bde17dc09a81330e7e04bc7fa8319077605f405f85e505b60ac4197807b019e17bc04a8213025e031c29089431362006c03240cf94e6282419e8888819707ac3e240c9819204cc013809504263f02064c213006e0254178831d0d0a0e3c03c80cb028212fc097805117aa3f1406440cb842600dc4f9831c806f032c2ec812b004e0254197832d180200da065c381012d02be7a7831f1dfd025e04a832d10f608fc19789b3135a0f947ff89a480f304ac197832d01fe03e403c831b015e032c1c0899b134e21ec7ff835b012e08fa065c32d004e02541978036815f03f4166407981f203fc00880250426185a01bc5f10bde01044d989af133607fc4be830106b61192013c095006e086c10b831f004e01e405782f500123caa057c095006e085c18f802700f20c8c10d8213015e1edc6f781310196229c0f640cb815e00dc10d83230ad237ba057c095006e009c191821f04260abc3b780d105e62efc06580e3192e31ec3088037043e32dc197832d18fa06640b980af1952061c0f840af806e087c191873f192d01e6109898d18423af41579002804f00dc191831f042e02541098027131a308475e8dd7055e2d4409a8040804f00dc191831f03fe0cbc1968079004e26bc3988fc3134e08fc25e809781c22692013c079006e0c8c10d8213004e03b44fb87b7026237ba013c037063e009c17a8131063204d42ec85f880f3003c1c2828701e900de01b838100f100de03c803700c61edc4418095065e0cb410982af1cce033c0578f0301d60bcc13380d5050a35d4017809681ab00dc03187b700f217d419680cf015e3c0c07585d9011a21f417440af815e399a067c731001e08fa057c4fd0a063fbc7834097830a06745b6816f1c5101e601b80630f6e025410985210c6a00dc031802704261edc04a852105e201e4441832f065a1cc404b89a709f208fc2758f06806f0cbc1968cdf006e02bc39889a7047e13ac78384f51fde009c09881351e0a1adc25889a4815f00dc66f8213015e1cfc01b8cdf1c52033c0988e671fea370c1b3816d1dce0b2c09a8242819f00dc66f8213015f009c1b384c3036500de66f832f065a084c0528d75008204d409b8de71cce370c0c480ef019e05cc01b810a812f07940f5858f07c10256057800f015e03542ec80950bf62d4c7f48095015e0e3c072809704be1eda04bc0af04262df4610809701db0d9c26181a6812f084c5be80af01e60bd40b18a0701da048a04ac213069603542f880af0426176418c804f071e3fa4197825f062e02542e88131098605641258543186a128452584b714b5025605780d50bb20c5c7f4825f0be2084c2e9838f101e092c04a8b4d00a1025604a831f012d03961978fe914ee035452e80af071e29442ec82130966047c25f80e4823f0cbc52e811f14dd03567f4832f10f6035452e8a6f14ee047e1998a7881ab17dc25780af071e21ec7f4832f01aa29c452f8a5309d61e4c239869b0eb21b345ec860c81ab02bc1c7832f023e292c1d58a610b16035208fc5f7095e21ec057838f01da0adc62683bf09d61c3c1e583fb0eae112425640ed989a285c34d40af865a0cbc05789ad0bd23fa44d789a703fe146c1df8c4d058a1c2438889330d9e188c2ba869b134a12f458f824b06ce266c180835b12ce0ca424f8f48815f0cb47f48041016612fc05a823f0cca03b4057835d078a0d0a057c32d015e3fa40598041097e08fc07685fd0c2a04361d484a281db27c407689d681eb1ab405740f39f9606d433140e5809e0c62059c4bd008102be02084bf097a12bc03d832d047e02bc05989d7138a30642a340b39fd20cb411f84e708f60cb407280b313e207fc1df8ffb0dbe0f2c29e851f0a8d03964e589cd189a06047fd40af897e0cb411f84bd095e01ec05684e7015e27444e584590a0e16ac37a82210dfe1f6c2a340af897a0cb425f823f015a01ec273847b095e02bc4fa80b387e21b347cd86d9078102be273847b08b2141c37b84c509560c841dc40ad93ba275c1f289c481332f3c22a810d0da501ee196809913c2003c03d4099865a01ec0078041097a12fc0df89d3138e08fc13883ab13ce11142084091800210da03dc32f00f629b41098a670a820d4c5328a6907ca17bc7ff8a4c80f70cbc048832d1352137403d4091865e024443d8fff149a299403d8a6d07ca299a03dc32f10f63ffc5268a651fd201ec049ca6709222962048c32f14ce17bc03d851b0bb2074c197832d14b226a462687090dfe138c18c83ab0242293203dc32f14d101e605b80c105ed01de1608a6c80eb2784196891a80e723e41d6890080cf2fdc5f28952806309ac1378ea080370e641d08558800f0a040fa40018036075400380010ed5001e033801b03aa0cb43d1400180ce006c000807b03aa01dc06f83fd0fd6104c2c280070fb20aa43eb40078036019c000807b097a001c03b80750dde1ada000c1d50036)) (q (ReplayFast.packedGroup 6 0x19c03c809f14b9019e00d8b7f11d1015e00d88e901be014c52e874314c1008e3548f9d0fc619c200ec01b0c1d005e00e801714ce008c22680c314ca11645368453148a15cc58f8a0107ce2962011c01d002e299c0118a6d002e0074075801d002e094406f8a6514b206440294023803a005c5338a59004629a402b801d002e157c1fe873100a606445324057802e00740754023803a005c0a98a58803b0074033802300ae2bf455b809915a9015e011801b0cee246a011c0670036008c00e80570cee2464229807680af015c00e84090046119c1d483b300ea01045ba83851ece0afc44d83830b5101de00d89010322243203ac057003a0ea400d8023056e246457b8b7f01320fcc03c405780460074229845515ed008e29d8090803b024429d806700ee01d4042801d01220e041bf80fb085e05e4338401d8122015c2fa8c4b16fe003c0208381070a045c07d824b046208ec1e18133004611bc00e402380461f240c9830c80af2dfc02085f103c60e0404d80fb011a092c02b842d05a212ea042c067008212bc5418715152d01d60078067016a01dc02080910cee19940f78075048e0764042837f0c2a04dc0a54085941e311454a407780ce024462a8a95150601dc54b83ab151611147f48a9880ef024462a8a9d0122315454a8a8b00e70ce41c040678aaa024200bc01700ee005c19589e0802f17a41958359002e42b42728703037d005e00d8371012a0d9c00b80730032019c178808506b2024417d80d4812b3fdc048408580e617a41958091010a025449d854710a6267204ac5e900e602440428019003622fc46f8853123901ce03980190656005c4f383590bd20aaa039c073002e024400d811a80e701cc04880a1018a23e404a8a9a81430cac06d40738036102419588d1015202441d2812500e5005e00b80a1169902a660d84988143005c1b880910bfe040c05085c305be08245f440a186e2005c0648b4c802f17a419580910142006c2aa890d002e110448040178122234448c8017097e04ea050c32b0032094406f81d701fe271a049c60b0bca02a427d87028123024c048887b097e17bc050898501ea0394536809f14d103960728093014212fc4c28731065603ca07ac09101ca03d44f040f393ce157c4f080f913c5024e07980e501fa024c4e380df01b5024e07280fd047e024c07fc54913a503f61958093812203cc07289a90126037c19688ea81270244029809101e63fa4534809314c903ce04880e501e6059c53240f381e60286050832b012203aa079c09101ca03cc4d489e706b20ee44e940f98bd21342079c09101e603d61958a6681e70cac0488a6d17220f142f6837b07f2024452c873314d20ff44d180528143039406d4091808212fc07280b3014202444e389d301e6279c22c819113c103ce4e38fe913c212444f14091814202440798ad50f26076a079c0b3156d02462f680a10166024455580f308b62af2079cfe9157211dc3328968812302841d5801b01de1d8c449886101222dfc44f40ef808212bc08486ea814302cc072823f113a0adc56985ed05fa042400d891916fe2bcc57883ab014103ae00d88ea81cb006407280eb0966006c48640eb871e03ba072c38f003203ac38a807780320392033c06700ed03be00c80eb80362402072c01b12350256245857f0129036e00d88d081ab0ecc2cb8f2281a7006c05340d1834a0db2067c58b22290336587857f1621032e4078b7a8193040c0058bca817f01ec11f40b18802384a00ac015070901f603e837306ea39c2056c4b50b6102563ab862104ed01e603c809514be006419589d8812b02b44ec80b112f602fc44c8ae507d2042404a40bf95ca02b44ec80bf151e15541888aae817f02b44ec80b112f6083462a8aeb039a288a058c01b1602244a056c01900f102560598aae80f3006c489405394a2014c00d88e7003210d452b807914a60ffc25784bf1496120c15b407980a6295c00d88e70032269428d85850b92102c41c81dd0246290461d894e80cb187c202405380a60adc7f48a5314960ccc52a40538036094447340378c720802000c00101b5009e00080528037009c0078037004e006c1098043906a2a3201bc01b004e097c10380c7017a03042f782130586025443d846f006e0c6418b810f05f2010c0058397073a04bc0324037804e0c1c2ef80950036097c2f7887b017a11bc1c78207018e084c16185f50a9604bc01b80270036084c0658f9d16760ecc0324037818e006c013825f0bde21ec27c8307025e17dc25785f50a96179404a838f017a11bc103821305660b0c331803700f20c742e68107023a1bc409b81cb099a0e941b086eb049e16a203cc01b0426010c028806582c20c840694037804e006c1098226804f0cb401b823f004e006c1978213016612f400984b5134d009e013832d012a01944e88041097e27744fa823f08e630442a3406584260d2c04a8027065a08fc22c8041095e0e2c0564027804e0cb404a832f00f1009e2f7887b00c9006e01380b3003600de109834a80370cb401b801b06a202542a3823f0162277456b83ae8163442c1dc875309e2187a04bc569027101ee22c8292806f003c013c01b012a25c401b802700360dac1b38fcb1fea013408780b1060617fc2f78828804f025401382130ac617bc04b4079936626bc1a989ac8037) (ReplayFast.packedGroup 6 0x1347f489f5006e0104257800713ae083411f805588b205542a3404f8036233a026c037000e02cc4e58037000e275c4f8804f0bd6001c27584070a8d00de01b8677000e083411f80371fd201341d58573008212bc58f80551f3a151c60a80c880ab0eac02084af000e01545a086d3078a0174275805880bb0eac45a811d118d016602084af000e2cc44a04055919e044403c404d806e15cc003804d009f083411f404d8166001c4e285e9008212bc7f489cd0cca24dc04388cd0ac2019201bc007041a08fc01b8043000e02cc03989c48087116402084af07561ac426a4037800e02cc02084af13ba274423983ab0112151a012cc4913f1000e58f8605102e010c0648bcb000500867b084c71c89007e075806107b603f200ec05d19b1005e22c80aa801f323c1908d00800f001c007812b00320084085801f002e2f5430a880a802f009400b8021003a092c00c83150ac615d4007810b0c090096010801d002e007c1258019062a013401281a3018e0e3c007801b100e015400c8563006e165a012c38f009a00940a6812e804b0064007802102160e3c0128615076500de2b9859f0b89009600b8fb500420074095801917aa158c18a4017806e013439f800f0036007409580191fd2008400f81a317aa148402780550722005c01282ea80ab003c00d801d0256006473b80671e7a3d0428188ec809f013400f81a31fd200dc1c7873f001e04ac00c852100360b1c2cc8025002f005c4a1834e803f007c0264037809a013c18e8611018e00da027c019009a20d4063801e809b006400d804d00420acc331804f003a04ac09c8caf023200dc6e880c7052a048415682bb0de239fc7378e81031e385c06b844b00aa009c73c8035072239da028c90f049a0ada026c04d009f013c2578021027d013e095801900360e3c007801d004204e40838119009e243c11e82b6809f00640278707024e015a027c05303522172026c01d0105010e0ce808c806f00640214007801e001c1b34025803213bc274890e8043006401080e90049008600c80a510e6006401080258ba20b8c07b4021803200841a58158804300841c78019001e145c0128037056e006c02784b3121d00de007800706ce00640914025804201ac05d80b7027a04bc012879880430064052800f006e02ec05e8b67071e17c409b84bf02b2008418c84bf026e006409a838f014a003c00383670bca18ec591801d02e2150c61f801b10be217443184a701c10076003800f00320072010c159003204d42f880a5001e00dc05d820b03fa30b41c885e50c76033c218800f000e0d9c00c854300b2131c00d860f0b2e38ea003c019060600840508007062e3fd402680a50ba20e3c087813701d2051c5b98b2101fe0142026c04d1fea00842fd8133011d013600380a1004217fc07285f5083a0b643988303062e3fd402680210102003c00c83e104b207040a18663017a0af4054809481cb001c065c427163d001e00380211fea032c04781370bf5032e7fa81330195023e0508021001e04a404781e10646382c1ea8e10811f00840078129011d001e010873106060c5c7fa804d0bfe003c1fa8115000e1812050c303014217bc12540a18bfe30b2010c303001e006418b80210276050407280a10285050601085f682770084065cff502621cfc065412b80320d2a072c0bd051902861818021062e00647e08575014214b409f40a18bde0c92010c5ff06060c5c7fa85f10256003c094887b097a04dc099813b0282008447b83d501420c8c6168dfe814330b47754021801e04a42ff8303062e3fd42f8812b026621ec25e813b004205146ed8e5f1dd60c8476e80a11fde3b3c778837901c905162ff800f06460c7c6f8858d01290506646832319a504ee7fa8133026e17c418183170036003c09485ff003204ec0a283230642052c1e88cad19a202840a08cce829717c47fa81370266003c2ff8303025204ec0a28323062e006c00c814b014230b476881411cc1052e0108c34828b0c0c18b800f025217fc0a2803507a2052c6168c3482970c0c18b800f025217fc0508c2d1ba637b47028ddd05320a6c2d08094828b006c00780191902321418f8c8b014232240a0c379058d04ee2f883cd07b604ec6168c8e827717c41918c2d19a904ae249878e824b01f41e785ac8247007427f4121818e13e208fc4eb078103ce55a80f2823b17ac622411b9fe62d0208bcb410d963e32085c5ff003641143078144820713bc03c40ff8aee10ca07ece531f12131c7c040fb91aa0cac47740f59d1e3a342638e1881e72fac28940ed870a1814071828905fd03ae69b81df195103962538056812b130c2374085812a021200bc2b1002d036e151801681ab0a8400b40cf849e005a066c15f002d03262fe8016809f006402740c5838e0542049c88d0125028600c80ec806302840188d7b04d23622018c031089d02d603c88bd122211dc46740a985de1a22050cea11ac209ac755409d86b216c204cc0cf0199025623e801681231b7444840378bfe00da042c29f002d01de4e58019120900161c280770bfa005c042809d012202540028be90005025603b8b030109024616985ff22120e02042c6030bfe0a4430c817e80ef177c5808701070a0a140f9817e800b17f42ff8be9102e001203acca1098e3432033cf2306f239da02bc05714c6))) (q (q (ReplayFast.packedGroup 6 0xeac5a086d30d9a0f1c7c68003002a29c200ccfb50735005e00b8019097214cc00f80210006007200fc0230042007c0694023809e008600180190336008402b89dd00f203e44eb4021800600640cd84b9004226cc4d789ad0b0a0efc28d853918661324272872517321442010c0190336007c4fc89f5077e146c1db870516b1007e16780170032007c26582a90ea61d5c0a487870c4226845ed8c3b127d007e25c887b0bae125401084e5003d008625c85110386021200fc4b91fb6113428c4019847e006401084b501be007c0e486f31f36008c5f1401f8006007a010c0df13ba2b5c1fe89d708da01e200cc04f003208fc27584b5020a0082011c23f09d6151c2bf87450bd227d2010c003047e007e25a8055136500667f480030032007600d88c8803308fc02781c90de63e6c5f185470b16006c46b40178032005c00e801f136e01e45e089d6803f08fc00f84530036232a00fc23f0762006c201401d8696005e00b84b90032094443d85d7092a257c1d286c9003a113443684e5003e00844de84431385008622a8bc113e9007e4df845513f100760018019003e00744d789f106b217a48568bb309ca021200ec00317fe26b400e89f4802f006425e8985017e119c11f8017003f000c02b89dd00f200761ac8c4280330ff47f485ef097a21ec11f8467017e013c00bc4b518b62372008c0090022006c00388cc8023001400c8251097e0ffc006c00300a60cac4e889cd13960efc5ad851b1861002e19580768013000c1958052800b000c029800708f1000e00e8009002200141d580210006002c02084af115e2ba400b869c800b002400f80b3000a0074580800d0046002a008c00516020074059800d001600440108023959e25cc23b8aca8043002400fc00d001617b422c801f00e6002200fc45d00f10046004801100160104257801f05fa0c4a00fc01d016600340018041095e0084459801f012100860068003008212bc22c8043115613cc44b401180120014580800d0006002c02084af000e004485283a3003f1b4c36683c50db210645a38896802303bc0054009800a083410980b3056e002402084af0021007633b8004802f11cc00a86cc8023093437583ab15b90016006800b0bda083400d8005121e01e40088471014d004600d8005001a001c33280b4800b006c059800d001601042578011000a241c1ca80a70cca241423b88ba800b004400d8003000a1b342398011008212bc00ac6d91f36047a008c01b01660834006800b008212bc4918009056e11cc24686cd070e2482002c00b008212bc002400d96fe3fa40698b7f001617b4059801b001a004422c8043076223fa008c01b00122dfc059820d00a100360058b7f0006006c43280b3120a0424126891080130834001800b01660dc415b810903f100165a0869d07562192001c003003e08342338005070a007c024820d0012000c00d800d014e005c2808041000e04cc0f78229003605ac133801d011635bc1918d42801b0e140028009003e0124003801b02d602cc020837116fe0b7411b8015078604cc125803d035a0b946968011001a3692008c3d51b6e0036017802c800b000c006838505ba00140768041001a00440c181330006007c29d838505ba05ac00d80b30766119c1b8802080230e1400682dd0049003600f8381070a0abc020800d007e039c09b817b17da01fa006c00307020e1400f8011041a003444a82af05e602cc1d9816b06e2404402d8569003600860538597002e0082006c003003e08342338381070a004405983b3002a08345bf8213057e05ac00585ed00820dc41e18133004600340148035005a356c7478e5b011607743638194805b04b4350818d1c1d00a66958c771986324c659818d00762db41368ceb03760c8c66c400d86e20f6c014821d18f6003463540298c6e0e34014802d196d00a60d7903b03123252011c00b06e200840118c71197a344c658803b031a140c5b6839f03ba0e22011c023006600bc6af402381b20f54034862d071a008c1258e8280471a8457f8e028043343c7428e010ee23afa008c0e3014600440238096803f008c00a8381006e06740bf8039008212ec09b820d00062f545bf838501660084118821100522dcc16b801e80730324302842501b500860208381006e12ec09b819d02fe008c5bf824b041a000c5ea80150042108c21280390c0a040c0cb814f0a6e0592010c041070200dc25d8137033a05fc0118b7f0496000c4a181a1041a2f5400a8213070a05ac1b881930c0a10b401c8103009602c400e80f506160082025c04b00ea17041ea83231bfd012e1ed83cd1a32131c651402380460e14001876f006f083462a808c800700dc0f486150702026c0018384806f08341c08665070a0bb41578a3d00964422012c041014a04dc0c1400b800e02cc106823f009a19dc00589c513ba010c4eb400b800e083411f8037009a19dc03d8b7f01660104257800b004a26d408b89be804b001c106823f001601345bf80b3008212bc02c802513a101661068007047e114c003820d047e002c0268b7f0166010425784eb09e6141c08d89cc809b006c00580b3006e010425780071196233c46688d516821b4c1e2804d1fd22e7446b404d8166001c466820d047e010c053400b806e001c059810d0455000e301800b2012000a01bc037000e) (ReplayFast.packedGroup 6 0x36011800d077e092c02684b509d6004c02f8f49063e3bd2006c01b00a5001600c803c8007006c02a4001800200444c28017001a0004001800f07fe00142438040801b00040078a1d000b13942894003803e0004008801d008e17ec0fd898500a2144c0018ac70bee175c01b846b0196125461d83ff05aa17640d28015009613940078007000a01c4006885b08e6287443786451281000e4c2801d008e000400880510bee175c01b846b01e6032c2898003057203040d283ff0baa092c2fd82d901aa033400f81fb03a201b4015401f901e00760008011003a03a41ff824b003e01f42d6800f130a00a4272846f10f6175c0188495092e04c4019803b094a287403c403b97020dcc6e740338b2a092c03e82c9013201842528b811ba100c64c283ff003e16b40038070805326141ff824b003e01f42d68125005200c425284a117023752018c00700c900a64c280010022144c5ea83ff000e040402b8064803f007411d85fa803b0004008898506ca2f5435c400f87fe2614003800f003a17ec02c801f00ba00a42d6823b06c900a6003898507fe00742fd8059003e017443d85d9001e00040088037008e203c235806d047607ec61d851305aa069400a8bf110b60cac4a2401f930a007443d85d30bae00040088957092a02e450a8344803b26140008011002f2f5419b86b8801f261400383ff00020044019800f002e2f54028801f0496016427c83bf09d63d2a007c033000e26141ff801f0bf6092c02c83bf0a2602e400e8063006e3d24007805d034630f200ec3ff130a007c0038059077e0004008824b0bf600cc014803501720d14037806d03f608ec61d811317e2007401881dd05aa3ad2019c007130a0ffc00f80350a3617a401482fd00020044027831f006621ec02c85d7077e14f4384917108e600f428983d301720d1461d801c806726141ff801f000200440038bd5002e092c02c84f9096a01d2000c44d07fe261400380010a3200cc01d823f00ce0cac034403b8066113422c8059077e12d4275804500be00ec1ba8035063e0c8428d853d030212b202fcfef0a1101161258e888077092c02f4001889a0ffc4c280070a32000403b803380e60cac013c01f08b2010a000c007130a113428c83ff074a01ac7da82131d12037400080451e92062c01d81b91a3a02e411b82311ef23b0c77a843d00660a940134045842626141ff83a5089a14647da800700d63a24000880f007701147bd40019e6a0de40008f7d00763de42818043005e005c5a381e70df900ee090859c80033cd4226843f0b46005c01d850300023de47f78f4880d701ac032400f986a08cc0074077879a0efc0324075877e13ac7bc4073847e11644fc407180ba0016032805b07560012035c4b5047e019c195804300d3027c01740678656005a032c03f00f20164207805a80c301e422683a507e50176259800c80b700fc19589d680b300fc19589dc80af12cc25a82b68047008c01f4039807a0eac1d380388007000c0684055800603ea029c003041d01460018094809f000c13f404d80060812009c0030025012e001863c8093000c5d040478006130a021c00314e101060018a7c807f000c02b403d8006014a01dc0030fd100e60018a46806f000c1b34035800629ea017c00314dd00b600189ae8053000c4d94025800626b2010c00314ed007e0018a7e803b000c4ad4017800629d200ac0030a460d9a008c007002a0074195801706b2007c008823e803f27142e785b0802f00541958017000e0ff41ac802100f2007c04980ad047d008600a832b000e0084061823e804300541ac80070656005c06f83fd097a00842d88f4f13ba16042c28f86804312d462189dc802f0054003801b003a0064010832b002d008e00d8534804312f41ec4017802e215a00fc01710ed007600180150036001c195801d06b2233c25985b1040a12fc43d85ef11ae092c00f401d802a0cac003802116fe008c4ee84b30039008e00a832b000e0d645bf8023096601e44eb83ab08bd008e003801506560d645bf8715188627c2010c0150656001c7f485610bf60944257823f06b216c44eb82e100f1007e1df8f70803b27d44fc89dd0756045a00cc01b051d005600180150032007402b40158006006425e8053097e12bc00385ef002a108410240158006015c239801480333efc00c801f00463bfc01085fa80470c7c1918f4f1c1a0684080401f8006007c0294021804200640dd8233045a08c47908d291d8a0a5c79b401f8006008400c801f000e015c1258f71077e26bc17e80231f0e16742c082bb015d008e0018a7f00ae11cc2c4857f00463d3c0128eff0646038420b8a7109ca1442012c00306ce0314108402398b6181c1af8321063e0d6c5eb8f831c1a3bfc36d873f034618440dd91711ca22fac6e48f21037a03c403840218006006400f801b11e2029c00985851dfe3e1c191831f1c1a3d3c0d085648033000c00380190bde0ffc43d8205096a015a00cc0190006015c2598053096a0efc4458a708033000c02b84b300a6006400f8007188e146400184b5047e29d45378a711866161417e851b093a0d3200fc0030036001c7f48057003a261400f84b5096608144458052803f000c02b88f1077e3dc47da8019058e3d9200ec003095e12f425f805308e600745378015802a13ac4c0401d88e6)) (q (ReplayFast.packedGroup 3 0x1c1d5868b065601ca007c001095e003c008802700420eac345401189d60e541df8a290069003e021877d005d002e00180050002003400784af001600fc0088013008600bc28d83ab05fa0d5a009c4eb04b60eac01c80210ae60efc25483fb0eb2442c58f8048802300042578007047e00b401284eb1671002e001800700160eac19582570a8d002e0018005000200342578007065608fc4f889d7077e13ac004c9630f3a12a2001c00d001e000c10982b7007a002c01e8007001227143f78962801f12f400040058bde1084001c001097a00042578007000a000c2828022801b12fc000cfbf0002001c00680010695) (q (ReplayFast.packedGroup 1 0x2c000800700b6001c1d58064800300340058003000a001c0078167001e000425784eb00220efc0044011800212bc0088b1108b20272008c001095e) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31677 : (runProg 6 (evenMask 217) (s31677,get4 s31677 0) p31677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h110 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5513,Z940,Z940⟩,⟨(R (R Z1920 u103 103) u117 117),Z6452,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7267,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4972,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5647 u117 117),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z6749 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3534,(R Z7460 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z428 65),Z5149,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5829,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2461,Z6849,Z2461,Z2461⟩,⟨Z3778,Z7624,Z3778,Z3778⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5285,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6152,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2828,Z6978,Z2828,Z2828⟩,⟨Z4178,(R Z7835 u52 52),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4623,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z981 28),(R (R Z5553 u107 107) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1956,Z6524,Z1956,Z1956⟩,⟨Z3335,Z7323,Z3335,Z3335⟩⟩,⟨⟨Z295,(R Z5032 u117 117),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5734 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6771,Z2194,Z2194⟩,⟨Z3591,Z7505,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z482 76),(R Z5172 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5918,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u121 Z2547 121),(R Z6867 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3826,Z7678,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z748 71),(R Z5334 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6232,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,Z7015,Z2878,Z2878⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4662,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z5598,Z1019,Z1019⟩,⟨(R u7 Z1990 7),(R Z6624 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3386,Z7366,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z325 71),Z5066,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5769,Z1193,Z1193⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3671,Z7545,Z3671,Z3671⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5203,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6012,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2639 u59 59),Z6911,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3873,Z7773,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z843 65),(R Z5369 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6300 u80 80),Z1791,Z1791⟩,⟨(R Z2925 u128 128),Z7101,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5621 u107 107) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2070,(R Z6684 u52 52),Z2070,Z2070⟩,⟨Z3472,(R Z7416 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),Z5108,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R (R Z5798 u107 107) u117 117),Z1222,Z1222⟩,⟨(R Z2346 u110 110),Z6817,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3722,Z7599,Z3722,Z3722⟩⟩,⟨⟨Z646,(R Z5262 u114 114),Z646,Z646⟩,⟨Z1581,Z6080,Z1581,Z1581⟩,⟨(R u124 Z2710 124),Z6952,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z4071,Z7803,Z4071,Z4071⟩⟩,⟨⟨Z888,(R Z5391 u114 114),Z888,Z888⟩,⟨(R (R u36 Z1839 36) u52 52),Z6376,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2961 121),Z7222,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u91 91),(R Z5517 u117 117),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,Z6468,Z1924,Z1924⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7275,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z267,(R Z4987 u117 117),Z267,Z267⟩,⟨Z1118,(R Z5713 u117 117),Z1118,Z1118⟩,⟨Z2145,Z6753,Z2145,Z2145⟩,⟨Z3548,(R Z7470 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z459,(R Z5153 u117 117),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5840 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6854 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3786,(R Z7632 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z710 7),(R Z5292 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6176 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2834 63),Z6985,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z4203,(R Z7846 u52 52),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z997,Z5561,Z997,Z997⟩,⟨Z1963,Z6576,Z1963,Z1963⟩,⟨Z3352,(R Z7330 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z302 7),Z5039,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5743 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u59 59),(R Z6777 u52 52),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3619,Z7509,Z3619,Z3619⟩⟩,⟨⟨Z491,(R Z5178 u114 114),Z491,Z491⟩,⟨(R (R u27 Z1367 27) u59 59),Z5956,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6874,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3830,Z7702,Z3830,Z3830⟩⟩,⟨⟨Z774,Z5344,Z774,Z774⟩,⟨(R u36 Z1724 36),Z6248,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7019,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4679 u114 114) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5604 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z6636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3425,Z7377,Z3425,Z3425⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5075,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1203,(R (R Z5775 u114 114) u117 117),Z1203,Z1203⟩,⟨Z2313,(R Z6804 u52 52),Z2313,Z2313⟩,⟨Z3679,Z7567,Z3679,Z3679⟩⟩,⟨⟨Z609,Z5227,Z609,Z609⟩,⟨(R Z1495 u94 94),Z6028,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,⟨Z3877,Z7778,Z3877,Z3877⟩⟩,⟨⟨(R u65 Z851 65),Z5375,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6320 u80 80),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2930 u128 128),Z7163,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4928 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,Z5627,Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6712 u52 52),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3498,(R Z7422 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z367 71),(R Z5118 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,(R (R Z5804 u107 107) u114 114),Z1226,Z1226⟩,⟨(R u63 Z2404 63),Z6823,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3738,Z7604,Z3738,Z3738⟩⟩,⟨⟨Z651,Z5269,Z651,Z651⟩,⟨(R (R Z1602 u91 91) u127 127),Z6100,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2738,Z6959,Z2738,Z2738⟩,⟨Z4135,(R Z7810 u52 52),Z4135,Z4135⟩⟩,⟨⟨Z904,(R Z5397 u114 114),Z904,Z904⟩,⟨Z1873,(R Z6396 u52 52),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7226,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4591 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R Z5536 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6488 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3319,(R Z7285 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z284,Z5018,Z284,Z284⟩,⟨(R Z1127 u94 94),(R (R Z5721 u107 107) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u46 46),Z6758,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3570,Z7489,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5159 u107 107) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1302 28),(R Z5854 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6859,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3792,Z7655,Z3792,Z3792⟩⟩,⟨⟨(R u7 Z719 7),(R Z5298 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6192,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2840 63),Z7002,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4636 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z5567,Z1003,Z1003⟩,⟨(R Z1972 u110 110),Z6584,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z314 7),(R Z5047 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,(R Z6785 u80 80),Z2243,Z2243⟩,⟨Z3645,Z7519,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z574 76),(R Z5187 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z5976,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨Z2613,Z6878,Z2613,Z2613⟩,⟨Z3835,Z7707,Z3835,Z3835⟩⟩,⟨⟨(R Z783 u12 12),(R Z5348 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1756,Z6268,Z1756,Z1756⟩,⟨Z2908,(R Z7025 u52 52),Z2908,Z2908⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4698,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5611 u114 114),Z1044,Z1044⟩,⟨Z2038,Z6656,Z2038,Z2038⟩,⟨Z3446,Z7388,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),Z5080,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1209,(R Z5783 u117 117),Z1209,Z1209⟩,⟨(R (R Z2320 u46 46) u61 61),Z6809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3710,Z7581,Z3710,Z3710⟩⟩,⟨⟨Z621,(R Z5238 u107 107),Z621,Z621⟩,⟨Z1553,(R Z6044 u80 80),Z1553,Z1553⟩,⟨Z2661,Z6929,Z2661,Z2661⟩,⟨Z3881,Z7788,Z3881,Z3881⟩⟩,⟨⟨Z859,Z5379,Z859,Z859⟩,⟨(R u36 Z1822 36),(R Z6340 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7193 u80 80),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z4427⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4933 u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5633,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,⟨Z3519,(R Z7437 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z392 1),Z5122,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1230,(R Z5817 u114 114),Z1230,Z1230⟩,⟨(R u63 Z2415 63),Z6832,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3756,Z7609,Z3756,Z3756⟩⟩,⟨⟨Z657,(R Z5273 u117 117),Z657,Z657⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R (R Z2744 u54 54) u61 61),Z6967,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4162,Z7823,Z4162,Z4162⟩⟩,⟨⟨(R Z913 u114 114),(R Z5403 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨(R u124 Z3105 124),Z7257,(R u124 Z3105 124),(R u124 Z3105 124)⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4602 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5546,Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z6508,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3324,(R Z7302 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z290,(R Z5024 u107 107),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5727,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6763,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3582,Z7497,Z3582,Z3582⟩⟩,⟨⟨(R u76 Z478 76),Z5165,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5886,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6863,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3806,Z7661,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2874 u103 103) u117 117),Z7008,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,(R Z5574 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1981 7),Z6600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3378,Z7348,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z319 71),Z5060,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5763,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u124 Z2280 124),Z6793,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3658,Z7534,Z3658,Z3658⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5199 u107 107),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1464,Z5996,Z1464,Z1464⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z6883 u52 52),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),Z5365,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u114 114),Z6284,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2916,Z7035,Z2916,Z2916⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5617 u107 107),Z1054,Z1054⟩,⟨(R u36 Z2047 36),Z6672,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3458,(R Z7405 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z341 7),(R Z5084 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1215,(R (R Z5792 u107 107) u117 117),Z1215,Z1215⟩,⟨Z2339,Z6813,Z2339,Z2339⟩,⟨Z3716,(R Z7586 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z631,(R Z5243 u117 117),Z631,Z631⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6060,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2665,(R Z6940 u80 80),Z2665,Z2665⟩,⟨Z3885,Z7798,Z3885,Z3885⟩⟩,⟨⟨Z877,(R Z5385 u107 107),Z877,Z877⟩,⟨(R u36 Z1829 36),Z6356,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2957 121),Z7218,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5639 u114 114) u117 117),Z1103,Z1103⟩,⟨(R u57 Z2093 57),Z6728,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3527,(R Z7454 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z415 65),Z5140,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1234,(R Z5823 u114 114),Z1234,Z1234⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6836,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3762,(R Z7616 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z683,(R (R Z5279 u107 107) u114 114),Z683,Z683⟩,⟨(R u28 Z1623 28),Z6136,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6974,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4167 u114 114),Z7827,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩,⟨⟨Z917,Z5409,Z917,Z917⟩,⟨Z1895,Z6432,Z1895,Z1895⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7262,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4562,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z944,Z5514,Z944,Z944⟩,⟨(R (R Z1921 u103 103) u117 117),Z6457,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 Z3197 126),Z7269,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4975 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z5709,Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3545,(R Z7461 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z430 65),Z5150,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5832 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2463,Z6851,Z2463,Z2463⟩,⟨Z3780,(R Z7625 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5287,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6160,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2829,Z6979,Z2829,Z2829⟩,⟨Z4191,Z7843,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z5554 u107 107),Z982,Z982⟩,⟨Z1957,(R Z6528 u52 52),Z1957,Z1957⟩,⟨Z3339,Z7326,Z3339,Z3339⟩⟩,⟨⟨Z296,(R Z5036 u114 114),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5738 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6772,Z2196,Z2196⟩,⟨Z3594,Z7506,Z3594,Z3594⟩⟩,⟨⟨Z483,Z5173,Z483,Z483⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5930,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u121 Z2548 121),Z6868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3827,Z7697,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z749 71),(R Z5336 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z6236 u80 80),Z1706,Z1706⟩,⟨Z2888,Z7016,Z2888,Z2888⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1021 u92 92),(R Z5599 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z6628,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3388,Z7369,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),Z5068,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1195,(R Z5770 u117 117),Z1195,Z1195⟩,⟨Z2306,Z6801,Z2306,Z2306⟩,⟨Z3674,Z7548,Z3674,Z3674⟩⟩,⟨⟨Z599,(R Z5204 u117 117),Z599,Z599⟩,⟨Z1484,Z6016,Z1484,Z1484⟩,⟨Z2644,Z6912,Z2644,Z2644⟩,⟨Z3874,(R Z7774 u52 52),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z845 65),Z5370,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6304 u80 80),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2926 u128 128),(R Z7105 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4392⟩⟩,⟨⟨⟨Z141,Z4914,Z141,Z141⟩,⟨(R Z1074 u117 117),(R Z5622 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2071,Z6688,Z2071,Z2071⟩,⟨Z3489,(R Z7417 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),Z5110,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5799 u107 107),Z1223,Z1223⟩,⟨Z2347,Z6818,Z2347,Z2347⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩,⟨⟨Z647,Z5263,Z647,Z647⟩,⟨Z1582,Z6084,Z1582,Z1582⟩,⟨(R (R Z2715 u100 100) u114 114),Z6953,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4089,(R Z7806 u52 52),Z4089,Z4089⟩⟩,⟨⟨Z892,Z5392,Z892,Z892⟩,⟨(R (R u36 Z1843 36) u52 52),Z6380,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4571,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,Z5518,Z966,Z966⟩,⟨Z1925,Z6472,Z1925,Z1925⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7276 u52 52),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z268,Z5005,Z268,Z268⟩,⟨Z1121,(R Z5717 u107 107),Z1121,Z1121⟩,⟨(R Z2157 u46 46),Z6755,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3550,(R (R Z7472 u52 52) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z461 u12 12),Z5154,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5843 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6856,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3787,Z7636,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z713 7),Z5293,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6180,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2836 63),Z6986,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4215,Z7847,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4633 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R Z5562 u117 117),Z999,Z999⟩,⟨Z1966,Z6577,Z1966,Z1966⟩,⟨Z3353,Z7334,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z305 7),(R Z5042 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5753 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u59 59),Z6778,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3620,Z7515,Z3620,Z3620⟩⟩,⟨⟨Z493,(R Z5180 u114 114),Z493,Z493⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5964,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6875,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3831,(R Z7703 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R Z779 u12 12),Z5345,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1726 36),Z6252,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7021,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4681 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5608 u107 107),Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z6644,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3427,Z7380,Z3427,Z3427⟩⟩,⟨⟨Z334,Z5077,Z334,Z334⟩,⟨Z1205,(R Z5776 u114 114),Z1205,Z1205⟩,⟨(R (R Z2316 u46 46) u61 61),Z6805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3689,(R Z7576 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z615,Z5230,Z615,Z615⟩,⟨(R Z1496 u94 94),Z6032,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,⟨Z3878,Z7779,Z3878,Z3878⟩⟩,⟨⟨(R u65 Z853 65),(R Z5376 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6324 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2945 57),(R Z7173 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4929,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1079,(R Z5628 u117 117),Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u103 103),Z6714,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3500,(R Z7425 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z370 71),Z5119,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R (R Z5807 u107 107) u117 117),Z1227,Z1227⟩,⟨(R u63 Z2407 63),Z6824,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3739,Z7605,Z3739,Z3739⟩⟩,⟨⟨Z652,Z5270,Z652,Z652⟩,⟨(R Z1603 u127 127),Z6104,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6962,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4139,(R Z7813 u52 52),Z4139,Z4139⟩⟩,⟨⟨Z907,Z5398,Z907,Z907⟩,⟨Z1876,Z6400,Z1876,Z1876⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7239,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4594 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5537,Z970,Z970⟩,⟨(R Z1946 u46 46),Z6492,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3320,Z7286,Z3320,Z3320⟩⟩,⟨⟨Z287,(R Z5021 u107 107),Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z5722 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6759,Z2177,Z2177⟩,⟨Z3575,Z7494,Z3575,Z3575⟩⟩,⟨⟨Z472,(R Z5160 u107 107),Z472,Z472⟩,⟨(R Z1313 u30 30),(R (R Z5857 u114 114) u117 117),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6860,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3801,Z7656,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5299 u114 114) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2843 63),Z7003,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z5569,Z1006,Z1006⟩,⟨(R Z1974 u110 110),Z6588,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3373,Z7338,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z316 7),Z5048,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5758 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2244 36),(R Z6788 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3647,(R Z7520 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z576 76),Z5195,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1447,Z5980,Z1447,Z1447⟩,⟨Z2626,(R Z6879 u52 52),Z2626,Z2626⟩,⟨Z3837,Z7713,Z3837,Z3837⟩⟩,⟨⟨Z811,Z5349,Z811,Z811⟩,⟨(R (R Z1759 u100 100) u114 114),Z6272,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2910,Z7026,Z2910,Z2910⟩,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5612,Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z6661,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3451,(R Z7390 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z338 7),Z5081,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5789 u107 107),Z1210,Z1210⟩,⟨(R Z2321 u61 61),Z6810,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3712,Z7582,Z3712,Z3712⟩⟩,⟨⟨Z623,Z5239,Z623,Z623⟩,⟨(R u27 Z1554 27),Z6048,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2662,Z6931,Z2662,Z2662⟩,⟨Z3882,(R Z7789 u52 52),Z3882,Z3882⟩⟩,⟨⟨Z864,(R Z5382 u107 107),Z864,Z864⟩,⟨(R u36 Z1823 36),(R (R Z6344 u52 52) u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2954 121),(R Z7195 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4431⟩⟩,⟨⟨⟨Z194,Z4942,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5634 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6724,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,(R Z7440 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z398 1),(R Z5123 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z5818,Z1231,Z1231⟩,⟨Z2423,Z6833,Z2423,Z2423⟩,⟨Z3758,Z7613,Z3758,Z3758⟩⟩,⟨⟨Z663,Z5274,Z663,Z663⟩,⟨(R u28 Z1611 28),Z6120,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2812 126),Z6968,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4163,Z7824,Z4163,Z4163⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5404 u114 114) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1888,Z6420,Z1888,Z1888⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7258,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4603 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z975 28),Z5548,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,Z6512,Z1951,Z1951⟩,⟨Z3325,Z7307,Z3325,Z3325⟩⟩,⟨⟨Z291,(R Z5026 u107 107),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5728 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6764 u80 80),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3583,Z7498,Z3583,Z3583⟩⟩,⟨⟨(R u76 Z479 76),(R Z5166 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5898,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z6864,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3808,(R Z7671 u52 52),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z742 71),Z5327,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6216,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7010,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1015,(R Z5577 u117 117),Z1015,Z1015⟩,⟨(R u7 Z1984 7),Z6604,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3382,Z7362,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),Z5063,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),Z6794,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3661,Z7535,Z3661,Z3661⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5200,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6000,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6892,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3861,Z7770,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z828 1),Z5366,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6288 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2917,Z7059,Z2917,Z2917⟩,Z4379⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R Z5618 u107 107),Z1060,Z1060⟩,⟨(R u36 Z2048 36),Z6673,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3469,(R Z7406 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),Z5085,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,(R Z5793 u107 107),Z1217,Z1217⟩,⟨(R Z2342 u110 110),Z6814,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3718,Z7587,Z3718,Z3718⟩⟩,⟨⟨Z632,Z5244,Z632,Z632⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6068,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u124 Z2697 124),(R Z6941 u80 80),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3886,Z7799,Z3886,Z3886⟩⟩,⟨⟨Z879,(R (R Z5386 u107 107) u117 117),Z879,Z879⟩,⟨(R u36 Z1831 36),Z6360,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2958 121),Z7219,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4966,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5640 u114 114),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z6729 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3528,(R Z7456 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z418 65),Z5141,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5824 u114 114) u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6837 u52 52),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3763,Z7617,Z3763,Z3763⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5280 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6140,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2825,Z6975,Z2825,Z2825⟩,⟨Z4170,(R Z7828 u52 52),Z4170,Z4170⟩⟩,⟨⟨(R u27 Z919 27),(R Z5412 u117 117),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1897,Z6440,Z1897,Z1897⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z7263 u52 52),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,Z4543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R Z5515 u114 114),Z950,Z950⟩,⟨(R Z1922 u117 117),Z6460,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z7273,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z247,Z4983,Z247,Z247⟩,⟨Z1114,Z5710,Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3546,(R Z7463 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z431 65),(R Z5151 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5838 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2472,Z6852,Z2472,Z2472⟩,⟨Z3782,(R Z7628 u52 52),Z3782,Z3782⟩⟩,⟨⟨Z705,(R Z5288 u117 117),Z705,Z705⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6168,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2830 63),(R Z6980 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4199,(R Z7844 u52 52),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4630,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),Z5559,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1960,Z6532,Z1960,Z1960⟩,⟨Z3341,Z7328,Z3341,Z3341⟩⟩,⟨⟨Z297,Z5037,Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6774,Z2198,Z2198⟩,⟨Z3595,Z7507,Z3595,Z3595⟩⟩,⟨⟨Z485,(R Z5174 u117 117),Z485,Z485⟩,⟨(R u27 Z1352 27),Z5942,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2570,Z6869,Z2570,Z2570⟩,⟨Z3828,Z7698,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z751 71),Z5342,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6240,Z1712,Z1712⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4674 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1022 u92 92),Z5600,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z6632,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3413,Z7372,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),(R Z5069 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5771,Z1197,Z1197⟩,⟨Z2308,Z6802,Z2308,Z2308⟩,⟨Z3675,Z7557,Z3675,Z3675⟩⟩,⟨⟨Z605,Z5205,Z605,Z605⟩,⟨Z1485,Z6020,Z1485,Z1485⟩,⟨Z2645,Z6916,Z2645,Z2645⟩,⟨Z3875,Z7775,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z847 65),(R Z5373 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6308 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2928 u128 128),Z7112,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4396⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4915 u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1075 u117 117),Z5625,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2072,(R Z6704 u52 52),Z2072,Z2072⟩,⟨Z3493,(R Z7419 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u71 Z364 71),(R Z5111 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R (R Z5802 u107 107) u114 114),Z1224,Z1224⟩,⟨Z2401,Z6821,Z2401,Z2401⟩,⟨Z3735,Z7602,Z3735,Z3735⟩⟩,⟨⟨Z649,(R Z5264 u117 117),Z649,Z649⟩,⟨(R Z1600 u91 91),Z6092,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2731,Z6954,Z2731,Z2731⟩,⟨Z4123,Z7808,Z4123,Z4123⟩⟩,⟨⟨Z895,(R Z5393 u117 117),Z895,Z895⟩,⟨(R (R u36 Z1844 36) u52 52),Z6384,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4574 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z5532,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1928,Z6476,Z1928,Z1928⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7283,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z269,(R Z5008 u117 117),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5718 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u46 46),Z6756,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3564,(R Z7474 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z467 76),(R Z5157 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1282 u91 91),(R Z5847 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6857,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3789,Z7639,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z714 7),(R Z5294 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),Z6184,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2837,Z6988,Z2837,Z2837⟩,Z4221⟩⟩,⟨⟨⟨Z35,(R Z4634 u117 117),Z35,Z35⟩,⟨Z1000,Z5563,Z1000,Z1000⟩,⟨Z1969,Z6580,Z1969,Z1969⟩,⟨Z3355,Z7335,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5043 u114 114) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z5754 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2214 u59 59),(R Z6780 u80 80),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩,⟨⟨(R Z515 u12 12),(R Z5183 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5968,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R Z2585 u54 54),(R Z6876 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3832,Z7704,Z3832,Z3832⟩⟩,⟨⟨(R Z780 u12 12),(R Z5346 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,Z6260,Z1729,Z1729⟩,⟨Z2905,Z7022,Z2905,Z2905⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4683 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5609,Z1032,Z1032⟩,⟨Z2030,(R Z6648 u52 52),Z2030,Z2030⟩,⟨Z3441,Z7383,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z335 7),Z5078,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z5779 u117 117),Z1206,Z1206⟩,⟨(R (R Z2318 u46 46) u61 61),Z6806,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3707,Z7579,Z3707,Z3707⟩⟩,⟨⟨Z618,(R Z5231 u117 117),Z618,Z618⟩,⟨(R Z1497 u94 94),Z6036,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2658,Z6925,Z2658,Z2658⟩,⟨Z3879,(R Z7780 u52 52),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z854 65),Z5377,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1819 36),(R Z6328 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4930,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1082,Z5629,Z1082,Z1082⟩,⟨(R Z2080 u103 103),Z6717,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3501,(R Z7428 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z387,Z5120,Z387,Z387⟩,⟨Z1228,(R Z5808 u107 107),Z1228,Z1228⟩,⟨(R u63 Z2409 63),(R Z6827 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3741,Z7607,Z3741,Z3741⟩⟩,⟨⟨Z653,(R Z5271 u114 114),Z653,Z653⟩,⟨(R (R Z1604 u91 91) u127 127),Z6108,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6965,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4150,(R Z7815 u52 52),Z4150,Z4150⟩⟩,⟨⟨Z911,(R Z5399 u117 117),Z911,Z911⟩,⟨Z1877,Z6404,Z1877,Z1877⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7241,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4595 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5538 u117 117),Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),Z6500,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3321,(R Z7295 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z288,(R Z5022 u107 107),Z288,Z288⟩,⟨Z1129,Z5725,Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),Z6761,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩,⟨⟨Z476,(R (R Z5161 u107 107) u117 117),Z476,Z476⟩,⟨Z1322,(R Z5863 u117 117),Z1322,Z1322⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6861 u52 52),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3803,Z7657,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z722 7),(R Z5300 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7004,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4233⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4650 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z5572 u114 114),Z1008,Z1008⟩,⟨(R Z1975 u110 110),Z6592,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z317 7),(R Z5051 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5761,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2247 36),(R Z6789 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3653,Z7532,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z581 76),Z5197,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1459,Z5984,Z1459,Z1459⟩,⟨Z2629,Z6880,Z2629,Z2629⟩,⟨Z3839,Z7714,Z3839,Z3839⟩⟩,⟨⟨(R u1 Z814 1),Z5363,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6276,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2911,Z7027,Z2911,Z2911⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5613 u117 117),Z1047,Z1047⟩,⟨(R u36 Z2042 36),Z6664,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3455,Z7396,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z339 7),(R Z5082 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R Z5790 u107 107) u114 114),Z1212,Z1212⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3713,Z7584,Z3713,Z3713⟩⟩,⟨⟨Z625,(R Z5241 u114 114),Z625,Z625⟩,⟨(R u63 Z1557 63),Z6052,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2663,(R Z6937 u80 80),Z2663,Z2663⟩,⟨Z3883,Z7791,Z3883,Z3883⟩⟩,⟨⟨Z873,(R Z5383 u107 107),Z873,Z873⟩,⟨(R u36 Z1825 36),(R Z6348 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2955 121),(R Z7199 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4945,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5635,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3522,(R Z7441 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z404 1),Z5124,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1232,(R Z5819 u117 117),Z1232,Z1232⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6834,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3759,Z7614,Z3759,Z3759⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5277 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1612 28),Z6124,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u126 Z2813 126),(R Z6969 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4165 u114 114),(R Z7825 u52 52),(R Z4165 u114 114),(R Z4165 u114 114)⟩⟩,⟨⟨(R Z915 u114 114),(R Z5405 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,Z6424,Z1893,Z1893⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7259,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4607 u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5551 u107 107),Z976,Z976⟩,⟨Z1953,Z6516,Z1953,Z1953⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩,⟨⟨Z293,Z5029,Z293,Z293⟩,⟨(R u7 Z1139 7),Z5729,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2190,Z6765,Z2190,Z2190⟩,⟨Z3585,(R Z7499 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u76 Z480 76),(R Z5168 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5906,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2512 57),Z6865,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3809,Z7673,Z3809,Z3809⟩⟩,⟨⟨(R u71 Z745 71),Z5332,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6224,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7011,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4658 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),Z5578,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z6612,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3384,Z7363,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z321 71),(R Z5064 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5765,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6798,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3663,(R Z7537 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5201,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6004,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6903,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3866,Z7771,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z830 1),(R Z5367 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨Z2920,(R Z7073 u80 80),Z2920,Z2920⟩,Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z5619 u107 107) u114 114),Z1070,Z1070⟩,⟨(R u36 Z2049 36),Z6676,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3470,(R Z7414 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z343 7),Z5102,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1219,(R (R Z5796 u107 107) u114 114),Z1219,Z1219⟩,⟨(R Z2344 u110 110),Z6815,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3719,Z7597,Z3719,Z3719⟩⟩,⟨⟨Z635,Z5258,Z635,Z635⟩,⟨(R u63 Z1568 63),Z6072,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2699,Z6946,Z2699,Z2699⟩,⟨Z4051,Z7800,Z4051,Z4051⟩⟩,⟨⟨Z882,(R Z5387 u107 107),Z882,Z882⟩,⟨(R u36 Z1833 36),Z6368,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2959 121),Z7220,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4968,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5643 u117 117),Z1106,Z1106⟩,⟨(R u121 Z2115 121),(R Z6746 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,(R Z7457 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z424 65),(R Z5142 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5825 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2454,Z6838,Z2454,Z2454⟩,⟨Z3775,(R Z7621 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5281 u107 107) u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6144,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2826,Z6976,Z2826,Z2826⟩,⟨(R Z4174 u117 117),Z7829,(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩,⟨⟨(R u27 Z922 27),Z5511,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1902,(R Z6444 u52 52),Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7264,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4567 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,Z5516,Z956,Z956⟩,⟨(R (R Z1923 u103 103) u117 117),Z6464,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u63 Z3231 63),Z7274,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z265,Z4984,Z265,Z265⟩,⟨Z1115,(R Z5711 u114 114),Z1115,Z1115⟩,⟨(R Z2131 u107 107),Z6752,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3547,(R (R Z7466 u52 52) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z440,Z5152,Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5839 u114 114) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6853,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3784,(R Z7630 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z707 7),Z5289,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6172,Z1659,Z1659⟩,⟨(R u63 Z2833 63),Z6981,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4200,Z7845,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4631,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R Z5560 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1962,Z6572,Z1962,Z1962⟩,⟨Z3351,Z7329,Z3351,Z3351⟩⟩,⟨⟨Z298,(R Z5038 u117 117),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5740 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6776,Z2207,Z2207⟩,⟨Z3596,Z7508,Z3596,Z3596⟩⟩,⟨⟨Z486,Z5175,Z486,Z486⟩,⟨(R u27 Z1358 27),Z5950,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6872 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3829,Z7701,Z3829,Z3829⟩⟩,⟨⟨(R Z754 u80 80),(R Z5343 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1723 36),Z6244,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7018,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4675 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5602 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6633,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3422,(R Z7375 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),Z5074,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R Z5774 u114 114),Z1200,Z1200⟩,⟨Z2310,Z6803,Z2310,Z2310⟩,⟨Z3677,Z7560,Z3677,Z3677⟩⟩,⟨⟨Z606,Z5222,Z606,Z606⟩,⟨Z1487,(R Z6024 u52 52),Z1487,Z1487⟩,⟨Z2646,Z6919,Z2646,Z2646⟩,⟨Z3876,Z7777,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z849 65),Z5374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6316 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2929 u128 128),Z7154,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4917 u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1076,(R Z5626 u114 114),Z1076,Z1076⟩,⟨(R (R Z2077 u100 100) u103 103),Z6708,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3495,(R (R Z7421 u52 52) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z366 71),Z5117,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1225,Z1225⟩,⟨Z2402,Z6822,Z2402,Z2402⟩,⟨Z3737,(R Z7603 u52 52),Z3737,Z3737⟩⟩,⟨⟨Z650,(R Z5268 u107 107),Z650,Z650⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6096 u52 52),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2735,Z6955,Z2735,Z2735⟩,⟨Z4127,Z7809,Z4127,Z4127⟩⟩,⟨⟨Z901,Z5394,Z901,Z901⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7225 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4590 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u91 91),Z5534,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,Z6484,Z1937,Z1937⟩,⟨Z3318,Z7284,Z3318,Z3318⟩⟩,⟨⟨Z270,(R Z5017 u117 117),Z270,Z270⟩,⟨(R Z1126 u94 94),(R Z5720 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2161 u46 46),Z6757,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3566,(R Z7480 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z469 76),(R Z5158 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,(R (R Z5853 u114 114) u117 117),Z1288,Z1288⟩,⟨Z2485,Z6858,Z2485,Z2485⟩,⟨Z3791,Z7652,Z3791,Z3791⟩⟩,⟨⟨(R u7 Z716 7),Z5295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z6188,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2839 63),Z7001,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4635 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z5566 u114 114),Z1002,Z1002⟩,⟨(R Z1971 u110 110),Z6581,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z309 7),(R Z5044 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5756 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z6784 u80 80),Z2242,Z2242⟩,⟨Z3644,Z7518,Z3644,Z3644⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5184,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5972 u80 80),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6877,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3833,Z7705,Z3833,Z3833⟩⟩,⟨⟨Z782,Z5347,Z782,Z782⟩,⟨Z1743,Z6264,Z1743,Z1743⟩,⟨Z2907,Z7024,Z2907,Z2907⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4695 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5610,Z1038,Z1038⟩,⟨(R u36 Z2035 36),Z6652,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3443,Z7387,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),(R Z5079 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1207,Z5780,Z1207,Z1207⟩,⟨(R (R Z2319 u46 46) u61 61),Z6807,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3708,Z7580,Z3708,Z3708⟩⟩,⟨⟨Z620,Z5237,Z620,Z620⟩,⟨(R Z1498 u94 94),Z6040,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2660,Z6926,Z2660,Z2660⟩,⟨Z3880,Z7787,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z856 65),(R Z5378 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1820 36),(R Z6332 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2947 57),(R Z7191 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4411⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4932,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1088,(R Z5632 u114 114),Z1088,Z1088⟩,⟨(R (R Z2081 u100 100) u103 103),Z6718,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3505,(R Z7435 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R Z5121 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1229,(R (R Z5811 u107 107) u117 117),Z1229,Z1229⟩,⟨(R u63 Z2413 63),Z6831,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3754,Z7608,Z3754,Z3754⟩⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6112 u80 80),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6966,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4154 u107 107),(R Z7821 u52 52),(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩,⟨⟨(R Z912 u114 114),Z5400,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1879,Z6408,Z1879,Z1879⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7246 u52 52),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4598 u107 107) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z972 28),(R Z5545 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6504,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3322,(R Z7298 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z289,(R (R Z5023 u107 107) u114 114),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5726 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6762 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3581,Z7496,Z3581,Z3581⟩⟩,⟨⟨(R u76 Z477 76),(R Z5162 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5878,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6862,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3805,Z7659,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z723 7),(R Z5303 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7005,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4651 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z5573 u114 114) u117 117),Z1009,Z1009⟩,⟨(R Z1976 u110 110),(R Z6596 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z318 71),Z5057,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5762 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2253 36),(R (R Z6791 u52 52) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3656,Z7533,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z587 76),Z5198,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z5988,Z1461,Z1461⟩,⟨Z2632,(R Z6881 u52 52),Z2632,Z2632⟩,⟨Z3840,Z7723,Z3840,Z3840⟩⟩,⟨⟨(R u1 Z817 1),(R Z5364 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6280,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2914,(R Z7029 u52 52),Z2914,Z2914⟩,Z4369⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5614,Z1049,Z1049⟩,⟨Z2044,(R Z6668 u52 52),Z2044,Z2044⟩,⟨Z3456,(R Z7399 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z340 7),Z5083,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1213,(R Z5791 u107 107),Z1213,Z1213⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨Z3715,Z7585,Z3715,Z3715⟩⟩,⟨⟨Z628,Z5242,Z628,Z628⟩,⟨(R u27 Z1558 27),Z6056,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2664,(R Z6939 u80 80),Z2664,Z2664⟩,⟨Z3884,Z7793,Z3884,Z3884⟩⟩,⟨⟨Z875,(R (R Z5384 u107 107) u114 114),Z875,Z875⟩,⟨(R u36 Z1827 36),Z6352,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2956 121),(R Z7213 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4947,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5638 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z6726,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3524,(R Z7453 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z405 1),Z5138,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1233,Z5820,Z1233,Z1233⟩,⟨(R (R Z2451 u103 103) u127 127),Z6835,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3760,Z7615,Z3760,Z3760⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5278 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z6128,Z1614,Z1614⟩,⟨(R u126 Z2818 126),Z6973,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4166 u114 114),Z7826,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨(R Z916 u114 114),(R Z5408 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1894,Z6428,Z1894,Z1894⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7261,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4610 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z978 28),(R Z5552 u107 107),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,Z6520,Z1954,Z1954⟩,⟨Z3331,Z7320,Z3331,Z3331⟩⟩,⟨⟨Z294,Z5031,Z294,Z294⟩,⟨(R u7 Z1141 7),Z5733,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2193,Z6766,Z2193,Z2193⟩,⟨Z3589,Z7500,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z481 76),Z5169,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5910,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u57 Z2518 57),Z6866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3823,Z7675,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z746 71),Z5333,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z6228 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7014 u52 52),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4659 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1018 u92 92),(R Z5581 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),Z6620,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3385,Z7365,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z324 71),Z5065,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5768 u114 114),Z1182,Z1182⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6799,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3666,Z7541,Z3666,Z3666⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5202 u114 114),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6008,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6905,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3868,Z7772,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5368,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1773 36),(R Z6296 u80 80),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2923,Z7089,Z2923,Z2923⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4912 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5620 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2054,Z6680,Z2054,Z2054⟩,⟨Z3471,(R Z7415 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z344 7),Z5107,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,(R Z5797 u107 107),Z1221,Z1221⟩,⟨(R Z2345 u110 110),(R Z6816 u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3721,Z7598,Z3721,Z3721⟩⟩,⟨⟨Z644,(R Z5259 u107 107),Z644,Z644⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6076,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u124 Z2701 124),Z6951,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4059,(R Z7801 u52 52),Z4059,Z4059⟩⟩,⟨⟨Z885,Z5390,Z885,Z885⟩,⟨(R u36 Z1836 36),Z6372,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2960 121),Z7221,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4971,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5644,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6748,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3533,(R Z7458 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z427 65),(R Z5148 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5828 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2459,Z6848,Z2459,Z2459⟩,⟨Z3776,Z7623,Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5282 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6148,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2827 63),Z6977,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4175 u117 117),(R Z7832 u52 52),(R Z4175 u117 117),(R Z4175 u117 117)⟩⟩,⟨⟨(R u27 Z926 27),(R Z5512 u107 107),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1919 u103 103),Z6448,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7265,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4555 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31677 ok31677)
