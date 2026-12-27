import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s15927 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 882806691967041556) (lf 286739) (lf 286739)) (lf 34638307680295) (lf 1071983720075411622) (lf 1130500272620437512)) (node (node (lf 14161191059) (lf 12348882976) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 136905708437688) (lf 138003608223776)) (node (node (lf 4228112407) (lf 891809490222497840) (lf 4228112407) (lf 4228112407)) (lf 118760746287240) (lf 3408225) (lf 6124985639985762959368)) (node (lf 102816082665643) (lf 123159866671304) (lf 1490998) (lf 74773770665992))) (node (node (node (lf 10000375941) (lf 81370840432660) (lf 10000375941) (lf 10000375941)) (lf 9076626847213796245654) (lf 15906676909) (lf 137998104789004)) (node (node (lf 116558702747780) (lf 828753601907441700) (lf 116558702747780) (lf 116558702747780)) (lf 125908377182403) (lf 3318163) (lf 1130512369261789222)) (node (node (lf 2617548835) (lf 999917876880851032) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 3506553) (lf 675614717875765256)) (node (lf 95119232770189) (lf 15034212510) (lf 125359358771296) (lf 666609716033650700))) (node (node (node (lf 774704907479523460) (lf 999900282413105174) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953559227) (lf 2056439) (lf 1130493676490096662)) (node (node (lf 5972860937) (lf 90166933454884) (lf 5972860937) (lf 5972860937)) (lf 1035941177416278210) (lf 3375401) (lf 16845979832)) (node (node (lf 6778363941) (lf 108858631127110) (lf 6778363941) (lf 6778363941)) (lf 119311307415701) (lf 116558702215196) (lf 8191093033839028895752)) (node (lf 3154468903) (lf 827491) (lf 109963645616186) (lf 828753600296828940))) (node (node (node (lf 3288473613) (lf 90165322481696) (lf 3288473613) (lf 3288473613)) (lf 864796144299327662) (lf 2007253) (lf 1130507970409906202)) (node (node (lf 18143888187405) (lf 101166210678822) (lf 18143888187405) (lf 18143888187405)) (lf 57729796874309) (lf 3490125) (lf 1130525565549002822)) (node (lf 126456052433063) (lf 729173) (lf 126454307012636) (lf 999900281473581064)) (node (lf 1450033) (lf 9003074083391570215076) (lf 8486511196778003169364) (lf 828747003763834900)))) (node (node (node (node (lf 1597573) (lf 972878684514615316) (lf 1597573) (lf 1597573)) (lf 101717107957927) (lf 7047274597) (lf 1130511267736879112)) (node (node (lf 12013756563) (lf 999906875724562464) (lf 12013756563) (lf 12013756563)) (lf 15235326147) (lf 2056379) (lf 1130500274499485732)) (node (node (lf 12819095707) (lf 107764488208452) (lf 12819095707) (lf 12819095707)) (lf 5436383245) (lf 3506533) (lf 666607517010395144)) (node (lf 102266259734699) (lf 1117015867454554312) (lf 1572928) (lf 5534689831825006821388))) (node (node (node (lf 13221666949) (lf 972859988789952534) (lf 13221666949) (lf 13221666949)) (lf 12886417590) (lf 16040911023) (lf 1103464382010146836)) (node (node (lf 10604437650) (lf 8191102056431446442020) (lf 10604437650) (lf 10604437650)) (lf 1026937276696404162) (lf 3162383) (lf 137999850209318)) (node (node (lf 6644097059) (lf 891820483728162884) (lf 6644097059) (lf 6644097059)) (lf 6510223433) (lf 3391869) (lf 101164196823048)) (node (lf 97318390243469) (lf 1843297) (lf 136354743648356) (lf 8781316788803793485836))) (node (node (node (lf 94568470126724) (lf 8191327228716233981974) (lf 94568470126724) (lf 94568470126724)) (lf 12953559197) (lf 2056419) (lf 134702523662358)) (node (node (lf 10404224882845128286226) (lf 828755801064947750) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1646665) (lf 3309873) (lf 138003608961118)) (node (node (lf 125355869642914) (lf 13556842576) (lf 125355869642914) (lf 125355869642914)) (lf 9002984002601856041108) (lf 1277980) (lf 747672310303211528)) (node (lf 7449468967) (lf 15369789603) (lf 8265042170506912530496) (lf 111063023583244))) (node (node (node (lf 3288604689) (lf 91264834125856) (lf 3288604689) (lf 3288604689)) (lf 860289795624386718) (lf 974951) (lf 137999044706330)) (node (node (lf 846763051944411276) (lf 111061815328806) (lf 846763051944411276) (lf 846763051944411276)) (lf 57729259970569) (lf 3375445) (lf 16845979752)) (node (lf 7046750245) (lf 991321) (lf 109962706092076) (lf 882780299124572168)) (node (lf 12953460909) (lf 61029942616103) (lf 125359358771296) (lf 101165002129428)))) (node (node (node (node (lf 106663500726404) (lf 909834886801031188) (lf 106663500726404) (lf 106663500726404)) (lf 135802505339063) (lf 7047258185) (lf 1130522262853320712)) (node (node (lf 5704491029) (lf 13556645920) (lf 5704491029) (lf 5704491029)) (lf 14161633475) (lf 2056381) (lf 137999715794980)) (node (node (lf 14966841503) (lf 999907981276201030) (lf 14966841503) (lf 14966841503)) (lf 5436465223) (lf 3285391) (lf 675614713043927048)) (node (lf 26941055131685) (lf 15101304989) (lf 126457259802696) (lf 6124985642184786214924))) (node (node (node (lf 9664798852) (lf 828753600967917590) (lf 9664798852) (lf 9664798852)) (lf 34638576050203) (lf 15973843120) (lf 1130496974890811412)) (node (node (lf 2214780949) (lf 792723699739787300) (lf 2214780949) (lf 2214780949)) (lf 1026937276696404100) (lf 3293455) (lf 1130511270018580522)) (node (node (lf 15235063971) (lf 111063828594756) (lf 15235063971) (lf 15235063971)) (lf 116562394103954) (lf 3506557) (lf 972852292208558088)) (node (lf 8707709976289488486540) (lf 12986944728738332016672) (lf 2031736) (lf 828747003226963980))) (node (node (node (lf 1695889) (lf 101165404782618) (lf 1695889) (lf 1695889)) (lf 96111964126363120197550110) (lf 1859763) (lf 138002266505238)) (node (node (lf 86871888846994) (lf 792724800862027814) (lf 86871888846994) (lf 86871888846994)) (lf 40136939708425) (lf 3309887) (lf 138001460625470)) (node (node (lf 125355869642884) (lf 1071978764487688286) (lf 125355869642884) (lf 125355869642884)) (lf 6376071191) (lf 105563585773596) (lf 828759097586614280)) (node (lf 12819243183) (lf 1876069) (lf 136352327729216) (lf 675621310113693716))) (node (node (node (lf 11879456909) (lf 101166881308704) (lf 11879456909) (lf 11879456909)) (lf 175926223028256) (lf 16577781943) (lf 137999849668640)) (node (node (lf 990895282651824268) (lf 8191327237512327004198) (lf 990895282651824268) (lf 990895282651824268)) (lf 57730333745161) (lf 3424599) (lf 5460866824533992112136)) (node (lf 3288637449) (lf 8120901717) (lf 1409068) (lf 891787498379329544)) (node (lf 3959873587) (lf 131407143526567) (lf 16845979765) (lf 81370840039444)))) (node (node (node (node (lf 9463472261) (lf 999910177883537428) (lf 9463472261) (lf 9463472261)) (lf 135802505322647) (lf 24294309986) (lf 666609718516678668)) (node (node (lf 954848892909928580) (lf 999917870841004064) (lf 954848892909928580) (lf 954848892909928580)) (lf 6778593349) (lf 1941725) (lf 1130500274633703462)) (node (node (lf 53330676293661) (lf 118760813297752) (lf 53330676293661) (lf 53330676293661)) (lf 7449731143) (lf 3252619) (lf 7305586267904576503816)) (node (lf 1351106279510458404) (lf 794719) (lf 125358553464916) (lf 7010429357724455305228))) (node (node (node (lf 109960827576452) (lf 792716003158392854) (lf 109960827576452) (lf 109960827576452)) (lf 9224227824150620029082) (lf 1666396741098553394) (lf 138002266488852)) (node (node (lf 5972959255) (lf 999900283352629284) (lf 5972959255) (lf 5972959255)) (lf 113812943986883) (lf 3178785) (lf 1130534359763107882)) (node (node (lf 12013887651) (lf 111063962812486) (lf 12013887651) (lf 12013887651)) (lf 119311307530389) (lf 8264916049926136627228) (lf 6493992579054663139336)) (node (lf 3288719403) (lf 15101313244) (lf 109963377180726) (lf 101164465258508))) (node (node (node (lf 113261375897744) (lf 101165405175834) (lf 113261375897744) (lf 113261375897744)) (lf 106115691372703) (lf 958565) (lf 1130494776270176282)) (node (node (lf 1286173) (lf 111063023796262) (lf 1286173) (lf 1286173)) (lf 57730333745223) (lf 3227975) (lf 138002266882116)) (node (lf 127005875298467) (lf 1777753) (lf 109961632350236) (lf 882806691161735176)) (node (lf 16040452267) (lf 130307497435301) (lf 9150593976835685220424) (lf 7969669061156398088212))) (node (node (node (lf 1812127763) (lf 108863999754272) (lf 1812127763) (lf 1812127763)) (lf 106115624304824) (lf 1693419988264583256) (lf 138001460477984)) (node (node (lf 6375612447) (lf 891813893100847152) (lf 6375612447) (lf 6375612447)) (lf 119310502109321) (lf 3473755) (lf 5534689829625983565832)) (node (lf 1333122667527831560) (lf 136904298930389) (lf 136350985551916) (lf 111059801866248)) (node (lf 12550824099) (lf 131407143297191) (lf 137997836353544) (lf 828753600833699860))))) (node (node (node (node (node (lf 548899) (lf 891813891221798932) (lf 548899) (lf 548899)) (lf 34638307581975) (lf 1108012517094375590) (lf 134702523547656)) (node (node (lf 10403111059) (lf 891820483057057824) (lf 10403111059) (lf 10403111059)) (lf 13356277955) (lf 1121531563521802424) (lf 16845176864)) (node (node (lf 6375596055) (lf 96764003221552) (lf 6375596055) (lf 6375596055)) (lf 1687755) (lf 3490145) (lf 828743704423596040)) (node (lf 102815948431523) (lf 136354476007636) (lf 1523770) (lf 8191327221019652587528))) (node (node (node (lf 11074117765) (lf 747680004065984534) (lf 11074117765) (lf 11074117765)) (lf 9076653869361651826838) (lf 1957999) (lf 134702523580428)) (node (node (lf 450583) (lf 909818395200110628) (lf 450583) (lf 450583)) (lf 125908377215173) (lf 3514795) (lf 138002266636326)) (node (node (lf 2885984291) (lf 118759604682840) (lf 2885984291) (lf 2885984291)) (lf 14966972615) (lf 3187075) (lf 693629111553441800)) (node (lf 103915460059277) (lf 123160269275294) (lf 136354475212896) (lf 7969660049559096819724))) (node (node (node (lf 85771571798148) (lf 101165136936982) (lf 85771571798148) (lf 85771571798148)) (lf 12685107373) (lf 2023651) (lf 1130494776001740822)) (node (node (lf 5972959241) (lf 8191327236412815376420) (lf 5972959241) (lf 5972959241)) (lf 126457260597442) (lf 3195179) (lf 16443179088)) (node (node (lf 125905692565667) (lf 972886378143219782) (lf 125905692565667) (lf 125905692565667)) (lf 121510330671253) (lf 125354795368476) (lf 738665112659066888)) (node (lf 4228243499) (lf 843875) (lf 123157785346106) (lf 828755799320117260))) (node (node (node (lf 2214731785) (lf 972867685371379744) (lf 2214731785) (lf 2214731785)) (lf 864796144299327646) (lf 8121147495) (lf 1130511268944838682)) (node (node (lf 86322065875085) (lf 1071957877524906022) (lf 86322065875085) (lf 86322065875085)) (lf 44535120437257) (lf 3178833) (lf 1130534361642156102)) (node (lf 1035927981531652258) (lf 8120967257) (lf 136349911810076) (lf 101164197412872)) (node (lf 11215908654132681342992) (lf 1099008066820014244) (lf 9150593983432754987092) (lf 7969687075554907602964)))) (node (node (node (node (lf 1335443) (lf 999900282278887444) (lf 1335443) (lf 1335443)) (lf 101717107957911) (lf 8121032807) (lf 1130512367248523272)) (node (node (lf 14161240211) (lf 107759119400992) (lf 14161240211) (lf 14161240211)) (lf 13624729795) (lf 3113076) (lf 134702523777060)) (node (node (lf 14966579355) (lf 107764488405060) (lf 14966579355) (lf 14966579355)) (lf 22280798276) (lf 3178857) (lf 7969660047360073564168)) (node (lf 102266125508770) (lf 2834526) (lf 116561655005256) (lf 5682263784414951669772))) (node (node (node (lf 13221798021) (lf 82470351667222) (lf 13221798021) (lf 13221798021)) (lf 136352328261814) (lf 131407076245678) (lf 1130485979774369812)) (node (node (lf 12215050386) (lf 747687705076613156) (lf 12215050386) (lf 12215050386)) (lf 954873085387358340) (lf 3211535) (lf 1130534359494672422)) (node (node (lf 11208532131) (lf 7969885260326791331908) (lf 11208532131) (lf 11208532131)) (lf 12396644407632502259728) (lf 3416479) (lf 891787497707929608)) (node (lf 6936768500368374268044) (lf 53332689952801) (lf 1867876) (lf 6124994649384040972300))) (node (node (node (lf 1216014783430770704) (lf 972859989864153110) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12684992669) (lf 2056403) (lf 138001058545686)) (node (node (lf 102815008792731) (lf 828759099599880230) (lf 102815008792731) (lf 102815008792731)) (lf 44535120453701) (lf 3359031) (lf 16443179112)) (node (node (lf 1026915284114751620) (lf 130855440597096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9003002017000365523092) (lf 8264961085922410414108) (lf 7969741112153366380552)) (node (lf 7449600047) (lf 15504007363) (lf 109964048269376) (lf 101164465651724))) (node (node (node (lf 5436088337) (lf 972868784883023904) (lf 5436088337) (lf 5436088337)) (lf 1581121) (lf 974903) (lf 1130525562596212762)) (node (node (lf 990878240020267148) (lf 1071967773129556006) (lf 990878240020267148) (lf 990878240020267148)) (lf 57730333810761) (lf 3391829) (lf 138004682850414)) (node (lf 3288653833) (lf 53332287332425) (lf 116559775957036) (lf 7969876220142187741192)) (node (lf 11879686289) (lf 57731273252903) (lf 126458870415456) (lf 891794094777696276)))) (node (node (node (node (lf 872488965) (lf 891794095449096212) (lf 872488965) (lf 872488965)) (lf 101717107859607) (lf 8121032777) (lf 1130525561388253192)) (node (node (lf 117108525670547) (lf 118753162035232) (lf 117108525670547) (lf 117108525670547)) (lf 15235375299) (lf 2007277) (lf 1103500666968145956)) (node (node (lf 999903581552459926) (lf 108864000032838) (lf 999903581552459926) (lf 999903581552459926)) (lf 6376005711) (lf 3309935) (lf 6124994647185017716744)) (node (lf 26941055131661) (lf 14832803997) (lf 136352864600136) (lf 6272559594774731063308))) (node (node (node (lf 109960827576452) (lf 7231871356900223533078) (lf 109960827576452) (lf 109960827576452)) (lf 105015911211163) (lf 15973843120) (lf 134702523645972)) (node (node (lf 1543675913) (lf 7969786163542802956324) (lf 1543675913) (lf 1543675913)) (lf 1630279) (lf 3326223) (lf 1130512369530224682)) (node (node (lf 11476983971) (lf 972885277557784644) (lf 11476983971) (lf 11476983971)) (lf 1531287650886656068) (lf 3383707) (lf 999873890375434248)) (node (lf 8707709974640019669132) (lf 123710025212121) (lf 7379535399074901999670) (lf 7969687071156861091852))) (node (node (node (lf 1433759) (lf 972862187813208090) (lf 1433759) (lf 1433759)) (lf 11732417495893935505438) (lf 1728691) (lf 137998776270870)) (node (node (lf 102265185861787) (lf 855785095410728998) (lf 102265185861787) (lf 102265185861787)) (lf 48933703852103) (lf 3350935) (lf 1130525565012131902)) (node (lf 1368103) (lf 6375923735) (lf 8265042150715703230492) (lf 792708306576998408)) (node (lf 16040468655) (lf 13134604255219359170628) (lf 8486457146985404858440) (lf 828744804740546580))) (node (node (node (lf 11879456905) (lf 96762392346656) (lf 11879456905) (lf 11879456905)) (lf 175926222913568) (lf 2039929) (lf 138000118136864)) (node (node (lf 1302559) (lf 999890383721447462) (lf 1302559) (lf 1302559)) (lf 119310502125765) (lf 3359067) (lf 5682227753418909384712)) (node (lf 7046832165) (lf 66526963769417) (lf 8265006130714777223212) (lf 7969885227341442498568)) (node (lf 12550856883) (lf 127008828350631) (lf 1130480481410842632) (lf 7231862348601457147924)))) (node (node (node (node (lf 10000343173) (lf 1071967771921596436) (lf 10000343173) (lf 10000343173)) (lf 7010591510958326464662) (lf 24294211626) (lf 1103463281961631756)) (node (node (lf 116558702747794) (lf 118754235842592) (lf 116558702747794) (lf 116558702747794)) (lf 6778691653) (lf 1941693) (lf 134702523793446)) (node (node (lf 6510092321) (lf 13557497960) (lf 6510092321) (lf 6510092321)) (lf 7449862223) (lf 3408249) (lf 909809597227909128)) (node (lf 97318390292645) (lf 778319) (lf 126458065109076) (lf 7231790286609372577804))) (node (node (node (lf 1155085) (lf 7969786155846221561878) (lf 1155085) (lf 1155085)) (lf 9224227824150619963546) (lf 2023669) (lf 137998642053140)) (node (node (lf 5972877321) (lf 101166076461092) (lf 5972877321) (lf 5972877321)) (lf 127007083520195) (lf 3162407) (lf 138002266718256)) (node (node (lf 15235113123) (lf 1071967775277039686) (lf 15235113123) (lf 15235113123)) (lf 117112149942421) (lf 100066027552796) (lf 828752500516749320)) (node (lf 3288719399) (lf 15101313240) (lf 136351656640566) (lf 111060069908492))) (node (node (node (lf 1187857) (lf 999900282681540634) (lf 1187857) (lf 1187857)) (lf 105015911309487) (lf 958549) (lf 1130496975293464602)) (node (node (lf 18143888236565) (lf 101166210482214) (lf 18143888236565) (lf 18143888236565)) (lf 48933166964745) (lf 3342663) (lf 1130525565414785092)) (node (lf 100067236438178) (lf 6510288981) (lf 8486511165991677591580) (lf 891813890416492552)) (node (lf 12819226791) (lf 1099008066820260036) (lf 123158724870216) (lf 675621314945531924))) (node (node (node (lf 10134659219) (lf 12348686368) (lf 10134659219) (lf 10134659219)) (lf 106115624304816) (lf 1693419988130267224) (lf 138001997414432)) (node (node (lf 2080595991) (lf 101166881570864) (lf 2080595991) (lf 2080595991)) (lf 118760746303684) (lf 3490139) (lf 5682263782215928414216)) (node (lf 1400875) (lf 136903762026697) (lf 109963377180726) (lf 111059802062856)) (node (lf 12550824083) (lf 135805189808295) (lf 1103472077786349576) (lf 909818394126368788))))) (node (node (node (node (node (lf 1204357) (lf 111063023648788) (lf 1204357) (lf 1204357)) (lf 65425170161703) (lf 1108016365720617126) (lf 138001058430984)) (node (node (lf 12013723795) (lf 111063828299808) (lf 12013723795) (lf 12013723795)) (lf 13624713411) (lf 1121531563521802424) (lf 138004682096672)) (node (node (lf 6375858207) (lf 891820490707484740) (lf 6375858207) (lf 6375858207)) (lf 1663170) (lf 3514795) (lf 7305577260705321746440)) (node (lf 837765199746654370) (lf 136354006204616) (lf 116561118134336) (lf 972852293282758664))) (node (node (node (lf 13221601413) (lf 101165136347158) (lf 13221601413) (lf 13221601413)) (lf 9076653868811560468630) (lf 1648378493358686254) (lf 1130512367516958732)) (node (node (lf 100615985488019) (lf 747687703466000420) (lf 100615985488019) (lf 100615985488019)) (lf 125907571875973) (lf 3178765) (lf 137999850012710)) (node (node (lf 2886000675) (lf 122058139566174) (lf 2886000675) (lf 2886000675)) (lf 16040714439) (lf 3219847) (lf 738665108095631368)) (node (lf 130303739125901) (lf 123160269275294) (lf 1835104) (lf 8191020978444014092300))) (node (node (node (lf 94567664820356) (lf 882787995705966614) (lf 94567664820356) (lf 94567664820356)) (lf 12685107357) (lf 2023635) (lf 1130496975025029142)) (node (node (lf 1269787) (lf 972867686445547556) (lf 1269787) (lf 1269787)) (lf 126457663258823) (lf 3309867) (lf 16845832272)) (node (node (lf 125905692565637) (lf 999907975907491910) (lf 125905692565637) (lf 125905692565637)) (lf 9003002018649834406084) (lf 126454307012636) (lf 6494001586253917896712)) (node (lf 7449468971) (lf 15504023779) (lf 125356808634426) (lf 828759097855049740))) (node (node (node (lf 3288473609) (lf 90166933094432) (lf 3288473609) (lf 3288473609)) (lf 864796144299262110) (lf 991351) (lf 1130512368456482842)) (node (node (lf 103914386137229) (lf 909835987520634918) (lf 103914386137229) (lf 103914386137229)) (lf 57730333745221) (lf 3244369) (lf 16845979728)) (node (lf 3288653861) (lf 794713) (lf 100067101294636) (lf 7305793433487435923464)) (node (lf 11879702701) (lf 1892455) (lf 123159530176596) (lf 738671705165398036)))) (node (node (node (node (lf 1597587) (lf 101165002719252) (lf 1597587) (lf 1597587)) (lf 105015777091751) (lf 7047274569) (lf 138002266390536)) (node (node (lf 7748434236364146507923) (lf 108857020432416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14161600707) (lf 2056429) (lf 1130512369127571492)) (node (node (lf 12819095703) (lf 108863999836230) (lf 12819095703) (lf 12819095703)) (lf 22280699916) (lf 3391851) (lf 8191020976244990836744)) (node (lf 102266259726498) (lf 2834458) (lf 123158724870216) (lf 666609712812425228))) (node (node (node (lf 1122313) (lf 738672807629848598) (lf 1122313) (lf 1122313)) (lf 16644513974) (lf 16040960177) (lf 137998641659924)) (node (node (lf 12215107735) (lf 828755800930730020) (lf 12215107735) (lf 12215107735)) (lf 1026930679425286276) (lf 3244303) (lf 1130500274902138922)) (node (node (lf 11476967587) (lf 891820485338775620) (lf 11476967587) (lf 11476967587)) (lf 14295916739) (lf 3441021) (lf 111059801473032)) (node (lf 8707709976289488486564) (lf 1585320401457315920) (lf 136354877866086) (lf 6051225687487578062860))) (node (node (node (lf 1302673) (lf 738675003700281370) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 2056371) (lf 1130507970141470742)) (node (node (lf 102814874558611) (lf 792724799251415078) (lf 102814874558611) (lf 102814874558611)) (lf 48933166964805) (lf 3244351) (lf 1130512370872401982)) (node (node (lf 125355399856260) (lf 118754235842640) (lf 125355399856260) (lf 125355399856260)) (lf 9003002018649834291348) (lf 7379562406379015110684) (lf 8191102041038283653128)) (node (lf 11879702699) (lf 15504007331) (lf 8486511185782886891584) (lf 999900281742016524))) (node (node (node (lf 5436219409) (lf 999890383049900064) (lf 5436219409) (lf 5436219409)) (lf 35738356162593) (lf 16712130791) (lf 134701180551200)) (node (node (lf 990895282651873428) (lf 972868784883367974) (lf 990895282651873428) (lf 990895282651873428)) (lf 48933703852041) (lf 3473749) (lf 138003608223824)) (node (lf 7046832167) (lf 66526963769429) (lf 123156845821996) (lf 882780300735184904)) (node (lf 12953460881) (lf 61029808136231) (lf 136354475212896) (lf 81369229426708)))) (node (node (node (node (lf 1409392645) (lf 891794097059708948) (lf 1409392645) (lf 1409392645)) (lf 135802102669479) (lf 13282196222757368004680) (lf 137997836943368)) (node (node (lf 117108525670533) (lf 122052099571744) (lf 117108525670533) (lf 117108525670533)) (lf 1613893) (lf 2007261) (lf 137999715991588)) (node (node (lf 4362346525) (lf 1071965575314260038) (lf 4362346525) (lf 4362346525)) (lf 7449747535) (lf 3482023) (lf 6493929528659879837704)) (node (lf 24741897609229) (lf 123160135106716) (lf 1638472) (lf 6493920523659648335884))) (node (node (node (lf 13422895236) (lf 747680006884605974) (lf 13422895236) (lf 13422895236)) (lf 102816351084699) (lf 1949872) (lf 1130507970007253012)) (node (node (lf 5972877333) (lf 792723701350400036) (lf 5972877333) (lf 5972877333)) (lf 6912811079) (lf 3195163) (lf 138002266669098)) (node (node (lf 12013854883) (lf 107759119499332) (lf 12013854883) (lf 12013854883)) (lf 1531287650886656020) (lf 94568469331996) (lf 74773770272776)) (node (lf 8707709976289488437388) (lf 123709958095064) (lf 102266795671606) (lf 738667307118886924))) (node (node (node (lf 1695903) (lf 828753601236353050) (lf 1695903) (lf 1695903)) (lf 11732412989545260630046) (lf 9224480056518695862450) (lf 1130525562327777302)) (node (node (lf 102265051635858) (lf 882806693175001126) (lf 102265051635858) (lf 102265051635858)) (lf 57729796874311) (lf 3375425) (lf 138001460822078)) (node (lf 6912663591) (lf 7986536471) (lf 8486403079600620503068) (lf 7969786148149640167432)) (node (lf 11745452199) (lf 13134604253569890156580) (lf 9150539933640156676168) (lf 7305586274501646270484))) (node (node (node (lf 96766755176584) (lf 972874282441244704) (lf 96766755176584) (lf 96766755176584)) (lf 106115691389105) (lf 13872496543863466164312) (lf 16443179040)) (node (node (lf 2214846487) (lf 8781650069469870669862) (lf 2214846487) (lf 2214846487)) (lf 110514274869385) (lf 3391835) (lf 630578716770140168)) (node (lf 7046733833) (lf 8120967257) (lf 8486403088396713525292) (lf 8191246156226359771144)) (node (lf 12282388643) (lf 135805726941383) (lf 1130484879457419272) (lf 738671708118220820)))) (node (node (node (node (lf 11074084997) (lf 972858889278717972) (lf 11074084997) (lf 11074084997)) (lf 9076653869361651925158) (lf 1941733) (lf 1130484879725854732)) (node (node (lf 116558232961156) (lf 122052770775072) (lf 116558232961156) (lf 116558232961156)) (lf 117111478853827) (lf 1810621) (lf 138001058676774)) (node (node (lf 87046201075363972919820304) (lf 118759604551760) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13893198023) (lf 3424633) (lf 675614716265152520)) (node (lf 97318390292621) (lf 15034212558) (lf 136353669906516) (lf 7305577262904345001996))) (node (node (node (lf 3020136461) (lf 101165136740374) (lf 3020136461) (lf 3020136461)) (lf 9224218816401005428890) (lf 2007267) (lf 137998775877654)) (node (node (lf 2214764553) (lf 882795692287361060) (lf 2214764553) (lf 2214764553)) (lf 127007486189767) (lf 3227943) (lf 134703329247300)) (node (node (lf 8338730055520019054755) (lf 972886377069412422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510599237829) (lf 105563585773596) (lf 738665111048454152)) (node (lf 4228259887) (lf 15101296856) (lf 7379562422871689527354) (lf 972854491231813644))) (node (node (node (lf 1140957193) (lf 747687700647411744) (lf 1140957193) (lf 1140957193)) (lf 105015911309471) (lf 2040053) (lf 1130500273828397082)) (node (node (lf 18143888236557) (lf 972878685722574886) (lf 18143888236557) (lf 18143888236557)) (lf 57729259986953) (lf 3440973) (lf 138002266898502)) (node (lf 126455515504802) (lf 5973385289) (lf 123155772080156) (lf 101164197216264)) (node (lf 16040452263) (lf 1099008066820260004) (lf 126457259802696) (lf 6051225691885624573972))) (node (node (node (lf 10403094675) (lf 118759604551712) (lf 10403094675) (lf 10403094675)) (lf 106115490054320) (lf 136905775325369) (lf 16845979680)) (node (node (lf 4228112411) (lf 999900284157935664) (lf 4228112411) (lf 4228112411)) (lf 110514207752328) (lf 3318163) (lf 666607513789169672)) (node (lf 3959791659) (lf 136904298930377) (lf 116560447045686) (lf 972852292208951304)) (node (lf 837769598262853778) (lf 1108016365720846534) (lf 1130494775062216712) (lf 747678907372978196))))) (node (node (node (node (node (lf 1335429) (lf 101165002522644) (lf 1335429) (lf 1335429)) (lf 11437512784544503578646) (lf 57731273498697) (lf 1130507969201946632)) (node (node (lf 14161207443) (lf 107757508788256) (lf 14161207443) (lf 14161207443)) (lf 14161584323) (lf 136905573990584) (lf 1130494776941264932)) (node (node (lf 10671579287) (lf 111063829250116) (lf 10671579287) (lf 10671579287)) (lf 13826089154) (lf 3424613) (lf 909808497716264968)) (node (lf 95669055742114) (lf 136354476007624) (lf 125357211287616) (lf 999873891047030792))) (node (node (node (lf 11074183301) (lf 82468741054486) (lf 11074183301) (lf 11074183301)) (lf 136902151184567) (lf 16040911055) (lf 138002266423308)) (node (node (lf 100066162565266) (lf 7969741127546529169444) (lf 100066162565266) (lf 100066162565266)) (lf 125908377182341) (lf 3293453) (lf 1130525563401519142)) (node (node (lf 3422871587) (lf 130854232637544) (lf 3422871587) (lf 3422871587)) (lf 16040845519) (lf 3375485) (lf 747672307484590088)) (node (lf 103915728511141) (lf 14966964382) (lf 126459138850916) (lf 666609717644263436))) (node (node (node (lf 94568470151309) (lf 82470352060438) (lf 94568470151309) (lf 94568470151309)) (lf 12953559213) (lf 2023603) (lf 1130500273559961622)) (node (node (lf 3959660571) (lf 999889284209819684) (lf 3959660571) (lf 3959660571)) (lf 126457663250626) (lf 3457325) (lf 134704671424600)) (node (node (lf 94569074278532) (lf 8781650087062056714310) (lf 94569074278532) (lf 94569074278532)) (lf 9003002018649834406036) (lf 136349911810076) (lf 828753600028393480)) (node (lf 4228243495) (lf 15369789635) (lf 136351925076026) (lf 855785093665898508))) (node (node (node (lf 5435957257) (lf 101166210138144) (lf 5435957257) (lf 5435957257)) (lf 864796144030826654) (lf 8121147447) (lf 138002266538010)) (node (node (lf 121506572181645) (lf 8191246172719034187814) (lf 121506572181645) (lf 121506572181645)) (lf 48933166948361) (lf 3342673) (lf 138003609108574)) (node (lf 2617548809) (lf 729161) (lf 105564659515436) (lf 909834885995724808)) (node (lf 12953460911) (lf 61029942616135) (lf 126458065109076) (lf 747678904554356756)))) (node (node (node (node (lf 1597603) (lf 909831588266098708) (lf 1597603) (lf 1597603)) (lf 105015777091735) (lf 8121032805) (lf 137997836746760)) (node (node (lf 1220629) (lf 108858631045152) (lf 1220629) (lf 1220629)) (lf 15235342531) (lf 2056413) (lf 138002266619940)) (node (node (lf 14966579351) (lf 972886383511928902) (lf 14966579351) (lf 14966579351)) (lf 1695823) (lf 3457387) (lf 666607518621007880)) (node (lf 1417261) (lf 15101305045) (lf 125357748158536) (lf 6051198665889813790732))) (node (node (node (lf 598025) (lf 7969732112650693017622) (lf 598025) (lf 598025)) (lf 16644571321) (lf 1949932) (lf 1103472078591655956)) (node (node (lf 100066162565266) (lf 828759099465662500) (lf 100066162565266) (lf 100066162565266)) (lf 1026937276495052932) (lf 3260687) (lf 1130507971483648042)) (node (node (lf 12013838499) (lf 111063828398148) (lf 12013838499) (lf 12013838499)) (lf 14295916691) (lf 3473789) (lf 74772159660040)) (node (lf 8707655931444491223180) (lf 1585320401457315872) (lf 1884262) (lf 6125012663782550487052))) (node (node (node (lf 1433745) (lf 747682203089240090) (lf 1433745) (lf 1433745)) (lf 35738356244535) (lf 1859795) (lf 1130512368188047382)) (node (node (lf 837756402579759250) (lf 7969786164642314584102) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729259987013) (lf 3277119) (lf 138002266832958)) (node (node (lf 1026915284114751620) (lf 122052770775120) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6376071239) (lf 8486367050803601473564) (lf 747672311913824264)) (node (lf 11879702695) (lf 1035953273856082082) (lf 123158187999296) (lf 891789699013197836))) (node (node (node (lf 9731940489) (lf 91266444738592) (lf 9731940489) (lf 9731940489)) (lf 175926223028272) (lf 16712130743) (lf 137999715434528)) (node (node (lf 990895282651873420) (lf 91266445082662) (lf 990895282651873420) (lf 990895282651873420)) (lf 57729796874249) (lf 3490133) (lf 138003608305758)) (node (lf 7046750217) (lf 66526426865737) (lf 136350985551916) (lf 909835985507368968)) (node (lf 864788446912544912) (lf 131407143526599) (lf 136354877866086) (lf 972858889278324756)))) (node (node (node (node (lf 2483134469) (lf 111060607172628) (lf 2483134469) (lf 2483134469)) (lf 105015642841239) (lf 7449894955) (lf 1130534357481406472)) (node (node (lf 85771907383428) (lf 6979977248) (lf 85771907383428) (lf 85771907383428)) (lf 5704851525) (lf 2007229) (lf 1130496976098770982)) (node (node (lf 6509830173) (lf 13557497936) (lf 6509830173) (lf 6509830173)) (lf 6375989319) (lf 3359091) (lf 828744803935240200)) (node (lf 26941055082509) (lf 1826911) (lf 123159530176596) (lf 828743704692031500))) (node (node (node (lf 13422952585) (lf 7969741119849947774998) (lf 13422952585) (lf 13422952585)) (lf 9224227824150620029098) (lf 1933488) (lf 1130512368053829652)) (node (node (lf 2214780937) (lf 101166076264484) (lf 2214780937) (lf 2214780937)) (lf 12027736546106405347394) (lf 3293467) (lf 1130525563669954602)) (node (node (lf 15235080355) (lf 972885278631592004) (lf 15235080355) (lf 15235080355)) (lf 119311307530437) (lf 7084324429206577840156) (lf 6125057697579801018376)) (node (lf 1433647) (lf 123709958095064) (lf 7379562420672666271798) (lf 747674506507845644))) (node (node (node (lf 1695919) (lf 855785094605422618) (lf 1695919) (lf 1695919)) (lf 106115691405495) (lf 991349) (lf 137998776467478)) (node (node (lf 102265185853586) (lf 891813892429758502) (lf 102265185853586) (lf 102265185853586)) (lf 44535120453641) (lf 3408193) (lf 1130534361105285182)) (node (lf 10847144912193109418018) (lf 1540295950055702598) (lf 9150485866255372320796) (lf 792708308187611144)) (node (lf 12819226795) (lf 125909316706469) (lf 116561655005256) (lf 675621313334919188))) (node (node (node (lf 1204243) (lf 104465953177632) (lf 1204243) (lf 1204243)) (lf 106115557171377) (lf 1693419988264583272) (lf 16845832224)) (node (node (lf 4228128799) (lf 828759099868315690) (lf 4228128799) (lf 4228128799)) (lf 119310502125705) (lf 3440987) (lf 909804099669688328)) (node (lf 7046832137) (lf 123709622493385) (lf 123156845821996) (lf 891787499989942280)) (node (lf 12282388627) (lf 135805726941351) (lf 1130485978969063432) (lf 7969732111551181389844)))) (node (node (node (node (lf 13221568645) (lf 999880487445594132) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651925142) (lf 1941677) (lf 1130485979237498892)) (node (node (lf 954848892909928580) (lf 6494001601647080685604) (lf 954848892909928580) (lf 954848892909928580)) (lf 125907571876035) (lf 1126034063100707004) (lf 1130507971215212582)) (node (node (lf 1335331) (lf 12348883024) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 3449251) (lf 7969669054559328321544)) (node (lf 130304007577771) (lf 123160269275294) (lf 1736788) (lf 909808497984700428))) (node (node (node (lf 9887652997286160605188) (lf 972878684648833046) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 9224227823600260169882) (lf 2007219) (lf 1103472078725873686)) (node (node (lf 5972959253) (lf 891802893152731172) (lf 5972959253) (lf 5972959253)) (lf 113263121064130) (lf 3309863) (lf 138001998348358)) (node (node (lf 1351717) (lf 999907975236288582) (lf 1351717) (lf 1351717)) (lf 121510599237781) (lf 109961632350236) (lf 7969732104954111623176)) (node (lf 7449485359) (lf 6913040483) (lf 8486403096093294919738) (lf 828752500785184780))) (node (node (node (lf 2214731789) (lf 101166075904032) (lf 2214731789) (lf 2214731789)) (lf 7084410014100092207262) (lf 2007269) (lf 138001058578458)) (node (node (lf 15944730714125) (lf 999900283486847014) (lf 15944730714125) (lf 15944730714125)) (lf 48933703852101) (lf 3457357) (lf 138001997496390)) (node (lf 126456052375714) (lf 8120901717) (lf 125354795368476) (lf 972878683709308936)) (node (lf 16040583343) (lf 1099004218327990436) (lf 136352864600136) (lf 6125012668180596998164))) (node (node (node (lf 12013707411) (lf 122058139484192) (lf 12013707411) (lf 12013707411)) (lf 1597507) (lf 136905708437720) (lf 16844980256)) (node (node (lf 6375596059) (lf 101166881767472) (lf 6375596059) (lf 6375596059)) (lf 118760746303624) (lf 3375457) (lf 6051198663690790535176)) (node (lf 10994520702001000833058) (lf 1117015867454554312) (lf 125356540198966) (lf 999873890375827464)) (node (lf 1499191) (lf 1108016365720846502) (lf 1130496974085505032) (lf 792714903646765076))))))
set_option maxRecDepth 524288 in
private def p15927 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1124220840312ea1ba2264c6cf12ea1b3220bc643021a105c0e38a28882f190c086869f038606f434b869903161aa40ba86868403190c0868201082e07240e5869e882f1aac0e386d68403080402a86ea840319fc32b82010d4e105c18c84c789921b9a20bc0f300aa012c256851909b21b9c4ba83070dc209fc14283ed040b1ab436d42018cfe03cc18d84170402012c256851909b20814351805302d6059c3444201882e038c100865902d6197220bc31b0cfe038c0798055082e199c0258975060e12b44e7866504fe0a1428c866309b21ab220bc201082e19c40b38a2c882f0c6c33f80f3009612b428c84d9040208142548523094a014c24486b5031228640c785b50c4d081602a805309120c1c007827f050a06343588697040a17ca100c31b0cfe03cc02584af0a22133c321810d00aa0c0c100420587da1ab2100c0f30d9e08c412a84170d4617c41028201098d190e37186428caf1b8c08786438c8605bc32b4a01863228c24f8ca2f009526fe08886788dc728ac5124681831e05fa337c04b0952148c1ce84e307520caa316c1e904f5188611882508b6b004c06e803e81c716d45138a2500aa014c34086e313f2289c4df8a27021226ac07984890cfe280405b867901c618b40e1801300fa012c06a84a901b2148c252803f031e06544f8866e81c71884071862c93e304ac4f881468d03289c0858680946b0fe42154a25816e19c2371c31b062e1b8c21583f906061b7235cc1cb0d7119fe03180670cfd288e05b867c937f02dc33946ad85a20ada323c3e502b918f61d5832a8b6b042c08489ab01e61134220848902a608943568a2b0c7a193432a8063038e26fc3238a230096187c25480130a4612940b386410316191451280d501b200fc0be85b48c8f26ac515816b0c8d1a0605b868094670c6c3714a318cfa25d433d4a2b82de28aa517c4af0a22133a516c673031619ba515c0b70d051ab63568a26945305bc36a4a27935601541818650944b26ac02a800d060e1942511c9ab0c7a038c05e862a937f0c5c32889750c9d1ab60848203016e19e2344c4890d1226fc3564a1f80f6287a510c1d30855062e096818a943f043c0544a1d825a06c250dc07b135d136e26984da943312240ce81889397272c0254a17825a051a50ac4ab00950e86025832b074212a2509c1d3085d062e244819b031528060598a009423077421849c582562712507c10d014d283611880c8941708c40bf4a09873217a2503c1d104c927c6248848f09120014013802313e128160da81b3140707340c649f9891227e24eec4a300fa26ac4ee862b140302f431e49ff8d0602dc32b49fd803625da4fdc1e9028d131614182be894f131427e84a6808301c40d4804093f304cc0ea818c93ef073c0ad447788ee27d6245851b0a5614a24f9c005003227c607880d493df0134250437180f602aa19ac45706e20cd24f6c1cf133d27ae244827504c113d629584f48a3b147c28e49e98962012a4f3c661135619324f2c9ab0cbd13ae29584ea93c70c1c36749df8912277a4f0c10904d1277e0c581890016014c25149ab820e26aa071c48900fa038c06a49dd816e02cc31646a1862e1a824edc489021a083c13449d980fa26d24d2c04d1349275e2468436935f04344d745f38d6a25d435940658a3212f2030c06500c217ca4eac10d041e02b24e9c60d12ea182a350c6a312ea1a824e8c05504d1273e32c866707da25d433244c78872122c26385168083008c02049cd8a4a130a4e5c4a90a4612924e4c4ad0095271e28c84d8899325d437044a1803600c20f1c04b0962078c25084c8938b076c106815a9387122413a820d04c112ee29184ba938312442468489036206d40eb89bf825a06324dec31f074d26ee24480d2937301340f749b780de00c24dac109094526ce03d80a69363128425f450d8a561432375c3030dd526be10780a6935b12fc02584a1096126ae24489a682a3075c0c441498292001c0a849a985f200d24d3c08301ad269601080408dc70c5c37189750dd5268e026804f04d126860ed899f8256056a4cec48d085d266e14182c29333002400781468a4f149c24544a38912035a131c323074d0986131805304c111fe02a8264826f04d409b845488f311741bd847e866b0cd42778479094614824cbc469056a0d5a4cac46f08ba089c24149938262004226ac11b04e1132e26a85330995264622b8478840f028c103498f805e0d9c38f44e989d213ce29984f2931b117423f498b83da079c02c4989801600341e749878492127a4c2c1d5030d260e221843d06f211fa4c0c45f07b612641a2497f800a0034155497d825e04b44b7497b847225bc096897983ae061a4bbc073006125d618e828b060d25ce4b9877d05aa1dca4b9c96b0f020b643b84971812e002c0a6423d8912090c11e496f891208f24b6c04d00a20e7a4b5c2eb05a61dda4b4c48b0a0e147c2964131825e04c422a4967863a0afa4b2c31f060d258e217843703a625861938058890b11b4242448788ba121a233c07300650e8629184e2873b0e8402a839c84df122c13785290a56135a1bac46706ea11e2263c5330a4d06660cc848b098e1454297495f811603424aec44f088a100c1fe895b83ba056a4acc45708260dcc23d4957865a0cbc0084955826607540b1495387320e2a23ac45708e9) (q (ReplayFast.packedGroup 6 0x19a053c99d014e12ac19282528957019c32886dd06a61b9a1cbc0010c19029e4ce80a704a7074c000860d018f01cc02c40a7818e029c0bfc6e500d619f201cc01f0071031e06381c303821a7a063c2530d5d029e187804b095212b425785230a32144427184bd099e1ad40538667061e0c9402584ab0a4a130c254852309c60c9c02881d303de063c06382310da219e436986cd0daa0b5431e40c782fe049435140a7818e07fc0288001014e0014018860c818f09ac1928327061e01441cb86210cb219a433580c70cc90e5e1928327061e014434f86d10da61b34063c001024a055c1f586830c7a1854164803680cf0c9c089400180ce00044ee4067818e0e5c000848903b609a410680670cbd0e5e4eb80c700ce0004226844109120744132826904ea279411040c793ae031c4ce4253838e1a5a063c0c700ce279c33084890002035c03e80b30c69031e0e980670002124424784890a26031c33489bb01ae01f42da8058818f144c03380010922123c2448253018e109433289bb01ae12c403e85b4818f19fc289811312ea094c06381c300ce00041cb8101098e1a8c37482ef09b1094e33f8513018e070c033831104a6040402584a90a46138c25983030dcd144e19080670002122433389ab01ae194403e80b30c71031e06389f90a2516d603880f08a27019c32d89ab0c8a122400080d700fa02cc31840c783a6000406381130566134c2f940c783a60c8406341018202041432a89ab0cd5062e35a818b0d1d139e07e80ff0da5131e18984c689b3012c254852309c605bc377863d0d05134e2448189099307ac02c44b582262672033c06700020e9c0338327133912c60e78058822711242208112884b077451a4397889211040e9842b04c6100a089c1d30225094e00083a684030c9c1d341c5809612c427e85130849047e372848f09120ee433e83ab0b85019e4ce80e300ce1b9a03bc2d7056d019e03381dd03a6015c18186bb02d61a8a033c077060601dc033800109121b3c132898b13ad01de033832506421b74129864c80cf038c0e281c300ee03fc10086510dca01e40338313009612a425584ad0a46149428c84e3096a130c26c84bd0192047c21583e509661b7451a86a3040604940ab411f8dca0c4c02883250dba0b5c08f839702fd01de10081c50386038c07f86e500ce0c4c02584a90a46138c03b84b30dba28d4351816f0dd112ce189806705ae0e6419540778dca019c07f8313009612b428c84d90956149426184b50002014419286dd05ae047c0bf8397019201dc054411f823e000c09282b70c8e1a8a1cbc0d9031e011c01e8626818f122435a89f9018d0806071820114461942100c20101c6094e36781df13b61b02102c48903b206340078321060d080611881c581c6122435a89f903b2031a089c4030855038e1908302818f0634351812d02ce1a3a000c67f01c60814000866512ea192a020c4b300950006102820100aa014c0008111021e031c020811312ea28d432880b70991044e08782050225031e06381c3038a1b3451a86d6818f27e435786b3146a134a020c0410002043c0888205040227e4079804b0956149425a80c712ea094c06480790ca1094e000825302220e5c11885b484a708044fc85f10ce5031e32786b30d9a01e450640418002043c0208253018e13265008684818f015418180b70ca10106000810f022208044fc82530082134c33140418002043c063820513ae03cc02584ab0a4a130c26484e712ea19f406380d9021e275c10089f901b6037405b862b0c3e010432044e781b219ec06d80dd0c6e189402089a50cae1a32264c20113f2139c3394253840a080402a8053146a044e33d80b70c9d0006000899d13ae080407181131386081402a8053146a1afa000c201040a19dc4fc85f301e6043426482310386012c33884ab0a4a12d426180c9000205fc0c780f3009612bc28884cf13ae0134029865304a519de02a80530cee28cc2634677946a1b8418986de8ce308044fc82050be6043426481c301e6012c2578511099e13240e1823104a6045451846638d5e071436b45b58b6a26fa102c205133919761a083808c83191430f8641134a195e09186808ca709ac0f7464d86a61942325c0e30ccd17c610089f9021e139e05b864489a7070c35c420580aa081418883030dc9081602a820506061ba2102c5f100aa014c21583e5040227e416e820509a60adc13f83070cf9134e07984d90a3212b402581c30ce5081602a80f3040227e4029842b07ca17c416e84d309ce192c19583a9040a136428c84ad0096070c1ce86b6840b0e74102464b89ce1bb408780b70ca5139e02a80f3040227e4071805308560f942f882dd09a609344eb8397022618f40ba86910d8a084c4f644d389ca139c28c84d309b212cc15b804b04fe070c18386b48c870eac1d045f18be21b5408689fe8be317c433c89d70402270c33b45f18be20e5c08885b5816e16d22f8c9d7040217c436989c30d9117c616e805500a610ac1f28643021a02dc2f8464380aa1b441d5832b09ca146426c82b704fe278a2f8c9d70402038c08989c30c95081602a86e712ea0c1c370827f050a08122dac6d3021e193220bc4a900950806100867100c6105c07986570d4e1a8402584a90a46138c35486a507560bbc1954201840205bc02a80530856) (ReplayFast.packedGroup 6 0x178a37ac037006a014400482be8de7051c1f046ef84ea099a376c0e101b61eca375c425093d1b8e37182e305d22502374c0d701d11b9e38c80b10e551b9617087708dbb0b5436e46e392520bbc49646e1883a19ea36fc2db05ba0b5c4a64439908a02dc443412982520bb41778942825324f41788940824f04a409384388dbb0b3c3b446b5878a0f72202c6b50e9d1006202844308011b6e22f86368db31b6437e86f101ba1bea36cc6d90dea037c39146d981c2036c37946d7883a0f6a13ec24703d209f236ac46f044e1202369c0b10e691b46210849e8d9f05940b387548d9b20bc39f80b710c51b2641b80b710d51b163af80b90e2d1b0605887168d7f1afc05b80bd0fa51afe3f480b310491aee38e80b10e111ae63b088410166202a35bc6b711e6239c1f388f48d6f1adc4a283e9128d1ade1f583ed12a11ad60b287568d6702dc05e87d68d63127c1c982aa8d5f21b4399816f11391ab6452816f0e791aae0b58167115d1aa60b3878089970f142014271899609c2353c44f08a604f2352c1f30d47090c11c46a1820e02a2287c3930689006600c850e8d3f007c4d44699864a0b0234bc051009e10aa348c285060d1a3e09b815a8d1b07040ab468980520ab4157834105fd143e037803289f3143c27c468781520892323c2410c8d16662a180910b311a162448241093d1a0e00d80348d030f041e9467f87220ee233ec49b093203bc2fac5f501d919ee1e283da8cf3101c1df83d306161384284462b87ba0f6c015862a8cef0a7c1528010895700142554673804a0122338c1970f85140e2368480875f140c1d7466f8fd21f8406e87968cd70ddc1a2446b8fca03743c7420788d6081a333c66710ad189631283328cd3037c3de46678f8e037443b466583aa04cc0ae413b839e197a09cc13902761152331c95306c60e64330c4f50a020eba32fc12b02b9196e19282c48cb307340c343d587820f5232bc0270139140e281848a8cab076c0ad465380560042328c3cb0c9f11c422a464d86320f9c15b40af820e020c057463d863a18f2325c0710089191e12b81f3046d19161c7849e814311bc240409b8142001404d4641889e0f6a31ec28b058118e620e84368c6f107424f463588ba0ac6125841f093d0aa61548009056118c6224849e8c570a141554627931a110c1ee462589de122a273c4e70a1e106a310c44f07ba0f6c015828705550eb628083ac8c3f0a8c4c0461787920f1c00844c983ca132230ac243093d184e0f484328c2327d44c8460f83ae08cc4f0460d800a051a305c28305e60afa304c0250085094e013814c84a306f413689e904a6094202fc7bb0612221202ec05f0e5a01743dd405f80c6017c37b40cf820e020c0674607804a01121fac10d01510fbe1f783f508a9181624d842e8c030e4c24f45ff851e0a3422a45fd85120aaa2fcc00b012d09de13b849e8bef07fc05645f58042011212fc10d03a209d4107825e8be7074c0f745f180e2008c0d480448b6b04442da42198432085c22a45c386460b1a2dac1df12c114ce19182c48a630a0c155452f801e0ab2296c45d093d14ae24d84368a5325f40a3452585060b1a291c02300850a0600e8030835f0fac14082b6835706bc24d81aa8a3f0434056428985120a1c22a40ff81fe105a28cc07b13de02a228bc07b0151088e01180448437086c22382228a2b009c4b84513891225ea03bc31100ed144601381468a0f0bb44b543d588b20f5223dc45708f50cce22d833287a711641e944f18a3e13c2282c51f0a0d13f629584fc882f148c20b45038a0a140a27dc50509f513be28284ee89c31414270450f8a2a143a26fc51509bd10e62998438891714c424544fd8a52122a273c52f09151366296848a8873145c21c44d388da11e2242c45d09090f7622f83dc8473122411c434788c20d1a1edc45f07b50f8e22f83e287bf117c1ef43e188be0f821a6c46106990d262308348868b11841a2434b88c20d2a240c45d0901120e22e8482847f122411f423b891208ea11bc489046d040607e810089a300044e944cf88da2632266c28b12cd119e00e8466898f000430b44c38002184a25fc0010c2112f6000860e896f000430544b580021822259c0010c0112be00085fe895b00042fe44a3800217e2248c0010bed0e6e00085f484c7000430340eb80021852074c0eb093a03a212ac39b13e20952129c4fd09a1012e02580010c1a128c1318491091e00c44db804d04a5128e03e89ef094512ae00682ae89531224501442580021812131c01b0922123c24489f284a703c44dd404b8096199a0bfc12b0299047e0268051074d012e4ce86cf0096047c0c589f901fa1ad4372817f0dba1ba40e1831105aa19ba08fc6cf009627e435a8231023e1b9a0c5c3250849044e0ec842a81930074019404b8096275a053c019136d012e333804b0d9d01e600e897680cf00644bb404b933a029c03380f300aa014c21583e50d461ba40e3804b0ca201e41018113046204940ab84bf097a13f428c867d096e133406481150c41044e0b4818a80971b9415980f300aa043c33e817f0dce131c02584a90a46138c31e82c905c2131436c40a780ce015425a4067933a019c0898325014d044e0e684d2814f019c0e68489031a044c0288397000e00c2033c0a7133a094c33080670201094e273806784c6))) (q (q (ReplayFast.packedGroup 6 0x9241358023083a117c0f383930d0a127c26f818f03d220a44e081b1028a050c025818d040a00d44178433036e131c259826309a20e8c18c80610202078a26fc41d0726095e22f8249093e112434289f907c2092407780f1136a1442097c451025e137a0f3c1e70492008c20e82570c1a07a40a184eb036118362f181e704fa195c0f3827d04ae008c07480d7009a041c06483890e3d09f6005860c84af09240fc81e904fa09ec12b822c93ff00ac1ed49f981de03c44da807d13b200a44b5804a83cf008c4fc899d083a1ad41ee83e3086e0f1c4bf81e7055610ac02a80290dd127e620e8023049220a40fc471f8e3e1fbc38580b70fb120a60f481b48e3f1cc438f80bd10511cc605880b30e611d4613a863889d709ec0ebc1d703190a5e27582970ea126d6007800b01ae26d402a89bb860e012a1fac22107ea0872325c9571375171e0ed815c804727e4325841d13fe008c0a383c907b5077e0ef842a8b77171c12785ba93f3192c20e89f907c527fe325864e93f306a421b49f588e2279c22a47518666167a355c7510e761aac45049f384421ac6043845484cb013c02682648c970094358864b0c7127c616a82ef0eb5279e0fa89f08ea3279c3a849f183ee0042358c6b1035218e24f7c42b086927b60ee815c8b1b0e642c646b1804a1ac24f3c17102ca1d1a358c24b083a117c1ee8449078e1ac24f2c98d13c7121c237822892b3035c32b80e88bdf0e4c4ab801101260d1a1b9c3730bbe10342f743738ba60ccc277852106df16944ac859486db164c1b68372852f167c14b859486db0dbc1b685da8ea3232c355875093c307f414449dd805202724edc07f01021152488c2b51221274e1c8849e8bab0c8c17f436186c20d9c2ea495185fe254401849cf809e013413349c387220ef23dec47107fd1c8e114848089b311b426c466187260d1a279c4570f790cb6227832d0cf10f2e1e5872283f316940fc85ab08b213ca27cc3650cc2254a20cc4f9083121062ff82c68c6f03b40778021013913a60ee868e89bf0f6c245c02b028d0d7604380aa83f3122c31b835d048a165c22d81f8891718dc2cf845b09e50ebe18f830286d7046c1d7435d8c6e09141b5858d0b2e0a5c1ae848b09d10dae2ca859f06d6137a38ec00700160272245c0c5091514a633b83da8a271c74106823689f7002c00783308917270c20e884107ba00ac29441f9891613ec1c680c5083a144c42081f903f619da276c41d0d69137e14b832906660c2c26f84ec8c9f10741f145e5800e003c15545dd852e1772289c9c30a260f722ebc45f078a193a2e9c40b0826174a1b9c5e506e6175a4e1c451079225e22c9c5930b460dac2ce49bf92e208da10dc0a904350eb619483ac93770e1c1a249b7808a03c24bec23912e307e40fd80108a4f117c24481f907921152279c52709e6254a1d6c399075a254a31bc393048a117c244863690db111419b898c8d0f095c0f9868690830f6c4be83e28cf3100c1ff8615864a0afa142c28506090f5620f861486eb0f541ba8679076b0e3c1bc83b48cf30c0c33c849912e119e61ea837506060c141488285068a0dec190899d052625d443686788cc7073c21843758b620c141488009001a003c181832100ae0f5433186131082061c32385a506ea146c27a89528cc70f544d486629357107c1ed46638b12169408d866292f325bc4bc823890830e3c33f88408c23115c30849a9871e0ee24d2c02b004e0d2a379c41d0de5267620e842e92d3117424481f308de1152309c41f0c250f561ea859e8d0325a434043d5933a107c20e83d489cf0a6c27346798b4a16ac2d786790b290f561ea8570933b25c4181498f800e27da1eac3d50b55261650984369303288421b497d88a2144a4bdc46f0c4b0e044c644e788b61892270c45d0d0913661be898c87ab0a6c22d848b09b2139c2708505061a06541ea49738d6a100421a873313d91bce00780090de525c6190842e8de70a4c14286f28847108c217496b850a0042442c885060d19e6194867892cf07a421b4961891207cc328495185f6007c17f494788be1856244861486eb0dd42c048418022025c420494380aa099a47ec2470a591ef623287bc905f014c02a882e875b13d41d648f5801a002404e48e7845e1a2a284c4ef0a112216149828507b520be417818c90ef041c04180d090e30f14436c46d07f921ae47d8871075623f2283c0a3131d04a6094850689d30e34274833290c700c417e44ff876213cc27f433581220cd242bc009029910ee21d849e88670c84219485388ae116c2ce409f80fa027a273c3c109cd21164fa847a8f7b0d8c3084679853219e236ec2dd0db91a860e18a0a8cd70e3c3354135826a1ef206ac0830d41034e24480d5001a034c02a83070212012a1bac45706e92106142834a906f013c0288187105f003c183480b8646182a1bbc37707791f86222898c8f8f073c0b047c3801600140a647bd8412057a3ddc45108051a36092868c8ddb009c04f43d585360f52334c6ed0cd2214a3d9c6bf0ebd1d5e1c7834688d311a423285ee8e9f0b5c371473388e20f141fe4129825225ca36fc96f0336144a283c1290f02141c3c241298dbe04a2391c3cd00211c7609989848e3314d40a085428df7107c0f742b187220ac237bc1cf02b90e860de806d0741178e1b0836506d2) (ReplayFast.packedGroup 6 0x1e72321c3130c85227e18a87a085ef1e3417b80b90f45217607b81bd082d194e1448652909b01cc3ca81730f4d209610987968fa3263c01946cb841a1e5a363c16d0f4d1b0e18887a08d7b01a43c6467592ea1e7a326c7a707430c4416a816d02e61e5c3c8878f138a1e343cc80f70d7a193413f83a10f3e0eac33a46bd82e61e3c3cb878d02da1e444e2879901ee01b40df8311138e272233ac9650f4919be3d3816900f21e3a324c6490ed60b5c499464985960b443be45a98b5219ba311c87d0e5202ec41246038176030406187d08ad7090c42645358a6a02442b545a3902e0c243cf435b8b4607a430181e90c46125422e822f0d8e0ef41ad46238cea029c34f86490c460c24361467588ba08ba2d1c5a308ba07a411781750d95192622e822f0d7918ce22e88e68b4707a432485a303d211744738461017a195c319464988ba227a2d1c45d03d208bc2d1885d00f6192405b867490bb168c0f4845d10b918ce22e822f0c65168e00281eb03d227021adc45d08c2168c1ad83630b39168e22e85a31295276619282c6938300c430145a386be168a301c45d045e180a44fc22f0ce921761178675017a18ca39dc73b117623840b387628e7721740b781690e75217645081750e8d213611e8109046d1d160488548825f04bc0a447398e6e1c9642e816f0e491cde0ba81690e4d10162028745113e1cdc2028745113e1ce23a2c40502e605d40b487448e6f05b439b47b985ae0b2c3b6403980e600e2335c073006d19a633487b88c830a8c320866a883310641c547dd888e11441fe46e385ba1b8a235c46b0fb91ed63da884d01be1f9244fc16f02ee05d444f47b781be1eda3ddc4470f7526e620f852c936b1264217456d8b4205042b6494b88c2165a49dc429086123fe238822491d721143e384308c031184125860091a30874110810d13e602a2297c0070a5d13ae08584ea880b2344202874291a323440b5816711692346455817111a104761d5811c91d3126424d80ee91cb003c0038245137d094e0958252907f126424e81b08de70e4c379475580520d122d4c83f0b521d52428c393069520fe07087548f5f038406d87ae83b307640c6483b907622ec47f816511c120ee41d817302d2232a41dc8af02da22823f7c29907a51f9e1bc898c8fc71f8c474893907da252a3f1c7e311ca0f9c47547e387d60fa449d47df8f621e423dcc7a30fc603743f747b18fbe03743f347558f72036c3d845a981be21422bfc1410b5115962bf81410ac91b1636280c3016e20fa38ac715018602dc41d47158e2a02e43aa421582c2057410a8136932304c41294987849203ba09cc13903091f6e05b87da93030ab40068096928f00144a34959821e02b20a7c02b00220a840a74947801a0ab248cc00f001a27822adc01d029a26ac0a3454f8ab6046c2a7454b8a9605542ad4133826607540ad490f933e0074027803091ef058402980ac915b006c04e45cf863a0a2c1634551915a173c08b8550915b046c08a855c908b07740b0414f8056053a417c159028d1bce4ab83448dd712741a346e9893a0ee2316c2470c591b4e4be808300211b061f683e912251afe491890f07d62372342c245047119c616889348c970e4c4c3462b85461b5a302c0b30da5177620e85d3854619ea1fcc3f913d90a5e210829684a303dc1284593803a264a04cc02912fe026227ec3b7071e0e4404d446380520aaa1fbc981085d0dce012802901d10dbe1088454865f1114223808c84370f1c15083da83cf0fdc22a40cb88e2100a030c32f01ad008e10d81e704960184011841d08be0dcc1b78145045e032c4e980350849032e0f380230496086c1b9836f0286032c0a283930c950e26182804a86e7079c12580cb083a008c1c982a1052e0a9c008809301e10a5e1e4814307b9086e065839309f9032e0f3841d01961ad40a283c500c2117c315824b006a08bc21289d30712178c48c40cb80c208bc0f3824b0046107422f80cb0436118c0a280350dd5086e06584fc836703c4077807d0cad032e030822f03ce008c1c883890196086c0d98919052e164a0d9c3050606003432b81b28437092c23141b380aa1ba2065c41d086e079c0d981450286032c125841d07b60f1c1b941b38c9e032e0f38391071201841178023083a032c0a28035086e04ec2f188dd0ebe05bc49140cb92fe2774117824b036606d40f580370cca25fc07480cb0466086c05782048b7716ec2e8451b8606012a231c41d08c513f60f3841d128d118e50283c903c50dce4b88011019a1b7a1b6c011019a25f214bc36d052e146c4c8847b08c60dcc2ee85d286df10740d981b507c207941e4818c840b1afc39486c10e05079e03082050dc2107422f802303ce0dbc3388605084e13f2338c67113f2274a102c061083a10bc10284368827104c4224671891209144e944fd883a10dc1d183a707710dbe2d8845709fa146c1b7460d91ee19c445645f38d2e10d2275c1110471137e00e8034898f104c2ca4189839a0622259c6f3060d040602b81008867007c01a41e783ce18e21d1c0531371079e1d1827d0726079c0308023086601344ac4433872609f40f7805312b10e8e030841d0d6a095e4ce82058d2e17ca0f3c39103f1078e20e83dc820301440f740618046107422f824900c20e444e980ef01e2095c4ec862c80c3)) (q (ReplayFast.packedGroup 6 0x1d1a0b1c1db02c50ade1bc84868537115c23b4061872603c4074824500c10a4e4c580f2852305240a6841f14390a3e088820084bf11440fb81f50cee1b5a01dc03b03261832111c29b0b15080e2a280910b35074e12785ca8227044c0ef823680bf0e3c10181d300be097c11185ec84bf0dec2ed82238732045c27c405f83a60e3c1ac805f044609461cc85a4847f17fc1614223871613dc27a84f10a02265c2f58329022e0ec202fc1d3067a0e3c24c83590cf6088c2f48299047e0c2c186803b007a15dc0dd842f084e0c0c2a8805e847f0f0426e850508221fba111c329022e0e6427f895284070e3c27985a483a7074c2af83c1071e157424c8399084610620e9c38f0406158c2ae8499044615642e9856107320f0c0e984188447080c2b1845706b2104a101c38f0aba0d641bd83ad0ab10756190869083a70d8c2328953073213dc28e84f108ea0f9c1ab41d1883e19f20e4c293060907060e081c90e4a07341d586ac839b22a40b7874083931cdc0ba81690e9a0eac3a441c18382219446383ab118107060e081c902ce21bc1d588f283931cd41d5878683831aa447741bb883e259a0dbc29b07a506be12580ec831b107c21b4179801a002404b40c18f6605e43e980c10e2d05e605d80b50e05055e32482e30ee5052e3628622826f110c222861e808b0114074412785360cca092c079086d048604d820481f701c411140f3849209ea063c12b0276052424586e080830d4c40f40038082000a044c12b0ca5000e3c4800313e5019609b815c800703cc04487a900ca000c063879503a6109c02c40c7800602243d480f3024207744a580588007019404487a90f4e000c30e861b009e01cc3ca80c70f2205cc3c78797003a267c09582090022079c148879e818f1e9c0278051018d019607d80890f5203cc090879500ca1e7a090c6c70f2103f600f803081f702243d481dd13da197c003878f109a00c2044c7a102420bdc3d3800301121e540b681730f221e3c00e812b00220a0c147855a811303cc03984b10cde1e42032c3210ce901063cd8003801a000c18781c08007049407e87890f4601043c880650f32000c0e881ba800701043c880030f2e07fc032879901e61b1c3778794800703ec00187a480cb03f43c480410f2203ec3d282030007022400187a9064e01040a5400380821e4412f879d036e0fb44e489c700ca000a044c0890f2a013c0208791000a0722044c0410f22097c3ce81b703a607343d4879307da26b4346404181f61e94020805701e60e9a020c7a101fa1e2402087a9024e27ca020c0410f16022c044800b0c3a186c501412784be04863ce87a713820e843ca40fb81fa1e2412f83530f39010612f879d01fa1e2402083530f4901060d780f30082047c02c40419402097c3ce812101f607543c880fd0f1207443cc8203024a010207dc12504be1e7407d8121831a1e5207dc0fd0f1207543c880410f2e080c3cc81270c85010612f879d063203f43c480fb036e010426d89e9136207543c883ed0007055c363800302421e5415b878f059200bc23386f0824f097c3ce831903aa1e441f680fd0f1203ec0db861903fe04944f480411362136c1aa86c702ae000c0908127056e13043d0802f05aa05e20eac00b063e075435e86f70f29075618f832f00160dd40ea81db039e1e4c3cc8795047e09421bac31f0d950cbe12f86c30f39094611882510f190c7e07e825f018a0c7c3c4879d01e60d4c10087a4863f0cbc3ee83fd089e023218ec08901160fea12fc25f05ef0c743cf425f801a0afc07e878905ee27ca11fc1ff02bd07260b589e083771b1c3ca40fd81fa06be02b81c8831b19343d040fd8f3e03f4006830681fb03f43cc81bb0f22020c0428051031a1b1c3ca879704be09d411e81ee831b1e7c18f800b06ea063207ec0fd129606ec0a5c7910f4e031e079816d02de1e5406386f081fb03f4092c1af0f4103f63d4812501061e2c0db80fd03761e440a589e9136208fc1f487a6847f09340dd8791010a020c00580f3104a1e4c2fb868c82970c64473412581e6049423880ac824b1ea4041878b01fa09340dd8791010e0214002800b0c3a186c22a83c5104a1e4c11f81250462227c350818f02961e3c0a085c4913f06dc4e6889f142920960c686a3030d06ee41281ba87f70fcc1fd84548d97002c0ae41bb8016056a0dbc1bb036e002c0ad81bb140a1ea40e586ca940b252c0e44a0382ba079e1f881e6839300340e0c3070f3d06ee0db800b01e61e440dd81c10f2a1e4c0e484c9030d07263c881c914031ea44a5c3210f3d1e8e07a878c8f3703cc054467583a6031a321c6ef01e703cc33a879c835f01ac3c640f38f42252c3c880f3035e1e24086810f0f321e943c681c700d61e6c37882d70c851e6e4fc87a1035e1e24079894b0f221e34035810d0f32071c08787a50592190a0d7c7a10622252c3c880f314021e8c3c6806b06a61e940888799038e27244e380b70de227e416482f90f4e06bc3cd4a0181721e324fcc04d006d263e24c84368d971b2c3cc494b931e1e24026805312961bc40188007104a056a4a5c98f0f12014c3cb894b0426267a4c7c98f13e727cc378498f809a263a4a5c94b0f1d27ce05b878c93c300c437849c180e6263e0188009003e1e6c18285a2929705d43d346b1810a1ac2473c79f0b9e) (ReplayFast.packedGroup 6 0xdc40268044823b12242ae406d80da0c52035c06b0239087619d821c898f0f342ad43fd842e0ff21abc1cf06ad00ee0f0803a80d301a442e411d81f204720dbc371036d0ef61ac83bd0bc505ee0bd823c89670a8c32744738992066c2b5431b887e13a2149c7df0f5e1edc4274269809e013402882690525041618d8104835b148c0d6440f884e10d2205c1a908690f0637186dd0dca1d921aac9f10eba0b7448643358256051a18fc09b00050aee125831e8523014c2ac4259878a132c1418678819f0a84067421d810227720f7c00f001a00244cc84210275033e1e282a70b95031e0678291083a131c32080c708be115c002843703d600c423981bb045e1094158821d078207ba10ec291083a033c26380c70376115c320845f08e619ec23884ed057a0bd42e980a5045e1094158812083df158420583350bcd031e148841d019e131c2178985086e097c06381ef020201cc34b841d0cf611c427682a5053e09f40a384b302560e5c26585d705e613e41de40c78522107406784c7085e031c1b1832707760d642a440c786aa1074217843704be117c33d847109da0af4207829f04b226ec06384cb11fe087415d82768b270c9c1dc4363883a0fda185c20b0bf904ee33b861707b5033e2638291083a117c09d80cf06c60a8c315821b089e112422185a110a103ee30e8950819f033c2398291098e10741f182a301f60e74185822f070616f2185c41d07c60a8c1aa838307ee10bc19289508277033c2638291083a11cc1b182a30c56086c327844f0892110c09d85f70bb504ee12f845f02760c2a2b0c40b0ac10d8e06780fb0a910d7e0ae89ed0cc5087e2c9867705f904ee12f841d02761d4410f40fb86be0d8c07d45498782184207dc40b0bc1033e14884c7083a19ec23884ed05ea0f142ee825f08be11cc06780fb045e10942eb88d107060224060c9db010e030207dc41d0cf60a9415e84ed0bba097c1aa840f04b203cc31680fb028e09f450b86570256191c1d888fe819f0a44263841d0cf611c427682f50bba11cc04d80cf045e0e0c2f18612819f0a44263841d057a1774239825f06aa103c12c862d0bc6107433d83550c12177404d82a509da11c40a3812b099623fc17980cf0cd2152217ac2f502fe132a30ec9d9085d186e08a854e8bef01ec04b80270c35148e29181b0827704ec36b802b13ce17dc112413b883a114409d461b87c60f7430cc2a70c2d184e3af8809017a21f2300c4df08660f8a2fbc41d025627b4309814682770f2411289ed027610c210fc2210bee087a2ffc1cf042917de09585c68beb0c1c00781848bd717d44c345e988ca0da4308440f931624ec02c4291881e16aa123c2470521176e1a4805f0695174e264818c8b9711844ab89f48b8b1bec4b145c18d120bf22dec2511241096e12d825d00b1124e24984368577123c15d83ef010e13e20c5c18b11fd0e9e08083a3074d16e641e80b70eb916de3aa83468b43024c0e2457781aa08922b8c1590195093e03d822083a7093c2db824f03a616f2127c5c1049e16e22afc4610c9515761ba81f88a1305042c744a7922e241c18487c8855b246415642718e2a21d20f8c24f023609c40f840ed81aa03b20dbc0af01d9049e0388046824706dc2848126802f005c0ca8123007e129c350455b82b21ef22acc6b10151154e1c783848a9b230c3c1816711e1151e42f88b9075622da2a2c7290ec20eac3ae45438fce0de422287568a531ce4432873502ce21ba292c4210c0114761a089dc86ef05c43a54235871e0dda067c0cf010602bc08386868273115411a813887db0fb43c08671128113a62288447089a114c20184e90fb90fb63a783ed0eed14161c9834c8a03110c222837b0c3d04ae1e4812b07b911ae4408843016e1d8a06dc0db08d513fe249842e81b71ed407080db0f5913e61c78330832306443df44f790fe1f3406e885a87e3090c11b417f803a00c4027865f02fe04ac27b83f10ab513de27c890f003a00c402784f70cbd13e600e8031009e197c0bf812b07e6156a0bfc17f07b2049227bc12b0e66053218ac315065505fe00e817e89e7090411b44f1828215c21b7c9e706dd09e6086827907450ec61d880e889bb0da41b285d888af108422b82970ced136e223845107fd130624d84ed0917069c21b447788b21a0223ac0b90df1115e22b83da88d31d142cf44578c2e05141f1443d8a8e02442ce44238fe21814415441988a207dc29441c78b42150c08c85868387071c0e188c8861708bc18544138a9a046c2a943fd810a283a02fc39300bd0fb616a87b8847f10f411f43d380e61f421e0c47308d10eb620f83ac8763041c4d3436d848a0db205ac0b50e610eb6123882886c30da41b043a1883a25ca146c283051a0d2a16dc24112f90b360a4814d025a20fa0e2c0271325041608281c4857b107421382bd12e5055e0ab864905b60b4c166876882af055c1d082e705be1dc21d0c92905da1d920abc157125508fe2218451089208fa1c5c1db02c10dd620f860086af057409d83c907b90d560f686388523107c0f4829110510cbe236887109961ad40ee899e840f0c0429282fe83e307c4103431f88be1b4218cc4610c890c3e4ce832707ed055e0ab893c82c7058c4aa8236861b09f4376402980520d044bf809c8617087c11081db00c90bde4338831016e)))) (q (q (ReplayFast.packedGroup 6 0xbdc03d8017007e005404d834111aa025c010806c802b0434342805500f602ac0ff801511ea016a00ac10d11a60154029885511be03e4031833f002a03bc12580690bea236200ac10d11a6014c07c8063005a03940348015005a04b4355819d04f1016e18388d8807f00b425a4017805a035417b4013805a01dc05e87f905ee018c34d869d08a6111c228805b0f8201ac0ff821703e607d44698017062e0a4426288df01f2018c06e88d30026237c034818503b2063c471803f0396272a00bc07b0d361a7406a885501ba236414585cf038a0ffc45081d9002e2322035c02d017a1fe41b882f680b700b403b80bd0ff20bdc031805b06e2041c42a810d11a6014c46f80f903fe07cc0fa801500d323240e1823104a900560c2819d03421aaa007c04d001e111c43380690f8201bc3a3801501b202f425687f9004205e200ac069002a1f02034c8db061203fc46a405b85ee0214054401591b6005446f8313001e016c03888cb10ce01a41fe88d304da06f40358575097101a603782f6802b14fc00a810311a90056007886701ea236c02d85170e8e01cc037801f11961f040c988dd1016235c188809f01c203dc3fc80e9002a04e401f84a500d2105c46981bf051e238a07bc2f90d05038643385170e8e007c03787c10326237404f82f91016003c228844705be238420185550d2e0f9a04fc0d901ba038442a87f90682027a07ac0f701ea234c1fe88308327219c0078451088e013434d869d017215644184139801e11442238453009e1a6c0c7819302722322007c11f001d040e037806d80da1f0207fc0510d22236203bc86709a21d1a036c30911b5003e46d88df001e0eac433400f91be003c3e0806d11b60c2446c81d511a901b6471806d119601cc29f406d91b60c4c16f805b037e01b4271841701fe040c257400f8afe235c46f88d911b60c4c16f805b065601bc46d831300b6139427189c70b1601c4465806f0e8e236c02881bf0372238c4648307106e003c13f81a303b201dc1f281128a2f219c28b80bd0ff1145e016804d0a2e0bda2c5c0ff098a0bda2bfc97511b115d607f84c581aa215216fc8db00a20b242ba88dd05be0b4c46a84c511ad15d646d80510aea2384170860b11a915d646d88d705aa238229fc74710ce013425a44d185ee02f450f87f8896b0bdc05e85170ff112be42a80d5106112b6433874705ee02f44d987f8895304ac4ad43ed88da0e121f5c18103610e1e117880884c714fc048858a83f3223c40a80bd0eed074e00385f882fb15fc2b74153870e18ac1c14033801200cc0a9839700120034007897512d612d20a9c0090066109400480330912003c1f684ad02fa054c0fc417d801200cc00785b307da12b422484410912275c4f584a9072e098c257897509a2074c20183eb03d205f42ba43ed891a27dc508815a82a71124220815307da100a2d9c009006603aa0fcc5b302aa16fa019c489006601444d1851a8307060c0fc4603933207761e2846d0cf2267c02b81dd057e21c211cc41d04860a5c237835f04710fa6238845f0912033c0f985fc82870fa431585e2802305140a180108b9b08a4237822e8b0f05542bd454f81e203bc03e88ac828305042c3426b8a9e09ac08b85cc8bab1a6421745c989860d4c24844fb89f604c223ac0ab015a00140268030816b1c7c3018475016a02fc38844758c0611d437e41cd839a231c3c3816711e5104e05385d5006d042608480d112f102ce3f6872f0166209a08ac413022e04542e4448388de120a127c5e7058505e60bc809713ce093a307c6df140d0c5e46b831711bd181633285c7046d17de23886e109da0964015882e8bdb08fc4cd83da8127186404945eb80c221421d8c5170761179e0bc828c8bc315644c480a8887f113421f89d28857014c02a842a8877110421d45dd801e215a14dc0c7053515de1a385b713020d12280c50108f104e64ef8138820b072c082426b84d6186a20cc1f5083113ae32c89be88cb183c474429b88ca0a6a1d2c4eb074908e60f98577047111fe02b847e8127113c04988508bb70e4412485ea80eb117c31883dc80b30164219807486db0a9414f836c8bab01cc0da45d3893a06d2107c20f0095172e39d8977107507360e6817502d21d322dec7c701e5168e28f862c8b43175410345398d661aea0c3c11b022a14e2084c053030e0422175c23704ce042611b810912dd0a4e17582930e1d15ce32d842e8ad7119c21b456180ae250a26ec39d1242108e1cc85ec85e3240c47781651181036e06d86d885db1b340b386c885d7108c05e87da85cb04a42988215842a137417882e505d61da2173c5a31021085626e821505ce0b7c3c042158eda0bb449a41db83b6085226ec56109ba0b84171878489bb1df4174894c8527181439040db81b6059c14943e986ce13721f3c3e707d20fac48a43e791ae0f9c471456791361e1405b884a8ac324dc49982ef0ed50dde1bb86cf0e7e05ac4594377919e0ddc45343ed899a0e5a1e0c3c107d912d625e84b5059612da2a4c5490ac20bbc17087588ac31d8c171890a86ab0d543b1891f05ae244a2aec05713a1156e48a88e307d6249a110c5c70441152648f875d05d224221e5c651079627d2291c10b137913a608b85728677006434180f0862b02ac1024093812a024c30b41418282159a022c0ad015e) (q (ReplayFast.packedGroup 6 0x23f2012c02501b7036c4ca811706920d7407e4117932a0dc406d80fd808626542d2825106ca2124051853b022e2262012c04301b6265407e8025031e169412883650a99063e26787c6804b03f406d8025031e064c243899508ba2634436846d03b6057c0e986eb04f500964ca835d06e21bac012418f81fa0ddc021815786ca169207ec0fd099e04e208fc56d022e1c6206dc39d0087270c021838f023e00543f085768087270c08f8487132a026c0d189d5015e02ac05684750332002c002800d12fe014c0268055093a056c02182bf04f600542d189fb01b6055c38c8263031d068e26781a2836b026c1018591005e0d9c38541a38136068c05380b48347026c08f81a3086602d20d1c09b016a026c08f8995006e00d41dd804f001205844b282e7010a080c0aa80a310661eac1848834823f068c26c83bb023e03f401880090b860bea0d1c3bb09b216820cec5650a0e14242b4419992b20eda0c9c4c3097e0d4424841898136029c2a740458156168c002804482a305440c480f2822305243ec87f70146159207bc111029102ee05d874b01721c4a05dc0f70176030c411418f8dfe1fdc06187e48007000c0a4818f0fea0c243f9418f8e3215940aa87b0826b255409a838b09e50216042853a83170f640a441878252266c10a4185871616f209bc14904fa04dc32b4179836a11940d54139809e01440f689ee825f26342208635049210ec4ca8269025e002415c8031040d04be12482c700aa074406b800500fa26da096c7c30cad0446053801d048d043e2f382be806700cc4dd410d802a178a085c8b1119a05a41784105830e13a429b4103934600c2009c013069901b61e2806c80b7016c1ed40ff83de177207cc3cd0ae103de01682ec81eb0984077c03307110396346819881c30fc406ec19b086d02661c587270e9602fc05c870114361c4a048c33d055101b6236825907bd01a612181e507d501762378478808f133c20e86e1065e0bcc14181dd0d69010645588bb0d2a21142ff8434807b204c02087d6805708bc11040258a3e09ea00ac02b002a1074023806d050a00940f1803f00ba0acc03483b5007901a6281846d00d2132c4e2804a807b1074023802500da00ac2f2835f01c2117c142803f0132037402e803d002a0244072816f0ff5039638683530df1038622f802b008e01b4142841d004a00fc070809992fe02a404c810d0095038602e803d002a172402e80e5056a00ac023806d083a009401f80690bca078c070820281cb00ac023806d083a009401f85e503c6098c070c3910c6a051a06ec41d004a00fc0368047007a00ac22f80eb0122150c149809992fe02ac050846f0615025e05580b480bb1074012803f00da011c01e802b00ba03ac0348573012207e2034c41d08be140c267846d06f209642fe820900d1017620e8025007e011c0f1806d050a00ac22f805d0a06133c236837904b21884034897f138a082402583ca80bb00541dd8047005610742b9803d096e024402e8543012e1884012845f08fa115404c843f04c610341014099802a1ba204bc03d10f202f43ad409180da00ac00a802909f9017601e8047083a00ac2b984b7004a01b42a187050fd6200c310897f012202ac02e40918fd6117c23784550416017605b87d4804b011c0158443090201b44c1845f089211442fe897f078e118c1e2823f07ae0f24142803d002a1074012809105250096012805d015203544d780ab06e6084c21587e304062064407810510350246048816f02ea0d7c45140918e5a1c1c058871a80db011c015841d07b6260c0e486e10ae60f8c01e8015086e19fc1e085f10136098c1734047802a00ac070403f93fe0f7201ec02b002a10742b583dd0c9e0f1c00f89a9055500ae00a8639007a19fc11a83bb06fa00fc09385e90122005401e867f046a0eec1be802b007f17a404d843d08ae00341828804807b00541dd837d007a06ec117403d802a0eec1be867f0c7208d4093809b08d2000c015c5e90ac600f42bc4015883a03bc0158015075e107422f804d00aa042c088810f0c5a012c1588639085e0fdc27686e1098205142f8819b0476011c24f831908e20ecc01f82f50832062c17f40478bd208ac2dd86670ac500fe064809905ca0372015c015075e107407780550222012c015842b133900ae20e845f09da1b84267846d09b2140c036814504b20de410485fc802b03944ce841d040210ac276843700f217a41938201021610ac1d7811f0b6a012c2ed80470056107421b84ed0dc2043c22f803f076604bc13e899909f20fbc00a403f89da107422f8277061a0812015c41d086e13b4370802b08be0e3c320866b043609dc15f803f04fa025c1aa85a90aad03be08f896281cb10741d3843681c30eec2a983b881bb098c1b08386804308ac01040d989e216aa04fc17d0d15008600780210b59024621e831e810b02442be407780aa014402b85c480df0554007406d878a0f6c305832e80d7137c20940698cf61ad4197802b0a61018e236872280b7110c391403f8daa11b42768603131a107427686e1078a0a94179833508050086360855a802f08cc0eb401580560bfc155400f801e219a009c09b012e02041a2400f80261d1c00787f9017e237434f88d511b60c2405387c0801f004c3a3800f0941004e009802d0186237403b80bd0ff2) (ReplayFast.packedGroup 6 0x7ec22b89ab04b217b200bc24303760054210801f07ba26ac00b802300420964223846d08e2010c14182bf0c2a015c21a819b05d5010e115800f0bd210042138473008605b447d88f910d60b542ec404388462492010c01f002e008c21083dd048606ec00a85ed008617a402280210436019406e8237088e1c8a032c22b06fe178c35f85ac808b06ec021856103be2672021c017003e26ac2108489002a117c0f98043008a086c143828912d20864108837f0176052a022c1f3084200fc1ee82430912117c0088045047a022c041807d06de031c0f58697081606c2022c42101ba0f72021c1f30842007c07083dc8047090c14b802302be07cc3024023884200fc4d58243052e008c32a8133046e26fc141831a8047108401f89ab052e0fa200bc421003e00fc4d583dd0486122414b829f002e008c4be89bf08ae25c404586650bae04ca011c5c7134227140434017802e007c00a862b0189005e00f89ab002e008c015c2bd08da133c30584028047108412189ab053e00fc0dd897108ae03344b78181052e0db400a802304ba17a4115814302a61372011c1bb016a099a00bc01f13560a7c210803f07ba090c00b845712e2033406e896e802f007c4d5829f0c56108401f8243052e06ec00a8023002e15844e782c70c1201a41338971008a025200bc01f0c56011400f802304ba115c0f9842107ba090c24481bb08be005c22a808b0c1e18e200bc421003e0f74315801503760304086845b049a26ac14a8243052e005c01581e10bd20322015c5f30359005e10880170342010c12884f6804726ac14f8021884200fc1ee8243137e066c31c401f8842114401083f101ba008c00f85e9096601142d8401f88a20f1401081bb08860f1c244845f089e0fc40c080650bd2007c11c8722803f06ec1618297002a1084015814507c6007c153837f0252177a015c5ad0586090c3698225084608ac48885de8047114401086a30886005406684570126189401140218376005401085610056047407280050195039600a802b078a090c22884210c2e03344b780dd086e0d5c4bb81c10b4900ae0dd80210ac2014422f83d500ae0f142218451089e090c244829708420194072822f00560fd443b800512de00c406e873a81cb110c00a898d01e625ec19e864f028a0392079c0150a020e52072c0510062110c4c6845f078a113c02b8065002a06ec1e3842112f6175419e80db8782163408a86ae819309bc2e8402188a20f14221848908be21040104095822609742f48163012900861e2824308a2044c22181bb084210c40f5835704b617a43918020818f03241024043866613bc29080430ac5031622f839507a9016e20e805a8183031406084d7002a031c06680cb88ae25ec01140c7802a165c2c28541023209cc0f080c6818b1a9412680c10b0a00540628596818f108421b40c589ae1352022c243091201144dc40c18182143427a81f30b360f0c1c6841b018a05ea060c4f503e6122421085d70536167431084d912a6165a038c5f100e2181c1f1403988ce00e41f140bb89be10cc1f040b5845e021a044c2650a35021e1e286d7053e0a944f3847108be0f1404480f909da0bd421285d707b204ec04389db0409022605a847108be0f1406382f3090a13b417a8425053e0a944f385d70182022400782a310a6004409f82c907a20f940ff84150a1612ec2b7816d01c902d61e281e3078a036c065817f017602d417e40db878a036c17986d681b71b841518923090a043205dc73312ea246a05ac3d912360c8444240b38532088a057c3790005028e198845f09f6087a04cc7e70b9a0ada01dc60d0076065445740978c6e026a04ac4230d6e16b2024c2090a25010e0638042808b00541ca404386d211ea020c0150b49009629c80b2802726940a64003899e000c00980370cd617ca009c041004a000c05380f7075a010c0098157132a11d409c84a10222011424c849b0092102407882028093011424d84990006010409c89950086004c0ab80a701ee0eb423a84a1022203c42cc4045800604e4018800901f50106001841d008100960218157132a000c23a80250146212a020c62702720a02012c00301ee010c0ab8003014e26541d685651189000e0098003083a26343138443007e1b5c01285e50376051a012c995090e010c001841d0c4e26340ab801d016a04dc0f4862d0ace09c40b681770131007605585a304f9000e0098003095627744ca80968007004c4ca8301003a02bc1b880ab008a168c10a800b000a06d4024826302be000a00ec301132a11744c68215037611142c7857b0b2205240ce840902aa0102009c4cf003a004c012850f0a0a02543798995030a1a9c0218183003a004c012850f0a0a025412486f3132a0614353844b0abe05440cf81a502f209ea012c01d00260e4c1248995131a21b4223844308da10ec33085b7004a029c21989fd053a03cc47481850bde040c119813c804b263423680bb030e009205dc01307262634236804305fe04740974025932a004c00e898d088611b40f18249072606dc297815f0a5202ec2c38590803b004c1c98249003a1f841a283d90876263200ec0130292263422083748027009406d80a709be007403c8501059a1454009886d068d036e06d8025131a110407e8995037609f404b40fd83a614541a1851107b2))) (q (q (ReplayFast.packedGroup 6 0x8400180e508fa089c003837b005e035405580ad0a3e002c002800d04fa014c02a803302b60b6c0368022805f022c01080070006039423e8227019202bc045837b08660d0419b802f0c16202c02b803b052602d40088a088077130c01f8043039900be0458433007603cc0a4811f005e0a4c01280ef0dfd00860dd805b0116000c1bd800701ca0cf4270818b0482266c219847d066e0324057809503c209d407980eb023e02ec01040eb85420a9c29384ea812b022c001800701ca0cf4270818b044e04d4045800306f6001c2198404807f09f401f814e80b7022c008808b000e000c1bd80e50866266c113847d01d6016c19b89470a5e0252072c08b000e000c1bd84330a06017e4cd80e4800f022c36a800306f6017c3418035006e19ac37a8007009e0144078834b12ba27ba078c08b00060dec02f866b131d017e078808b00be000a078c08b0daa000c1bd810d01da03c2086c37106ba0d2a04fc8c10e7a027c45e40f181e204340668934821b044407ec09f01461dc2078c0f1018e029406d876481e303f43b680dd0eed0326045800306f60e4c124833b01e204340898115019a03740648776819b25040668780822b022c001837b01e20e4c124833b01d9044e3b68935019603b4496410d8116000c1bd839304920cec36a81b701e2043408880c701b603b43b2411188721da2086c08b00060dec078839304920cec04f80a3014a1dc4076c4cd020d03ae07680ea820f041c086892f013e1de2086c0c7014a1d9a083c77b126203244a440fd8192032c49640f181160e4c12480f10a5a1384001837b0daa0cec07580ed099a182c2ae804a81e3022c36a848d072609240018341015e26e408e82690c0e03c2072c0e50eb6039407e89128207140c04540fd818e243200bc017011503ee267808a81f3004404540e581ca031406d875c81cb03943b140f781ee1d64065890481ef0374064875a81bf1f2c42c80df100d008601088c1019622fa07ac0ef052503ce079888d112e031439740f381e6032c06d873481e71cac063888e81df031c06d86e6816320f4058887a81db12dc06d84bc807711b42658871078a0c6c254848d10da00ea05dc0bb016a00442d34099815e0262072c0cb123d03861c283ed09010376165859481b70b542ca40d385a61652066c2d10b29032e16b859481930b8c2ca40c785de1652062c2dd0b29030616c8594805f00bc2ca40bb881a165205ac4110b290296170859481470b3c2ca409f85d2165204bc2b50b2902560fe83cf0075024e1948594811b109c217408b8bd216c2044c4070b29021e099815f07162392041c0510912022203cc3c10b2901d624c85d28047008c156407180461782035c023063901a601183fa80cf008c0f34065804617fa031c0231321016e0118918808f008c4ed404580462582021c0230d1d01060118288807f008c098403b8046115201cc5490b2900ae1ea8023892617a401c845d092a117c24b846106b60524011817d005617ec03381890a9e10f4317402b8cda11741168495092e118405e802b0c5e041c05280968073117422f803906b605f201cc35b08ba125422f8461029218cc4c583bd09fe164c1c186928057117c23080bd016e18a4096863e8047117c22e8149013d008645a866b0e8500761df840902450056306803b03221f12008c0110daa008a008c011083a011c187401180461b54008801d0071004631c841d00460084280801100e200ac01f803900f2026c00a845f04a2130c13b86b8807f09240d98074805700ac01186d5008e0d8a015c02b00731074011802100060f8c17c86d5008e23ac01f402b8042008c280801104fa195c31c899900f22674192848f002a000c051847d04a21ae2010c0230c72008420e80150daa1804001845f070200ac02f82768043107401186d50c02000c00884810886078c1ed827d004100ae21289eb01dd008e01c8639002210740118357025617dc33d84ed054a051a011c0390022107401185f70cf60f14015403980c6008e31c801104ad008628e8314802f000c4f240118022008c01084210c7200e400b8297078a0d7c01fc1c10081008e0088443131a108400b83e305f20a5c1e2835f008200840e040178c7207ac00883c5078e05141eb80170046218a00bc0110892005c29283d7037600544bd805a802f00441eb84490c72069c36d8021052e10841e2835f03760054079823f00d6036a008c42107ba122c008803f002a0e5421081bb007e010c022801701ea14b2022c72301e610ea021c011007e10844d583dd002a04944bd80f3133a14b40ea8396802300fc21083dd135606ec10d886d008610ec296898d090211340698305068208a4008820f0119010e4d5833d131a06ec4f1403f802e10841ee803f13560a5c0928043043614042f78525072600a41cd80ed092202c4251404388420f7400a81bb024a010414b80430452140c1ce835f001e267431c81a908560ec4235816f0a89010e00a842107ba26ac092845f08de25ec14f845704be18e418281a9072e11544ed808b01d1008e4ec899c804300541ce401f822610d200bc017003e008422881fb08ae008a010c243052e00541d28323064e0e84302401f802a090c00b801f00421eec20083270749008600b801512da10841fb805512c5007e121801508420c8c1d2844708a2) (ReplayFast.packedGroup 6 0x22002c033005e003c335800f005e137c00c8005058a004c0008017015e005404b88bf0f9e24040cb80ad00ea00aa00bc02f000a0b1400780170036223406080a311261a7c443401b814a036c2198882802f225c44780d301ba226c34f888a802b022407c809c800b00bc002800e802700bc0078001048a0e4c19d400f805e000408e800f0ae61264127400f81e60e74000811d01f200bc057809d04a2025c04489448017000400b80270239001e003844500c600b4038800981da0082003c007088a018c01689f8800f1114031802d00320ce4030895f089e01c426f83df08a60004003832d001a00a4351803e800f001c2228063005a19ac22980010a56007a003c44500c600b4002c051006d00060178001001a011c04685a48007000c007893f018e1dd2001c94f0f0e032c4a2400187520e740008003073201ec44a889d014a2222001c017067a00342198337000200141d4839d000e093c087808b064a012c2638003019e004c0e0400787520e741cc800a800b0ea42668005086601ec0794005899a008401a8037001201441834001800a023c0498000800b0014012800d07260a3416182bf00aa022c0258007035e006a003c0d501ae01ac0fb88fe800b005c0028021068203cc0128015017a001a012c017000a13341428020802300c40088024806303cc07a8538800700c400140398092000a014c20d0005008e023800c80430bf403c401b80ee103a00ac03d0023004406d80c70e09004638780cb1029003e06d80c50efd002e003800b129e031449f400d8046000a002c0190d3e00dc341804d0bd5000e03680f9000602ac3e18005020623dc2e5400b800e032c06389388007040c00185a50076002c2c085af00de07c404385828017000c021800b005a040c00680190d0619ac01b84df006a013c0268051000a03441cf81610b52003c2a5886b02ca151a006c043001600b410283410071002e07c81030006026c23487e9015e0274204880c8007040c0058043004e000c006808504060194037801912aa05fc1e98015035614d2006c043004e000c04d80650042002e02180270242000e02180650006006434f86830cfe03a429184a68007000c021802700ca038402f40038016010c013806501ee0384299867e8003006c07d8001000600f4341834101da0032001c00100060e04014400d80220032018c20900d100a607d801b801602840318003007a000400d82c30c7a1a0c141810680371a0c008865d0019004607e80cc801b1da449a80c51251000e0008003007a009c04d83910d0612f401480f9013204b406c809e8007002c0508062800300bc01e800113fa026c45680a700fa23a421b4001800600f400080f9025a00c439e4003807a003425089fd009e000c00888ad0e3a020403f805702b9004602e801a801b00f400080f904a61cf4006801100ba00b407d87c6802303e4008800b0046002c041807304a61cf425e820902b2026c029809507f2019c10e82fc812b26d425e809880a715b402980948107073c38e815c8007000c04140af800609aa045c00308fd017602e808a815b000c08240a18006173204ec003038d026631a808a812b000c0a0408d8fce022a03dc0030aa101de001810080e71364045407190da022a032c37d0115018e4c6808a808f11bc045404188da022a016c37b0115009e1bc808a802303e4129873d001b1d4c0b98780800300f40168001001a0044001808b0016173407c812d00c60dec10e8300802300c4452816f11810036008800b001a006c1098839016e21ca006c003001608a40458001005a00f4005846f0412009c006821d0082175c03485c0801b022c005803d005a0004013846f04260c0417e83f3008e022c01e837b0cae00b40068175105a02dc43040278116073c032815d043a1c741bd8300802305ac045803d00220dec280802704a623b4061886880b7134c045405780ce10d2008c011004f05dc0b888c08023078401e8011025a022c013800b000200b418082fd08fa026c38e809d0a2201ec023897505760f140738891107e02dc33288348023022c01e80ff0022009c157403d8116208401e801100ae1c240ba805a80af022c001803d1042015c3ff81010746004403984b10ffa05a402dc1490fe900f6001808b0c76002c008841f086e10bc02d8055011a00f403b8325103e204c1a7881d08fa01c202dc303102d00f6001818d083e01dc21783250079015e0b6817702e61ff4384817f0fe900c601888ef02ea05cc3a489fd021500c60b4816702ca1e044fe89028037000c114800b8116002c3ae80a100b5002e43d800b123a02e405f883d0a32201a005c08b012a0dec02b80b1100e006c47a803100a2002a02bc00300ae029c43d851901aa03a406f85a5023614f202bc08b00ae0df404ac683006a00dc4038005009a02a4058406d8142022a02dc87b005a02f42dc8371100d015e045891d0906015c4038371107a02e443d4057817e21ea029c11b0e5d010e243808a807f022c00183790aa20dec06c814910ca02d42d5403b80061622019c099011500be045805d01160dec2438023800608a2010c433006e00d4400880700a2002406e82c11005001e3bd876f01b61de2001c08b000600442d54003800e167c045800306b2139a006c8970f0202dc423400b860e245a003c1bb0116)) (q (ReplayFast.packedGroup 3 0xec1cc836a8007000405a80b308ed0006004800500b6015400182bf0002001c022800c8007002c0028041011a016c1ce82510005002e004804d000a016c01b4009800a0104031805b01f2002424c8091086e10bc071866b020d002600780f90012001402d800700020d2c01589470a5e00440058435084e10a402c400b893600140058001085a004c26d8108802700e44fb4011800a016c07c800700120d2c4a380a9001610dc217866b084e043c008400f8016001402080630002003c19e802b0ce5003e002805b0032002400580070696008424c8437085e049c19284c88013001402d8683000a016c02080630682) (ReplayFast.packedGroup 1 0x80f90b550006000802300c60d64001859f003a16ba001c45901f60d6400180730b4a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15927 : (runProg 6 (evenMask 217) (s15927,get4 s15927 0) p15927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h63 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u45 := (R (R (R (R (R Z5396 u26 26) u63 63) u90 90) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5414 u26 26) u63 63) u90 90) u117 117) u127 127)
  have u37 := (R u53 (R u45 (R u38 Z1879 38) 45) 53)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u46 := (R u62 (R u45 (R u38 Z2356 38) 45) 62)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s15927 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7129 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1352,(R Z2662 u116 116),Z5988⟩,⟨⟨(R u65 Z422 65),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),(R (R Z3119 u116 116) u128 128),(R Z6340 u80 80)⟩,⟨⟨(R u7 Z722 7),(R Z7716 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1870 u104 104) u116 116),Z3759,Z6735⟩,⟨Z1051,(R (R Z2290 u76 76) u107 107),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127),(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7165 u104 104) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1391,(R u126 Z2816 126),(R Z6044 u80 80)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7491 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1746,Z3326,Z6424⟩,⟨⟨(R u1 Z814 1),(R Z7763 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),Z3863,(R Z6762 u116 116)⟩,⟨Z1108,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5397 u26 26) u90 90),(R Z6896 u104 104)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7254 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 Z1530 126),(R u121 Z2954 121),Z6180⟩,⟨⟨(R u12 Z561 12),(R (R Z7559 u104 104) u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,(R Z1814 u67 67),Z3508,(R (R Z6548 u28 28) u37 37)⟩,⟨⟨(R u20 Z877 20),(R (R Z7825 u104 104) u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2177,(R (R Z4942 u26 26) u90 90),Z6803⟩,⟨(R u7 Z1141 7),(R u57 (R u53 Z2512 53) 57),(R (R Z5531 u63 63) u127 127),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7406 u80 80) u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1601 u127 127),(R u126 (R u121 Z2997 121) 126),Z6260⟩,⟨⟨Z663,(R (R Z7595 u28 28) u116 116),Z663,Z663⟩,Z1830,Z3677,Z6644⟩,⟨(R (R Z968 u67 67) u84 84),(R u43 (R u12 Z2246 12) 43),(R (R Z5050 u63 63) u127 127),(R Z6845 u28 28)⟩,⟨Z1182,Z2611,Z5769,(R Z7058 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7133 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1369,(R u20 Z2670 20),Z6000⟩,⟨⟨(R u65 Z430 65),(R Z7465 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1695 65),(R u126 (R u121 Z3157 121) 126),Z6360⟩,⟨⟨(R u71 Z745 71),(R (R Z7743 u28 28) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u38 Z1937 38),Z3782,(R Z6743 u104 104)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2294 u76 76),(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),Z6884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7198 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u120 Z2858 120),Z6102⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7498,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R Z1759 u102 102),Z3382,(R Z6444 u116 116)⟩,⟨⟨(R u1 Z827 1),(R Z7798 u104 104),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u38 Z2041 38),Z3874,(R (R Z6783 u28 28) u80 80)⟩,⟨Z1114,Z2454,(R (R Z5406 u26 26) u90 90),Z6900⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7287,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u126 Z1542 126),(R u121 Z2958 121),(R Z6194 u28 28)⟩,⟨⟨(R Z620 u5 5),(R Z7568 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1818,Z3550,(R Z6560 u28 28)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z7835 u37 37) u104 104) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2186,(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127),(R Z6813 u104 104)⟩,⟨(R u7 Z1148 7),(R u121 Z2542 121),Z5591,(R (R Z6995 u28 28) u37 37)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7418 u80 80) u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1605 u127 127),(R u57 (R u43 Z3032 43) 57),(R Z6276 u104 104)⟩,⟨⟨(R Z699 u80 80),(R (R Z7621 u37 37) u116 116),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1834,Z3707,(R (R Z6668 u37 37) u116 116)⟩,⟨(R u20 Z974 20),(R u43 (R u12 Z2252 12) 43),(R (R Z5196 u26 26) u90 90),(R Z6858 u104 104)⟩,⟨(R u120 Z1223 120),Z2620,(R (R Z5842 u63 63) u127 127),(R (R Z7072 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7146 u37 37),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1374,(R u20 Z2682 20),Z6016⟩,⟨⟨(R u12 Z453 12),(R (R (R Z7474 u37 37) u80 80) u104 104),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u65 Z1703 65),(R u126 Z3199 126),(R Z6384 u104 104)⟩,⟨⟨(R u71 Z751 71),(R Z7751 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1984 7),Z3823,(R Z6749 u80 80)⟩,⟨Z1077,(R u126 Z2390 126),(R (R Z5358 u26 26) u90 90),Z6888⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z7217 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1461,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6124⟩,⟨⟨(R u12 Z547 12),(R Z7517 u104 104),(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1764 u102 102),Z3388,Z6464⟩,⟨⟨(R u65 Z847 65),(R (R Z7806 u37 37) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2131 u107 107) u109 109),Z3878,(R Z6789 u80 80)⟩,⟨Z1126,(R Z2479 u64 64),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127),(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7297 u28 28) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1574,(R u121 Z2962 121),(R Z6212 u37 37)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z7586 u116 116),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,Z1822,Z3611,(R Z6584 u104 104)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7852 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u43 Z2196 43),(R (R Z4990 u63 63) u127 127),(R Z6829 u28 28)⟩,⟨(R u71 Z1163 71),Z2560,(R (R Z5652 u63 63) u127 127),(R Z7038 u80 80)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7434 u28 28) u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3059 121),(R Z6300 u80 80)⟩,⟨⟨(R Z704 u80 80),Z7627,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1838,Z3719,Z6713⟩,⟨(R u20 Z982 20),(R u12 Z2258 12),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127),(R Z6864 u104 104)⟩,⟨(R u57 Z1248 57),Z2652,(R Z5930 u37 37),(R (R Z7080 u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7160 u37 37),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1386,(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),Z6029⟩,⟨⟨(R Z488 u76 76),(R Z7483 u80 80),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u38 Z1724 38),(R u126 Z3207 126),Z6408⟩,⟨⟨Z774,(R (R Z7755 u28 28) u37 37),Z774,Z774⟩,(R u7 Z1996 7),Z3854,Z6757⟩,⟨(R (R Z1098 u30 30) u54 54),(R u45 (R u43 Z2402 43) 45),(R (R Z5376 u26 26) u90 90),Z6892⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7243 u104 104),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1496,(R (R u57 (R Z2948 u41 41) 57) u61 61),(R Z6148 u37 37)⟩,⟨⟨(R u12 Z553 12),(R Z7528 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1792,Z3469,Z6492⟩,⟨⟨(R u65 Z854 65),(R (R Z7821 u37 37) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2166,Z4930,Z6795⟩,⟨(R u7 Z1132 7),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5453 u63 63) u127 127),(R (R Z6936 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7357 u28 28) u104 104),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1585,(R u62 (R u57 Z2970 57) 62),Z6244⟩,⟨⟨Z652,(R (R Z7591 u28 28) u37 37),Z652,Z652⟩,Z1826,Z3645,(R Z6608 u37 37)⟩,⟨Z958,Z2242,(R (R Z5001 u63 63) u127 127),(R Z6840 u28 28)⟩,⟨(R u71 Z1171 71),Z2605,Z5691,Z7049⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z7446 u28 28) u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1655 u80 80) u128 128),(R (R Z3094 u28 28) u64 64),(R Z6316 u80 80)⟩,⟨⟨(R u7 Z714 7),(R Z7690 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1859,Z3738,Z6731⟩,⟨(R (R u20 Z996 20) u28 28),Z2280,(R (R Z5312 u63 63) u127 127),(R (R Z6869 u37 37) u104 104)⟩,⟨(R u121 Z1279 121),Z2658,(R Z5972 u80 80),(R Z7097 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7130 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1358,(R Z2663 u116 116),(R Z5990 u28 28)⟩,⟨⟨(R u65 Z424 65),(R Z7461 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1689 65),(R Z3120 u128 128),(R (R Z6344 u80 80) u116 116)⟩,⟨⟨(R u7 Z723 7),(R (R Z7725 u104 104) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z3762,(R Z6738 u28 28)⟩,⟨Z1054,(R (R Z2291 u76 76) u107 107),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127),Z6878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7189 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1392,Z2825,(R Z6062 u28 28)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z7495 u37 37),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1752,Z3337,(R Z6428 u37 37)⟩,⟨⟨(R u1 Z817 1),(R (R Z7764 u28 28) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2021 71),Z3866,(R Z6764 u80 80)⟩,⟨Z1110,(R (R Z2451 u109 109) u127 127),(R (R Z5401 u26 26) u90 90),Z6897⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z7255 u28 28) u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u126 Z1535 126),(R u121 Z2955 121),Z6184⟩,⟨⟨(R u12 Z564 12),Z7561,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1815 u67 67) u107 107),Z3519,(R (R Z6550 u28 28) u104 104)⟩,⟨⟨Z897,(R Z7828 u116 116),Z897,Z897⟩,Z2180,(R (R Z4946 u26 26) u90 90),(R Z6804 u116 116)⟩,⟨(R u7 Z1143 7),(R u57 (R u53 Z2518 53) 57),(R (R Z5571 u63 63) u127 127),(R Z6972 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7407 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1602 u127 127),(R u57 Z3020 57),Z6264⟩,⟨⟨Z683,(R Z7596 u28 28),Z683,Z683⟩,Z1831,Z3689,Z6652⟩,⟨(R Z969 u67 67),(R u43 Z2248 43),(R (R Z5056 u63 63) u127 127),(R (R Z6846 u28 28) u116 116)⟩,⟨(R Z1206 u56 56),(R Z2612 u116 116),Z5772,Z7064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7134 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1370,(R u20 Z2675 20),Z6004⟩,⟨⟨(R u65 Z431 65),(R (R Z7466 u80 80) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1698 65),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6362 u28 28)⟩,⟨⟨(R u71 Z746 71),(R (R Z7746 u28 28) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R u38 (R Z1945 u37 37) 38) u46 46) u54 54),Z3793,Z6744⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R u45 (R (R Z2316 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z5353 u26 26) u90 90),Z6885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7200 u80 80) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1442 u84 84) u90 90),(R (R Z2877 u117 117) u127 127),Z6104⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z7499 u116 116),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R Z1760 u102 102),Z3384,Z6448⟩,⟨⟨(R u65 Z840 65),Z7799,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2055 u56 56),Z3875,(R Z6786 u80 80)⟩,⟨Z1123,Z2463,(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127),Z6904⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7288 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 Z1546 126),(R u121 Z2959 121),(R Z6196 u28 28)⟩,⟨⟨Z628,(R Z7578 u28 28),Z628,Z628⟩,Z1819,Z3572,(R (R Z6562 u28 28) u116 116)⟩,⟨⟨(R Z913 u84 84),(R (R Z7842 u37 37) u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2187,Z4959,Z6814⟩,⟨(R u7 Z1149 7),(R u121 Z2547 121),(R (R Z5597 u63 63) u127 127),(R (R Z6996 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7419 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1606,(R u57 (R u43 Z3034 43) 57),Z6284⟩,⟨⟨(R Z700 u80 80),(R Z7622 u37 37),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1835,Z3708,(R Z6672 u37 37)⟩,⟨(R u20 Z976 20),Z2253,(R (R Z5198 u26 26) u90 90),Z6859⟩,⟨(R u120 Z1224 120),Z2623,(R (R Z5846 u63 63) u127 127),(R Z7075 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7153 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1375,(R u20 Z2686 20),Z6020⟩,⟨⟨Z473,(R (R Z7479 u80 80) u104 104),Z473,Z473⟩,(R u65 Z1704 65),(R u126 Z3204 126),Z6386⟩,⟨⟨(R Z754 u80 80),(R (R Z7752 u28 28) u116 116),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1986 7),Z3824,Z6751⟩,⟨Z1079,(R u126 Z2393 126),(R (R Z5361 u26 26) u90 90),Z6889⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7219,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1487,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6130 u28 28)⟩,⟨⟨(R u12 Z548 12),Z7518,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1765,Z3390,Z6468⟩,⟨⟨(R u65 Z849 65),(R Z7808 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2157 u41 41) u46 46),Z3881,(R Z6790 u80 80)⟩,⟨Z1127,Z2481,Z5419,Z6928⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7303 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1577 u63 63),(R u121 Z2963 121),(R Z6216 u104 104)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z7588 u28 28),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1823,Z3613,Z6592⟩,⟨Z917,(R u43 Z2207 43),Z4995,(R Z6834 u104 104)⟩,⟨(R u71 Z1165 71),(R Z2581 u54 54),Z5667,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7439 u80 80) u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3071,(R Z6304 u80 80)⟩,⟨⟨Z705,(R Z7630 u116 116),Z705,Z705⟩,Z1846,Z3733,Z6715⟩,⟨(R u20 Z983 20),Z2259,Z5240,Z6865⟩,⟨(R u121 Z1274 121),Z2655,Z5956,Z7087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7162 u37 37),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1388,(R (R (R u53 (R Z2744 u37 37) 53) u54 54) u61 61),Z6030⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z7484 u80 80) u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u38 Z1729 38),(R u126 Z3208 126),(R Z6410 u28 28)⟩,⟨⟨(R u12 Z777 12),(R (R (R Z7757 u28 28) u37 37) u116 116),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u7 Z1997 7),Z3859,(R Z6758 u37 37)⟩,⟨Z1103,(R u45 (R u43 Z2412 43) 45),(R (R Z5377 u26 26) u90 90),Z6893⟩⟩,⟨⟨⟨Z247,Z7244,Z247,Z247⟩,Z1497,(R u121 Z2949 121),(R Z6152 u104 104)⟩,⟨⟨(R u12 Z555 12),(R (R Z7529 u28 28) u116 116),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1794,Z3498,(R Z6512 u37 37)⟩,⟨⟨(R u65 Z856 65),(R Z7822 u37 37),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2171,(R (R Z4937 u26 26) u90 90),(R Z6796 u28 28)⟩,⟨(R u7 Z1135 7),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5508 u63 63) u127 127),(R (R Z6940 u37 37) u80 80)⟩⟩,⟨⟨⟨Z334,(R Z7359 u28 28),Z334,Z334⟩,Z1590,(R u62 (R u57 Z2971 57) 62),Z6248⟩,⟨⟨Z653,(R (R Z7592 u28 28) u104 104),Z653,Z653⟩,Z1827,Z3651,Z6620⟩,⟨(R (R Z964 u67 67) u84 84),(R u43 Z2243 43),Z5037,(R Z6841 u28 28)⟩,⟨(R u71 Z1172 71),(R Z2607 u116 116),(R (R Z5692 u63 63) u127 127),(R Z7051 u116 116)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1656 u80 80) u128 128),(R (R Z3097 u28 28) u64 64),(R Z6324 u80 80)⟩,⟨⟨(R u7 Z716 7),(R (R Z7692 u28 28) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1865 u104 104) u116 116),Z3739,Z6732⟩,⟨Z1023,Z2282,(R (R Z5315 u26 26) u90 90),(R (R Z6872 u37 37) u116 116)⟩,⟨(R u121 Z1280 121),Z2659,Z5974,(R Z7101 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7131 u28 28) u37 37),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1359,(R Z2664 u116 116),(R Z5992 u28 28)⟩,⟨⟨(R u65 Z427 65),(R (R Z7462 u37 37) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1692 65),(R Z3121 u116 116),(R Z6348 u80 80)⟩,⟨⟨(R u7 Z725 7),(R Z7741 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z3763,Z6741⟩,⟨(R Z1070 u69 69),(R (R Z2292 u76 76) u107 107),(R (R Z5342 u26 26) u90 90),(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7192 u28 28) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1393,(R (R Z2850 u56 56) u63 63),Z6076⟩,⟨⟨Z531,(R Z7496 u104 104),Z531,Z531⟩,Z1754,Z3372,(R Z6432 u104 104)⟩,⟨⟨(R u1 Z823 1),(R (R Z7766 u28 28) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2022 71),Z3868,(R Z6779 u80 80)⟩,⟨Z1112,(R (R Z2452 u107 107) u127 127),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127),Z6898⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7267 u104 104),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u126 Z1536 126),(R u121 Z2956 121),Z6188⟩,⟨⟨Z599,(R Z7562 u116 116),Z599,Z599⟩,(R (R Z1816 u67 67) u107 107),Z3524,(R (R Z6552 u28 28) u104 104)⟩,⟨⟨Z909,(R Z7830 u116 116),Z909,Z909⟩,Z2183,(R (R Z4947 u26 26) u90 90),Z6807⟩,⟨(R u7 Z1145 7),(R u121 Z2535 121),(R (R Z5576 u63 63) u127 127),(R Z6982 u28 28)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z7409 u80 80) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1603 u127 127),(R u57 (R u43 Z3021 43) 57),Z6268⟩,⟨⟨Z695,(R Z7612 u37 37),Z695,Z695⟩,Z1832,Z3691,(R (R Z6656 u37 37) u104 104)⟩,⟨(R u20 Z971 20),(R u43 (R u12 Z2249 12) 43),(R (R Z5193 u26 26) u90 90),Z6856⟩,⟨(R u120 Z1212 120),Z2613,(R (R Z5773 u63 63) u127 127),(R Z7068 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7135 u28 28) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1372,(R u20 Z2676 20),(R Z6008 u37 37)⟩,⟨⟨Z436,(R (R Z7469 u80 80) u104 104),Z436,Z436⟩,(R u65 Z1700 65),(R u126 Z3197 126),Z6376⟩,⟨⟨(R u71 Z748 71),(R (R Z7749 u28 28) u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R u38 (R Z1949 u37 37) 38) u46 46) u54 54),Z3803,Z6745⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R u45 (R (R Z2320 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z5356 u26 26) u90 90),(R Z6886 u80 80)⟩⟩,⟨⟨⟨Z141,(R Z7210 u104 104),Z141,Z141⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u120 Z2908 120),(R Z6112 u80 80)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7502 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R Z1761 u102 102),Z3385,Z6452⟩,⟨⟨(R u65 Z843 65),(R Z7801 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2117 121),Z3876,(R (R Z6787 u37 37) u80 80)⟩,⟨Z1124,(R (R Z2475 u46 46) u64 64),(R (R Z5410 u26 26) u90 90),Z6918⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7293 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,(R u121 Z2960 121),Z6200⟩,⟨⟨Z631,(R Z7583 u104 104),Z631,Z631⟩,Z1820,Z3609,Z6576⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7844 u104 104) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2188,Z4979,Z6815⟩,⟨(R u71 Z1158 71),(R u121 Z2548 121),Z5633,(R Z6998 u28 28)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7420 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1614,(R u121 Z3046 121),(R Z6294 u80 80)⟩,⟨⟨(R Z701 u80 80),(R Z7623 u104 104),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1836,Z3712,(R Z6680 u104 104)⟩,⟨(R u20 Z977 20),Z2254,(R (R Z5201 u26 26) u90 90),(R Z6861 u116 116)⟩,⟨(R u120 Z1228 120),Z2632,(R (R Z5852 u63 63) u127 127),(R (R Z7077 u80 80) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7156 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1376,(R Z2687 u56 56),(R Z6024 u116 116)⟩,⟨⟨Z484,(R (R Z7480 u80 80) u104 104),Z484,Z484⟩,Z1712,(R u126 Z3205 126),(R Z6396 u116 116)⟩,⟨⟨(R u12 Z770 12),(R Z7753 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1987 7),Z3830,Z6753⟩,⟨Z1082,(R (R Z2396 u102 102) u109 109),(R (R (R (R Z5362 u26 26) u63 63) u90 90) u127 127),Z6890⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z7222 u104 104),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1490,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6136⟩,⟨⟨(R u12 Z550 12),(R Z7520 u116 116),(R u12 Z550 12),(R u12 Z550 12)⟩,(R u43 Z1773 43),Z3443,(R Z6472 u37 37)⟩,⟨⟨(R u65 Z851 65),(R (R Z7810 u104 104) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2159 u41 41) u46 46),(R (R Z4921 u26 26) u90 90),(R (R Z6791 u80 80) u116 116)⟩,⟨Z1128,(R (R Z2501 u104 104) u128 128),(R (R Z5430 u63 63) u127 127),(R Z6932 u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7322 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1579 u63 63),(R u121 Z2964 121),Z6224⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7589 u28 28),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1824,Z3614,(R Z6596 u116 116)⟩,⟨(R u20 Z926 20),(R u43 Z2209 43),Z4997,Z6835⟩,⟨(R u71 Z1167 71),(R Z2585 u54 54),Z5670,Z7046⟩⟩,⟨⟨⟨(R (R Z386 u80 80) u104 104),(R Z7440 u80 80),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1637,(R Z3092 u64 64),(R (R Z6310 u28 28) u80 80)⟩,⟨⟨(R u7 Z710 7),Z7631,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1848,Z3735,(R Z6716 u80 80)⟩,⟨(R u20 Z986 20),(R u12 Z2261 12),Z5253,Z6866⟩,⟨(R u121 Z1276 121),Z2656,Z5960,(R Z7090 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7163 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1389,(R u126 (R u120 Z2809 120) 126),Z6032⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z7486 u80 80) u116 116),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1740,(R u126 Z3209 126),(R Z6412 u28 28)⟩,⟨⟨Z782,(R (R Z7759 u28 28) u104 104),Z782,Z782⟩,(R u71 Z2016 71),Z3860,(R Z6759 u104 104)⟩,⟨Z1105,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5380 u26 26) u90 90),Z6894⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z7252 u28 28) u104 104),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1498,(R u121 Z2951 121),(R Z6176 u80 80)⟩,⟨⟨(R u12 Z557 12),(R Z7541 u104 104),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1797,Z3501,(R Z6538 u28 28)⟩,⟨⟨Z859,(R Z7823 u104 104),Z859,Z859⟩,Z2173,(R (R Z4939 u26 26) u90 90),(R Z6801 u104 104)⟩,⟨(R u7 Z1137 7),(R (R (R Z2506 u80 80) u104 104) u128 128),Z5509,(R Z6942 u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7398 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1591,(R u126 (R u121 Z2992 121) 126),Z6252⟩,⟨⟨Z654,(R Z7593 u28 28),Z654,Z654⟩,Z1828,Z3674,(R Z6632 u37 37)⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 Z2244 43),(R (R Z5041 u63 63) u127 127),(R (R Z6843 u28 28) u104 104)⟩,⟨(R u71 Z1174 71),(R Z2608 u116 116),(R (R Z5701 u63 63) u127 127),Z7054⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z7449 u28 28) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1658 u80 80) u128 128),Z3107,(R (R Z6328 u37 37) u80 80)⟩,⟨⟨(R u7 Z719 7),(R Z7694 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1867 u104 104) u116 116),Z3756,(R Z6733 u80 80)⟩,⟨(R u53 Z1032 53),Z2285,(R (R Z5317 u26 26) u90 90),(R Z6874 u104 104)⟩,⟨(R Z1282 u90 90),(R Z2660 u116 116),Z5980,(R Z7102 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7132 u28 28) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1364 u28 28),Z2669,Z5996⟩,⟨⟨(R u65 Z428 65),(R (R Z7463 u80 80) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1694 65),(R (R Z3123 u116 116) u128 128),Z6352⟩,⟨⟨(R u71 Z742 71),(R (R Z7742 u28 28) u37 37),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3778,(R Z6742 u37 37)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z5346 u26 26) u90 90),(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7197 u80 80) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1427,(R u120 Z2857 120),(R Z6080 u37 37)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7497,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1758,Z3378,Z6440⟩,⟨⟨(R u1 Z825 1),(R (R Z7768 u28 28) u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u71 Z2023 71),Z3873,(R Z6780 u80 80)⟩,⟨Z1113,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5403 u26 26) u90 90),(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z7285 u104 104) u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u126 Z1541 126),(R u121 Z2957 121),Z6192⟩,⟨⟨(R u45 Z609 45),(R Z7564 u116 116),(R u45 Z609 45),(R u45 Z609 45)⟩,(R (R Z1817 u67 67) u107 107),Z3531,(R Z6554 u28 28)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7831,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2185,(R (R Z4950 u26 26) u90 90),(R Z6808 u28 28)⟩,⟨(R u7 Z1146 7),(R u121 Z2541 121),(R (R Z5586 u63 63) u127 127),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z7413 u28 28) u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1604 u127 127),(R u57 Z3022 57),(R Z6272 u37 37)⟩,⟨⟨Z696,Z7615,Z696,Z696⟩,Z1833,Z3696,(R Z6664 u37 37)⟩,⟨(R u20 Z973 20),(R u43 (R u12 Z2251 12) 43),(R (R Z5195 u26 26) u90 90),(R Z6857 u37 37)⟩,⟨(R u120 Z1217 120),Z2619,(R (R Z5782 u63 63) u127 127),(R Z7069 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7139 u37 37),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1373,(R u20 Z2681 20),(R Z6012 u104 104)⟩,⟨⟨Z440,(R (R Z7472 u80 80) u116 116),Z440,Z440⟩,(R u65 Z1701 65),(R u126 Z3198 126),(R Z6380 u37 37)⟩,⟨⟨(R u71 Z749 71),(R Z7750 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1977,Z3806,(R Z6746 u116 116)⟩,⟨Z1076,(R u126 Z2386 126),(R (R Z5357 u26 26) u90 90),Z6887⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z7211,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6114⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7512 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R Z1763 u102 102),Z3386,Z6460⟩,⟨⟨(R u65 Z845 65),(R (R Z7803 u37 37) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2119 121),Z3877,(R (R Z6788 u80 80) u104 104)⟩,⟨Z1125,(R (R Z2477 u46 46) u64 64),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127),Z6919⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7294 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1554,(R u121 Z2961 121),Z6208⟩,⟨⟨(R Z646 u69 69),Z7584,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1821,Z3610,(R Z6580 u37 37)⟩,⟨⟨(R Z915 u90 90),(R (R Z7846 u104 104) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u43 Z2194 43),Z4986,(R Z6816 u116 116)⟩,⟨(R u71 Z1161 71),(R Z2556 u117 117),(R (R Z5637 u63 63) u127 127),(R Z7020 u116 116)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z7421 u80 80) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3048 121),(R Z6296 u80 80)⟩,⟨⟨(R Z702 u80 80),(R (R Z7625 u104 104) u116 116),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1837,Z3713,(R Z6704 u116 116)⟩,⟨(R u20 Z980 20),Z2256,(R (R Z5206 u26 26) u90 90),(R Z6863 u37 37)⟩,⟨(R Z1229 u84 84),Z2651,(R (R Z5868 u63 63) u127 127),(R Z7078 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7158 u37 37) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1379,(R u53 Z2732 53),Z6028⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z7481 u80 80) u104 104) u116 116),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u38 Z1723 38),(R u126 Z3206 126),Z6404⟩,⟨⟨(R u12 Z771 12),(R (R (R Z7754 u28 28) u37 37) u104 104),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u7 Z1995 7),Z3833,(R Z6754 u28 28)⟩,⟨Z1088,Z2401,(R (R Z5375 u26 26) u90 90),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z7223,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1495,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6144⟩,⟨⟨(R u12 Z551 12),(R (R Z7526 u28 28) u104 104),(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1788 u3 3),Z3447,Z6484⟩,⟨⟨(R u65 Z853 65),(R Z7813 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2164,Z4924,Z6793⟩,⟨Z1129,(R (R Z2503 u80 80) u128 128),Z5431,(R Z6933 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7353 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1580,(R u62 (R u57 Z2966 57) 62),(R Z6228 u116 116)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7590 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1825,Z3615,Z6600⟩,⟨(R Z943 u3 3),(R u43 (R Z2210 u41 41) 43),Z5000,(R Z6837 u116 116)⟩,⟨(R u71 Z1169 71),Z2596,(R (R Z5671 u63 63) u127 127),(R Z7048 u104 104)⟩⟩,⟨⟨⟨Z387,(R (R Z7444 u28 28) u80 80),Z387,Z387⟩,Z1643,(R (R Z3093 u28 28) u64 64),(R (R Z6312 u28 28) u80 80)⟩,⟨⟨(R u7 Z713 7),(R Z7633 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1853,Z3737,(R Z6725 u37 37)⟩,⟨(R u20 Z989 20),Z2279,(R (R Z5297 u63 63) u127 127),(R Z6867 u116 116)⟩,⟨(R u121 Z1277 121),Z2657,Z5964,Z7091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7164 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1390,(R u126 (R u120 Z2813 120) 126),Z6036⟩,⟨⟨(R Z491 u90 90),Z7490,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1741,(R (R u126 Z3210 126) u128 128),Z6416⟩,⟨⟨Z811,(R (R (R Z7761 u28 28) u104 104) u116 116),Z811,Z811⟩,(R u71 Z2018 71),Z3861,Z6760⟩,⟨Z1106,(R (R Z2449 u107 107) u109 109),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127),(R Z6895 u37 37)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7253 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1499,(R u121 Z2953 121),Z6178⟩,⟨⟨(R u12 Z559 12),(R Z7550 u116 116),(R u12 Z559 12),(R u12 Z559 12)⟩,(R (R Z1813 u67 67) u107 107),Z3505,(R Z6544 u28 28)⟩,⟨⟨Z864,(R Z7824 u104 104),Z864,Z864⟩,Z2175,(R (R Z4940 u26 26) u90 90),Z6802⟩,⟨(R u7 Z1139 7),(R u57 Z2509 57),Z5527,(R Z6949 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7401 u28 28) u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1600,(R u126 (R u121 Z2996 121) 126),(R Z6256 u28 28)⟩,⟨⟨Z657,(R Z7594 u28 28),Z657,Z657⟩,Z1829,Z3675,(R Z6636 u104 104)⟩,⟨(R (R Z967 u67 67) u84 84),(R u43 Z2245 43),(R (R Z5046 u63 63) u127 127),(R Z6844 u28 28)⟩,⟨(R u71 Z1175 71),(R Z2610 u116 116),(R (R Z5707 u63 63) u127 127),Z7055⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z7450 u28 28) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1659,(R (R Z3118 u116 116) u128 128),(R (R Z6332 u80 80) u104 104)⟩,⟨⟨(R u7 Z720 7),(R (R Z7695 u28 28) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1869 u104 104) u116 116),Z3758,Z6734⟩,⟨(R Z1044 u5 5),(R Z2289 u107 107),(R (R Z5321 u26 26) u90 90),(R Z6875 u104 104)⟩,⟨Z1341,(R Z2661 u116 116),Z5984,(R Z7123 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15927 ok15927)
