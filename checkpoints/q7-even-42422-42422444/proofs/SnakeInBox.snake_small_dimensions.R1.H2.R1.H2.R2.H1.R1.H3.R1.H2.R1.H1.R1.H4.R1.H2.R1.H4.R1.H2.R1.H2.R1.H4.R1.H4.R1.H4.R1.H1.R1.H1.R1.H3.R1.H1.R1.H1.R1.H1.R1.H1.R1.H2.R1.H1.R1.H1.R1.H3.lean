import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742500255236140) (lf 7305649331493499338784) (lf 57349)) (node (lf 8338730055520019054755) (lf 7084324429206577840156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 123152416636982) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 105560230330379) (lf 7453277330577507614758) (lf 221195)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8486457142587358347328) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 74773770665992) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 125354795368476) (lf 1071961177267748926) (lf 11879587985)) (node (lf 12550840499) (lf 954857686116761644) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930377) (lf 9150539935839179931724) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 855760899578249228) (lf 3244315) (lf 3244315))) (node (node (lf 15944663597068) (lf 123158187999296) (lf 999910174259544138) (lf 15944663597068)) (node (lf 96111964126363120197550110) (lf 9371927873127721943092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806307) (lf 1117024657037197418) (lf 6778806307) (lf 6778806307)) (node (lf 3309935) (lf 999880487445594132) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335429) (lf 864790093830291508) (lf 855785095008075808) (lf 1335429)) (node (lf 15369412773) (lf 8412526031313100505116) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 8265006138411358617658) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144046262788341966) (lf 8781397851398063046664) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112710479093893) (lf 1117004867103031372) (lf 91266444984358) (lf 112710479093893)) (node (lf 4228259887) (lf 1144000075715657756) (lf 4228259887) (lf 4228259887)) (node (lf 696403) (lf 1116998268758081600) (lf 696403) (lf 696403)) (node (lf 69826907979838) (lf 666609716033650700) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 29139004465171) (lf 126455380754476) (lf 1071978769453793374) (lf 29139004465171)) (node (lf 34638307680279) (lf 9150666019036560490540) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 6272586620770541846548) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (node (lf 4362584112) (lf 9150666023434607001652) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 8190984947447971807240) (lf 55531914428452) (lf 55531914428452)) (node (lf 1105974) (lf 855785094336987158) (lf 1105974) (lf 1105974)))) (node (node (node (lf 4630585349) (lf 109960223064118) (lf 7453376406470775062560) (lf 4630585349)) (node (lf 12416508069) (lf 9371783744745506291740) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 8412670162993851039802) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175186096) (lf 8781442887394336833544) (lf 16175186096) (lf 16175186096))) (node (node (lf 81605370723245044590002182) (lf 1144034160575987723) (lf 855785095679164458) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 918828887084285996) (lf 16040452263) (lf 16040452263)) (node (lf 396363501956268052) (lf 954873079279550536) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3326211) (lf 693631313797922828) (lf 3326211) (lf 3326211))) (node (node (lf 7822230220957683957892) (lf 131953475846196) (lf 1071961172301447230) (lf 7822230220957683957892)) (node (lf 34088820293658) (lf 7527136372163099492404) (lf 34088820293658) (lf 34088820293658)) (node (lf 8523604059) (lf 8412724223781565628506) (lf 8523604059) (lf 8523604059)) (node (lf 3195205) (lf 720657309608706068) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1035933474257109046) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 6051207670890045292552) (lf 131407143526599) (lf 131407143526599)) (node (lf 15033171979) (lf 8781541974282720559126) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 581639) (lf 864793387331960843) (lf 792723701350400036) (lf 581639)) (node (lf 32438613270563) (lf 8412634117704157593628) (lf 32438613270563) (lf 32438613270563)) (node (lf 13758972044) (lf 9372062984415078187066) (lf 13758972044) (lf 13758972044)) (node (lf 135255098540210) (lf 909801896486141960) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 1144040758518464614) (lf 7453340386469849055280) (lf 1187857)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 531476438579724310) (lf 8855464086054305038408) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3260687) (lf 747674510937079820) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 105565599039546) (lf 122052770775108) (lf 120407060603027)) (node (lf 1532061) (lf 7822338320538517733428) (lf 1532061) (lf 1532061)) (node (lf 53332690018337) (lf 1117015860944126048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293521) (lf 7453277320681902964756) (lf 3293521) (lf 3293521))) (node (node (lf 8265006124671624773776) (lf 15301689444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115941660810297348) (lf 1035940071326974006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 828747002958528520) (lf 62129454243913) (lf 62129454243913)) (node (lf 17046790270) (lf 828752501724708890) (lf 17046790270) (lf 17046790270))))) (node (node (node (node (lf 548869) (lf 954857688331354156) (lf 747685503637438496) (lf 548869)) (node (lf 55528894341157) (lf 8264916049926136627228) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 1035953265466703926) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 7453223270889304653832) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 918844284475113544) (lf 891813892429758502) (lf 1269899)) (node (lf 97318390292645) (lf 9150593952646429409308) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8412697187890150195264) (lf 16040845519) (lf 16040845519)) (node (lf 8121139288) (lf 5534689831825006821388) (lf 8121139288) (lf 8121139288))) (node (node (lf 1812111379) (lf 136349911810076) (lf 12348883012) (lf 1812111379)) (node (lf 12550824083) (lf 981879283881033772) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204616) (lf 9150593979034708475980) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178785) (lf 76971183210508) (lf 3178785) (lf 3178785))) (node (node (lf 10805813403) (lf 131954281152576) (lf 118754235842640) (lf 10805813403)) (node (lf 140200686117039) (lf 9150593965840568942644) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635)) (node (lf 3219847) (lf 828747003898052630) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 1008905281906409524) (lf 999900283084193824) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760746303624) (lf 9371810782835944980538) (lf 118760746303624) (lf 118760746303624)) (node (lf 9372026984762097385646) (lf 765686708007419912) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7527046280383705464964) (lf 116557561544788) (lf 8191246172719034187814) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7084360466799689891884) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 7822338331533634011208) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271902) (lf 8781316788803793485836) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46732801187861) (lf 139649520484396) (lf 972881979022803006) (lf 46732801187861)) (node (lf 531458844581576742) (lf 954862082686631988) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122060489179290) (lf 8486529211176512684116) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260715) (lf 7305604288900155785236) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 125358016593996) (lf 4228112407) (lf 4228112407)) (node (lf 12953575585) (lf 981886979388424246) (lf 12953575585) (lf 12953575585)) (node (lf 15369781412) (lf 5903624711100845686792) (lf 15369781412) (lf 15369781412)) (node (lf 12483387450) (lf 999900282413105174) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 4630683653) (lf 116557561364534) (lf 909815092638990368) (lf 4630683653)) (node (lf 12416508041) (lf 8412580074508629049372) (lf 12416508041) (lf 12416508041)) (node (lf 981896882577490058) (lf 8412724206189379584058) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 101164197216264) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1080987065200279648) (lf 7453340383171314171946) (lf 1433745)) (node (lf 35737416605713) (lf 1026915279751790636) (lf 35737416605713) (lf 35737416605713)) (node (lf 14497259730) (lf 8412697192288196706376) (lf 14497259730) (lf 14497259730)) (node (lf 3260681) (lf 828750301761896460) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 12885426230) (lf 1071961172301643838) (lf 86871553228934)) (node (lf 12819325099) (lf 8486367063997741006900) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195679) (lf 9150612001129799385178) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884652048) (lf 126458467762266) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 918844280247222326) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7010438362724686807048) (lf 135805726941351) (lf 135805726941351)) (node (lf 15301959780) (lf 972859989864153110) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1630343) (lf 1026922976333217803) (lf 8781505953182282924068) (lf 1630343)) (node (lf 58827831861283) (lf 9150503880653881835548) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 74773770567688) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 1117024658312331376) (lf 96762392510512) (lf 5435957261)) (node (lf 132503030833297) (lf 8486403088396713525292) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 8855473093253559795784) (lf 8120901717) (lf 8120901717)) (node (lf 3195157) (lf 7453250294686092181516) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 119859250413626) (lf 909835983359918150) (lf 120409073868947)) (node (lf 1482925) (lf 918833287144243252) (lf 1482925) (lf 1482925)) (node (lf 53332622901280) (lf 8855473108646722584676) (lf 53332622901280) (lf 53332622901280)) (node (lf 3277145) (lf 909828289731313684) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 15435907174) (lf 2617548835) (lf 2617548835)) (node (lf 6912811079) (lf 1026937269984591926) (lf 6912811079) (lf 6912811079)) (node (lf 66527500738633) (lf 7453178234893030866952) (lf 66527500738633) (lf 66527500738633)) (node (lf 85771235541020) (lf 7010528444612839030810) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 548875) (lf 1026915282369413164) (lf 765699902146953248) (lf 548875)) (node (lf 12148056227) (lf 9371720694350722990108) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 1144039658134208566) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361578709332299202606) (lf 6494001586253917896712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 42333143932933) (lf 1035937874518523976) (lf 999900283486847014) (lf 42333143932933)) (node (lf 11611234445) (lf 8855464061865049227292) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 9371954901322555981888) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122552) (lf 6124985642184786214924) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013707411) (lf 102266124582956) (lf 1071965575314260038) (lf 12013707411)) (node (lf 3557179412) (lf 9150593961442522431532) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 8855464088253328293964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 891789699013197836) (lf 3326241) (lf 3326241))) (node (node (lf 10805813397) (lf 116561655005256) (lf 10805813397) (lf 10805813397)) (node (lf 864796144299262110) (lf 8855464075059188760628) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1035953273856082082) (lf 6124949611188743929864) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 10470088732) (lf 6125039690877872898070) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335443) (lf 98965375500340) (lf 8191210140623480274976) (lf 1335443)) (node (lf 10846928735012479320070) (lf 981870486713974812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060803) (lf 8412616119798322495546) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 8191120055436793167880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385041) (lf 1026940568519524363) (lf 91266445082662) (lf 385041)) (node (lf 11879702699) (lf 8264952087519248678956) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8486421118188385828936) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 6051225687487578062860) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 109963242962996) (lf 891817185193279550) (lf 117108525670547)) (node (lf 136902151184565) (lf 98963160481844) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338139) (lf 9371972926716181774420) (lf 6510338139) (lf 6510338139)) (node (lf 3244337) (lf 8781343814799604269076) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 136353133035596) (lf 10805829783) (lf 10805829783)) (node (lf 12953526449) (lf 102261695397942) (lf 12953526449) (lf 12953526449)) (node (lf 65428391796839) (lf 666607516205088776) (lf 65428391796839) (lf 65428391796839)) (node (lf 13422878792) (lf 7969849206241004863510) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 11074084997) (lf 125351036895243) (lf 747687705076613156) (lf 11074084997)) (node (lf 12416589961) (lf 8043681221830785957916) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 8855464078357723643962) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1035953267949748324) (lf 8781505956480817807402) (lf 1695883)) (node (lf 11216124826914795126800) (lf 7084387488397454164012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376071239) (lf 9150566955237920948296) (lf 6376071239) (lf 6376071239)) (node (lf 3195149) (lf 7453205258689818394636) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 14630469686) (lf 108858631045188) (lf 1269787)) (node (lf 105015911276715) (lf 7822320306140008218676) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612319) (lf 9150666044325327929434) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162443) (lf 738671708118220820) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454623) (lf 139652607492186) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 1026930672914726966) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 675614716265152520) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1138794) (lf 6272613645666841002010) (lf 1138794) (lf 1138794)))) (node (node (node (lf 9740205138888510980100) (lf 1080966172666970123) (lf 891802891542118436) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 8412670146501176623132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 8855337980866691924032) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 98966515908636) (lf 96764003221552) (lf 3288604689)) (node (lf 132504104607889) (lf 7822338316140471222316) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332425) (lf 1117002666804592712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326229) (lf 7305703363693911605260) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 12483117114) (lf 108858631127110) (lf 8043618172539877081226)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 15101313240) (lf 1117018059967381604) (lf 15101313240) (lf 15101313240)) (node (lf 3342687) (lf 855765300040679444) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 16107044970) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1117009263874179126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 6125039683181291503624) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 954848892238331932) (lf 7305766421785276301338) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 792721499911225376) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 7527082315773431414812) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 1117024657037197366) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735759) (lf 7453232278088559411208) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017446539126980612) (lf 981896878281670732) (lf 7305766428382346068006) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8855473069064303984668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 1035933474525855808) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 116559775957036) (lf 122058139484240) (lf 14161207443)) (node (lf 12416622741) (lf 9150611975841031946284) (lf 12416622741) (lf 12416622741)) (node (lf 51683154018330) (lf 9371981929517390020684) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162407) (lf 828744804740546580) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (node (lf 1144019871287591070) (lf 8855473082258443518004) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 55531981545509) (lf 7010393326728413020168) (lf 55531981545509) (lf 55531981545509)) (node (lf 11543085067) (lf 7305676347593705472022) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1089541) (lf 1144013269854748683) (lf 87966299488288) (lf 1089541)) (node (lf 15503515811) (lf 85769020948508) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 9150485882748046737466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789796400) (lf 7305703361494888349704) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385031) (lf 119856096428122) (lf 8781650069469870669862) (lf 385031)) (node (lf 11745452199) (lf 9371756731943835041836) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 8043735289215570313288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 123157382692916) (lf 8781541996272953114686) (lf 810733704834072708)) (node (lf 1531963) (lf 7822257255745224917044) (lf 1531963) (lf 1531963)) (node (lf 8523620447) (lf 1080980466318524500) (lf 8523620447) (lf 8523620447)) (node (lf 3244351) (lf 7010483405318030360596) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 954868679756480566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365607) (lf 8191020976244990836744) (lf 61029808365607) (lf 61029808365607)) (node (lf 14228217940) (lf 82468741349398) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1105927) (lf 9329000502) (lf 765702103586127908) (lf 1105927)) (node (lf 101166211170440) (lf 900805694495195164) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099788) (lf 9150620990736868098106) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023603) (lf 8191210127429340741640) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 1144039659006836836) (lf 891806191687614506) (lf 1433759)) (node (lf 132503030849709) (lf 8412580083304722071596) (lf 132503030849709) (lf 132503030849709)) (node (lf 5570617367) (lf 8855446071655795523656) (lf 5570617367) (lf 5570617367)) (node (lf 3326221) (lf 7305649320498383061004) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 868406) (lf 122052099571780) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 8486403092794760036404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621381278) (lf 9150612004428334268512) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178833) (lf 828755799856988180) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454609) (lf 131956428636256) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128261) (lf 1117002666804314166) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129454243941) (lf 6051225685288554807304) (lf 62129454243941) (lf 62129454243941)) (node (lf 16643981323) (lf 7305631313796454940698) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 13490069641) (lf 900825487919087680) (lf 7305676356389798494246) (lf 13490069641)) (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 918839884214009920) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 8191264170624869285896) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 109961632350236) (lf 104465953325118) (lf 10805715085)) (node (lf 3959857203) (lf 918828889097732140) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987481672) (lf 8412670172889455689804) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 109964048269376) (lf 8781623065464292442182) (lf 15944730714125)) (node (lf 69823350956087) (lf 9371900851529957670964) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 9372063007504822370404) (lf 1859683) (lf 1859683)) (node (lf 3342697) (lf 891794095449096212) (lf 3342697) (lf 3342697))) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1080983764853276726) (lf 1646665) (lf 1646665)) (node (lf 60480320978986) (lf 7305631303900850290696) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035913685531148316) (lf 84669375217690) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 90117) (lf 94567328563244) (lf 738678305187987488) (lf 90117)) (node (lf 1351717) (lf 7379472334386467536924) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1080987063388209206) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574827) (lf 6493992579054663139336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352267) (lf 105562445267008) (lf 792724800862027814) (lf 352267)) (node (lf 26391299309604) (lf 8486511165991677591580) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714443) (lf 8855392024062220468288) (lf 16040714443) (lf 16040714443)) (node (lf 66528440295513) (lf 8191327221019652587528) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 792721505079361672) (lf 126454307012636) (lf 108863999754308) (lf 792721505079361672)) (node (lf 12148170915) (lf 8855392013067104190508) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554312) (lf 9371900864724097204300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 855760901994168332) (lf 3277083) (lf 3277083))) (node (node (lf 17594132365324) (lf 125357211287616) (lf 111057654382666) (lf 17594132365324)) (node (lf 96114251527134608856825886) (lf 8412724202890844700724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 1144050653250650218) (lf 7181492323) (lf 7181492323)) (node (lf 3342703) (lf 81370840432660) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597573) (lf 900818886352863239) (lf 891813892027105312) (lf 1597573)) (node (lf 15369281669) (lf 8486313007608072929308) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 8412580091001303466042) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144046262788341934) (lf 6494019600652427411464) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112711552966797) (lf 1008922873824018516) (lf 7453376409769309945894) (lf 112711552966797)) (node (lf 7449485359) (lf 9150666010240467468316) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1144019866924957760) (lf 6107603027) (lf 6107603027)) (node (lf 69826371108926) (lf 7969660049559096819724) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 46731190509587) (lf 11543593004) (lf 130854232637544) (lf 46731190509587)) (node (lf 30239992635415) (lf 864790088797044788) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 8855446078252865290324) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 828747003763834900) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 116561923440716) (lf 2080595991) (lf 2080595991)) (node (lf 4362584096) (lf 864793387331960886) (lf 4362584096) (lf 4362584096)) (node (lf 57181383196708) (lf 8781280757807751200776) (lf 57181383196708) (lf 57181383196708)) (node (lf 442379) (lf 891813891356016662) (lf 442379) (lf 442379)))) (node (node (node (lf 1409392645) (lf 109960491499574) (lf 891800692518862880) (lf 1409392645)) (node (lf 11208532105) (lf 7379562406379015110684) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 8855392020763685584954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175186096) (lf 855785093397463048) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187979) (lf 1144034161448697946) (lf 101166478917674) (lf 1187979)) (node (lf 16040583343) (lf 954857684640120876) (lf 16040583343) (lf 16040583343)) (node (lf 46734747664404) (lf 8855392028460266979400) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178761) (lf 693631315408535564) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248516) (lf 136351522422836) (lf 8191327250706466537534) (lf 954862087519248516)) (node (lf 34088820228122) (lf 7822284277342989189172) (lf 34088820228122) (lf 34088820228122)) (node (lf 69825364451407) (lf 8486511200076538052698) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227973) (lf 8191075026037589147668) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 105560230330422) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567)) (node (lf 15033524320) (lf 999881586957221910) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 1122439) (lf 864793392365174842) (lf 855785095276511268) (lf 1122439)) (node (lf 58827831877675) (lf 8486421093999130017820) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758972044) (lf 7527172407557188288576) (lf 13758972044) (lf 13758972044)) (node (lf 2023543) (lf 74772159954952) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 131950724382826) (lf 8191210149419573297200) (lf 1140957193)) (node (lf 16174686381) (lf 8043681230626878980140) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 9150611991234194735176) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 109963645616186) (lf 130849266532420) (lf 120409073885339)) (node (lf 1581237) (lf 8265060178308352278580) (lf 1581237) (lf 1581237)) (node (lf 53332689952801) (lf 9150666047623862812768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 855785094202769428) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453079184) (lf 131956697071716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115943860034904068) (lf 112157300195382) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 7010456377123196321800) (lf 66527500755017) (lf 66527500755017)) (node (lf 774704907143184412) (lf 828753601236353050) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 155655) (lf 981879286095626284) (lf 7305658338692754096160) (lf 155655)) (node (lf 10773132750418740527108) (lf 8412490002516081475612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 125351439925302) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 8191093033839028895752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 1026930672914726919) (lf 909828290939273254) (lf 1400971)) (node (lf 97318390292621) (lf 9371954881531346681884) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150566950839874437184) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121024600) (lf 5682263784414951669772) (lf 8121024600) (lf 8121024600))) (node (node (lf 1812127763) (lf 139648446742556) (lf 108863999836230) (lf 1812127763)) (node (lf 837768498751226002) (lf 8412724198492798189612) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354476007624) (lf 9371954907919625748556) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211553) (lf 76972793823244) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 136352327729216) (lf 122052770775120) (lf 86322065875085)) (node (lf 140200686117023) (lf 9371954894725486215220) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (node (lf 1105931) (lf 7010456384819777716246) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1204363) (lf 1026919677798285323) (lf 101165808025632) (lf 1204363)) (node (lf 1368103) (lf 900805692213346332) (lf 1368103) (lf 1368103)) (node (lf 118760746303624) (lf 7527172404258653405242) (lf 118760746303624) (lf 118760746303624)) (node (lf 1144045712428351662) (lf 7305676339897124077576) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046286980976582794) (lf 1080980466318344203) (lf 891803992664358950) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7379508371979579588652) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8043699260418551283784) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 5682272791614206427148) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10182836931262867980292) (lf 12080037940) (lf 999903577189679166) (lf 10182836931262867980292)) (node (lf 531458844581576726) (lf 1008905279020384308) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 120410617757850) (lf 1026937270387376212) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309867) (lf 7453178241490100633620) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 126457528238156) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1008908577555300406) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369781412) (lf 6124985639985762959368) (lf 15369781412) (lf 15369781412)) (node (lf 12886007872) (lf 101165136936982) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 4630814725) (lf 119856096297014) (lf 87967910199328) (lf 4630814725)) (node (lf 12416589989) (lf 9371810766343270563868) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 8486511182484352008250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 855777393057972266) (lf 1695889)) (node (lf 62126769446957) (lf 1035922479140749356) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551708308) (lf 8486484168583169130568) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 7010483400919983849484) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 13422362678) (lf 909835981346619460) (lf 86871553228934)) (node (lf 12819325083) (lf 864790091615698996) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862863) (lf 9371972930014716657754) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 14630600794) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 954873077803057206) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 675614715459846152) (lf 131407143297191) (lf 131407143297191)) (node (lf 15436144742) (lf 8781623039076013375510) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 891802890871013412) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 9371864809538799108124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8412616123096857378880) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1144046256076603504) (lf 96764003123248) (lf 2214731785)) (node (lf 12953460881) (lf 900814490588217388) (lf 12953460881) (lf 12953460881)) (node (lf 6510288969) (lf 9150620998433449492552) (lf 6510288969) (lf 6510288969)) (node (lf 3227925) (lf 765688909446594572) (lf 3227925) (lf 3227925))) (node (node (lf 6862900449933387776138) (lf 123157785346106) (lf 8781560015069509140550) (lf 6862900449933387776138)) (node (lf 1482909) (lf 8043735278220454035508) (lf 1482909) (lf 1482909)) (node (lf 53332622835744) (lf 9150621013826612281444) (lf 53332622835744) (lf 53332622835744)) (node (lf 3162463) (lf 101165002522644) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1035944469373550646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 693629114774667272) (lf 66528037642313) (lf 66528037642313)) (node (lf 837755296490422283) (lf 828759098794573850) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 7305676353091263610912) (lf 286739)) (node (lf 15369281699) (lf 810733698457960476) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 126450951569462) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 828753600028393480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217805837) (lf 1080973871060746312) (lf 101166210678822) (lf 42334217805837)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708208312) (lf 6272559594774731063308) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14161191059) (lf 105564659515436) (lf 111063023091786) (lf 14161191059)) (node (lf 29140413874196) (lf 8486529189186280128556) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 9150611993433217990732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 7969903243938975268876) (lf 3178789) (lf 3178789))) (node (node (lf 10805813389) (lf 119860189937736) (lf 10805813389) (lf 10805813389)) (node (lf 1144019871287689390) (lf 9150611980239078457396) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 10469212171) (lf 7305649325995941199894) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597587) (lf 1080962875944468532) (lf 855771897110446112) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1008892084880850972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 8486403096093294919738) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856716849) (lf 8781415865796572561416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647185) (lf 1026940571136852058) (lf 1071947978161913894) (lf 647185)) (node (lf 11879702695) (lf 8412526040109193527340) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 918844282260521032) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 112162266251316) (lf 7969885257028256448574) (lf 117110136283283)) (node (lf 16711622837) (lf 1080962874132054068) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 1035944469642133588) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 6051252713483388846100) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 139651667968076) (lf 12819112095) (lf 12819112095)) (node (lf 12953526433) (lf 1116994970222805046) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135)) (node (lf 13422911560) (lf 8191210135125922136086) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 10000375941) (lf 125353654517814) (lf 7010528450110397169700) (lf 10000375941)) (node (lf 828759099600830600) (lf 8265042150715703230492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 9150611983537613340730) (lf 42336231399437) (lf 42336231399437)) (node (lf 64877763379250) (lf 7453340364479616499720) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1302663) (lf 125353654567012) (lf 93463857627178) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 9371783753541599313964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376071191) (lf 8412724213885960978504) (lf 6376071191) (lf 6376071191)) (node (lf 3244301) (lf 720652911562194956) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 15033172022) (lf 111056043720772) (lf 50031738724379)) (node (lf 105015911276699) (lf 8043681235024925491252) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479630) (lf 9372026973210245202010) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195211) (lf 8191093040436098662420) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 1035937872303685686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 8191029983444245594120) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 16107044875) (lf 828750302701420570) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 1188989884648439812) (lf 1116994970222805003) (lf 891802893152731172) (lf 1188989884648439812)) (node (lf 837765199746654346) (lf 8486457122796149047324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 9150485886046581620800) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 891787499989942280) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 10469425180) (lf 104465953226814) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 8265060173910305767468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 1144024264971468872) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 792710507210866700) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 131953878499386) (lf 1071965570347958342) (lf 1286173)) (node (lf 35738356244535) (lf 954862084163272756) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 1144039658134257764) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211625) (lf 909808493555908628) (lf 3211625) (lf 3211625))) (node (node (lf 12013838499) (lf 16643981418) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1144030862041055286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 6272613635771236352008) (lf 61030076604459) (lf 61030076604459)) (node (lf 981870486713761803) (lf 8191210137324945391642) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1106053) (lf 1144008872681259052) (lf 7305703374689027883040) (lf 1106053)) (node (lf 11611185285) (lf 7822230220953321111580) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 1144050653250650166) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203907735727) (lf 747672310303211528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81000834017453136398098442) (lf 1026932874555457612) (lf 8191210143922015158310) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 9150620994035402981440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438225983) (lf 666609715228344332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 119858310889516) (lf 12348883024) (lf 12013756563)) (node (lf 101716973625493) (lf 9371972904725949218860) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033282596890) (lf 1117004865827848268) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211559) (lf 5903651739295679725588) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 13422641224) (lf 2214846491) (lf 2214846491)) (node (lf 1144019321196232862) (lf 9150620987438333214772) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (node (lf 11543863340) (lf 7010555464011580047382) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 872488965) (lf 102263909990454) (lf 972865486348386336) (lf 872488965)) (node (lf 15503581351) (lf 1080949679992520732) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 9371846811632964010042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789599792) (lf 7453277314084833198088) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 385055) (lf 1080983764853276683) (lf 7010555475006696325162) (lf 385055)) (node (lf 12819226795) (lf 837764092583657516) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 8265096218100487585864) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 693631312992616460) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 125356405981236) (lf 972881979022901310) (lf 954848892909928580)) (node (lf 34638576050203) (lf 8043618184630142189620) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338079) (lf 1117009263874359380) (lf 6510338079) (lf 6510338079)) (node (lf 3309887) (lf 720657308803399700) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 981890277923356726) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 666607518621007880) (lf 61029808136231) (lf 61029808136231)) (node (lf 14630838362) (lf 82470351962134) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 73735) (lf 131950724382774) (lf 7010555471708161441828) (lf 73735)) (node (lf 101166882275464) (lf 9150485866255372320796) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336164282380) (lf 9371981919621785370682) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 855758702970912776) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 126453166194790) (lf 8781541985277836836906) (lf 1695903)) (node (lf 16174686383) (lf 864785693569187884) (lf 16174686383) (lf 16174686383)) (node (lf 6375923735) (lf 9150593976835685220424) (lf 6375923735) (lf 6375923735)) (node (lf 3162383) (lf 7453223273088327909388) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 16107044918) (lf 6979977284) (lf 85232590831888008332066826)) (node (lf 1581243) (lf 900818888634728500) (lf 1581243) (lf 1581243)) (node (lf 1144036915530023070) (lf 9371972933313251541088) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211601) (lf 7453250299084138692628) (lf 3211601) (lf 3211601))) (node (node (lf 864779649745649808) (lf 136354475212896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021381) (lf 1144024264971190326) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 6125012661583527231496) (lf 66527500755045) (lf 66527500755045)) (node (lf 16644137080) (lf 7453205266386399789082) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 900799099506311300) (lf 918839882200645639) (lf 8781415882289246978086) (lf 900799099506311300)) (node (lf 26941055131685) (lf 9371900838335818137628) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8043735284817523802176) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 909801898499457032) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 116558702215196) (lf 972881985465417790) (lf 11879456909)) (node (lf 3557187619) (lf 8265096202707324796972) (lf 3557187619) (lf 3557187619)) (node (lf 123709622493385) (lf 8486457149184428113996) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 112163071557696) (lf 999907975907491910) (lf 18143888187405)) (node (lf 69823350956063) (lf 8265123228703135580212) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 1117019159479009382) (lf 6913040483) (lf 6913040483)) (node (lf 3162479) (lf 891794097059708948) (lf 3162479) (lf 3162479))) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1117012562409111606) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320782378) (lf 720650712538939400) (lf 60480320782378) (lf 60480320782378)) (node (lf 1116978478823964700) (lf 891797393983979546) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 738678306798600224) (lf 155653)) (node (lf 29140078338083) (lf 7527046286976412385308) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874311) (lf 1117015860944044086) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929839) (lf 7010501413119470108680) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 1116998270033264704) (lf 855785095410728998) (lf 614411)) (node (lf 26391299309580) (lf 1008892085552283676) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972615) (lf 9150539929242110165056) (lf 14966972615) (lf 14966972615)) (node (lf 66528373178456) (lf 972852293282758664) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1204243) (lf 10469851164) (lf 111063023042628) (lf 1204243)) (node (lf 12148170899) (lf 9150539918246993887276) (lf 12148170899) (lf 12148170899)) (node (lf 123159866671304) (lf 8412724216084984234060) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293467) (lf 8781505939988143390732) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 126456722931776) (lf 8781650089261079969866) (lf 88521223397525)) (node (lf 96114251522628260181950494) (lf 8486511179185817124916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181459523) (lf 9372063014101892137072) (lf 7181459523) (lf 7181459523)) (node (lf 3252619) (lf 5903651740395191353366) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 918833289358835764) (lf 101165807829024) (lf 1204359)) (node (lf 125905692565637) (lf 810733701947621404) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497161414) (lf 8486367067296275890234) (lf 14497161414) (lf 14497161414)) (node (lf 1080995317645164718) (lf 828755799051681800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6346382602072256233604) (lf 1026937269984591883) (lf 891803991053746214) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 9372062967922403770396) (lf 3154468903) (lf 3154468903)) (node (lf 745555) (lf 9150666030031676768320) (lf 745555) (lf 745555)) (node (lf 140204310388959) (lf 8191020978444014092300) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29139004465157) (lf 131952938975276) (lf 891817184522174526) (lf 29139004465157)) (node (lf 34638307581975) (lf 900818886352879668) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 9150593983432754987092) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195179) (lf 7010456383720266088468) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 119860458373196) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 900822184887795766) (lf 35738289045536) (lf 35738289045536)) (node (lf 1876194) (lf 5534689829625983565832) (lf 1876194) (lf 1876194)) (node (lf 1138742) (lf 909828289865531414) (lf 1138742) (lf 1138742)))) (node (node (node (lf 2483134469) (lf 112159514787894) (lf 891800694129475616) (lf 2483134469)) (node (lf 12416589991) (lf 7822284264148849655836) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 9150539925943575281722) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974448) (lf 891813890416492552) (lf 1974448) (lf 1974448))) (node (node (lf 1187975) (lf 1026943869671735392) (lf 855777392252665898) (lf 1187975)) (node (lf 1450033) (lf 981879282806997036) (lf 1450033) (lf 1450033)) (node (lf 48384216432660) (lf 9150539933640156676168) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 139650057355316) (lf 999903577860980798) (lf 3691175955)) (node (lf 32438948806682) (lf 8265006135112823734324) (lf 32438948806682) (lf 32438948806682)) (node (lf 105785658228184424664121374) (lf 8855446081551400173658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260741) (lf 720657311219318804) (lf 3260741) (lf 3260741))) (node (node (lf 53330676293661) (lf 123159932829786) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1116998268757737526) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 6272568599774962565128) (lf 127008828350631) (lf 127008828350631)) (node (lf 15301927012) (lf 82470352060438) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1237127) (lf 900822189384204346) (lf 855774093717782564) (lf 1237127)) (node (lf 32438747488291) (lf 918820093004709916) (lf 32438747488291) (lf 32438747488291)) (node (lf 13758972044) (lf 7822320312737077985344) (lf 13758972044) (lf 13758972044)) (node (lf 8523817079) (lf 972852292208853000) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 136348770959466) (lf 855780693203468336) (lf 2214731789)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 9371972920119112007752) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 112162668904506) (lf 909835981749305414) (lf 102815008776339)) (node (lf 1581229) (lf 8412634130898297126964) (lf 1581229) (lf 1581229)) (node (lf 53332287299617) (lf 9372026976508780085344) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211609) (lf 101165002424340) (lf 3211609) (lf 3211609))) (node (node (lf 1008911880453062800) (lf 136354743648356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 1117004865827602486) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 693629113969360904) (lf 66528037642341) (lf 66528037642341)) (node (lf 810733698323546123) (lf 7010510430214329516058) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 155659) (lf 1008900883591462956) (lf 747685504442744864) (lf 155659)) (node (lf 10773348923200854310916) (lf 8486276978811053899804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1080989262411497526) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 8781388844198808289288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 1026930672914726923) (lf 101166210482214) (lf 1663115)) (node (lf 11611234469) (lf 8486529180390187106332) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 5903624713299868942348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 98967589650476) (lf 999907981276201030) (lf 10134659219)) (node (lf 1482805) (lf 8486511174787770613804) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554312) (lf 8486529206778466173004) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244321) (lf 7453376395475658784780) (lf 3244321) (lf 3244321))) (node (node (lf 10537361549) (lf 139650862661696) (lf 130849266532432) (lf 10537361549)) (node (lf 140200551866543) (lf 8486529193584326639668) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 5903588682303826657288) (lf 15504007363) (lf 15504007363)) (node (lf 9328574471) (lf 7305604289999667413014) (lf 9328574471) (lf 9328574471)))) (node (node (node (lf 1335435) (lf 1035926879670681652) (lf 855771895499833376) (lf 1335435)) (node (lf 56628540137507) (lf 918820090991263772) (lf 56628540137507) (lf 56628540137507)) (node (lf 14497161352) (lf 7822320309438543102010) (lf 14497161352) (lf 14497161352)) (node (lf 1974385) (lf 7453250292487068925960) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 1117009265149542484) (lf 909818391173873702) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 7527082324569524437036) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 8265060189303468556360) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 828744804203675660) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10182981046450943836164) (lf 102266661453876) (lf 104460584517694) (lf 10182981046450943836164)) (node (lf 531454995955236886) (lf 1026919677798301748) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 999919527894007962) (lf 8855464092651374805076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 693635711844433940) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 13691076684) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1026922976333217846) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876132) (lf 828743704423596040) (lf 1876132) (lf 1876132)) (node (lf 12885426187) (lf 1071957876451164182) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 9463472261) (lf 123154631229494) (lf 999887085186564128) (lf 9463472261)) (node (lf 11879620745) (lf 7527172387765978988572) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 8191210146121038413866) (lf 1302667)) (node (lf 62126769446929) (lf 94565113970732) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295908500) (lf 981894677043822664) (lf 14295908500) (lf 14295908500)) (node (lf 3326217) (lf 720652910756888588) (lf 3326217) (lf 3326217))) (node (node (lf 10134634630) (lf 13690830902) (lf 108857020432452) (lf 10134634630)) (node (lf 12550824091) (lf 9150449850652492824628) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862815) (lf 9371981937213971415130) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227975) (lf 7305649324896429572116) (lf 3227975) (lf 3227975))) (node (node (lf 10625756967207516225552) (lf 131956025983066) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1017928978064261315) (lf 981894675969933366) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295)) (node (lf 15435874315) (lf 6051252716781923729434) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1188959098322862084) (lf 102261695397899) (lf 90165322743844) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 8043735265026314502172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 8486403099391829803072) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 891787498379329544) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1144050654123114616) (lf 891809488611885104) (lf 3288473609)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 8120967257) (lf 9371981927318366765128) (lf 8120967257) (lf 8120967257)) (node (lf 3277077) (lf 828759097855049740) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 125356808634426) (lf 972886377069412422) (lf 8043492070650799079562)) (node (lf 1417373) (lf 8265096207105371308084) (lf 1417373) (lf 1417373)) (node (lf 53332220182560) (lf 9371981942711529554020) (lf 53332220182560) (lf 53332220182560)) (node (lf 3277151) (lf 999900282278887444) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 116555346772022) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 8191047997842755108872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 864776894657298443) (lf 7010555466210603302938) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548883) (lf 94567328989228) (lf 765699902952259616) (lf 548883)) (node (lf 125905692565667) (lf 7084360458003596869660) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1144040757645852726) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058063) (lf 7010510420318724866056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 80999653353768227677749252) (lf 1117002668079775816) (lf 1071957877524906022) (lf 80999653353768227677749252)) (node (lf 11879686285) (lf 9371972895929856196636) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 1026926275271098432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708208312) (lf 6493920523659648335884) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10403111059) (lf 109962706092076) (lf 111063023288394) (lf 10403111059)) (node (lf 3557064724) (lf 1026915280154820652) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 9371972922318135263308) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195173) (lf 76972793921548) (lf 3195173) (lf 3195173))) (node (node (lf 10537312397) (lf 123158724870216) (lf 10537312397) (lf 10537312397)) (node (lf 1144019871287689374) (lf 9371972909123995729972) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731139264581) (lf 6493884492663606050824) (lf 57731139264581) (lf 57731139264581)) (node (lf 10470121500) (lf 828753600967917590) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597603) (lf 1116991671687872523) (lf 891800691847757856) (lf 1597603)) (node (lf 10847144912193109417990) (lf 1026906483658768412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 900822187169611834) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454063665) (lf 828759097586614280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385035) (lf 1035947770391609434) (lf 8191327237512327004198) (lf 385035)) (node (lf 12819243183) (lf 8486313016404165951532) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 116560312827956) (lf 8191246185913173721150) (lf 117108525670533)) (node (lf 16711688377) (lf 1144013269854765108) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 8855473099850629562452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326257) (lf 6272613642368306118676) (lf 3326257) (lf 3326257))) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (node (lf 12953460897) (lf 900825483422728246) (lf 12953460897) (lf 12953460897)) (node (lf 61029942616103) (lf 7453151213295266594824) (lf 61029942616103) (lf 61029942616103)) (node (lf 13691347020) (lf 855766399552307222) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 11074117765) (lf 126452897726518) (lf 7305676355290286866468) (lf 11074117765)) (node (lf 101166882275492) (lf 8412616103305648078876) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 9371972912422530613306) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 855758701360300040) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1080989264223535204) (lf 93465468239914) (lf 1433735)) (node (lf 11216124835161333678096) (lf 7379562415175108132908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973270551) (lf 8486511190180933402696) (lf 5973270551) (lf 5973270551)) (node (lf 3260685) (lf 720652913172807692) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 15301640246) (lf 111057654333508) (lf 50031738740763)) (node (lf 105015911211163) (lf 8265042163909842763828) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 8486529217773582450784) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363))) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 109958276907062) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 675614717875765256) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 16107266160) (lf 7010483408616565243930) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1188989885118226438) (lf 1116994971498381370) (lf 90166933454884) (lf 1188989885118226438)) (node (lf 837764100167843978) (lf 954848890023739420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 9371846814931498893376) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 102265050841116) (lf 891817192172601406) (lf 5436219409)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 9150666034429723279432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 136351925076026) (lf 8191327255104513048646) (lf 18143888236565)) (node (lf 69823350956091) (lf 8855392017465150701620) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101313184) (lf 9150666049822886068324) (lf 15101313184) (lf 15101313184)) (node (lf 3228009) (lf 81369229721620) (lf 3228009) (lf 3228009))) (node (node (lf 15235063971) (lf 17046683754) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 1008926169741606966) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830516477995) (lf 7010483398720960593928) (lf 58830516477995) (lf 58830516477995)) (node (lf 1008892087498440732) (lf 891797393312874522) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1138821) (lf 837768490630152203) (lf 792721500716531744) (lf 1138821)) (node (lf 15369347237) (lf 8043591149838238384156) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 7379562422871689527354) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452495) (lf 7969741112153366380552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112710479126669) (lf 1035940073810214988) (lf 855775195645329446) (lf 112710479126669)) (node (lf 3288719403) (lf 9371981903129110954012) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 9371981922920320254016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826908110942) (lf 7305577262904345001996) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14161240211) (lf 123156845821996) (lf 999917876880851032) (lf 14161240211)) (node (lf 12148056213) (lf 1035922479409578028) (lf 12148056213) (lf 12148056213)) (node (lf 423388398255423514) (lf 9150566961834990714964) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1116991671688314932) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 7453115184498247565320) (lf 57181383442500) (lf 57181383442500)) (node (lf 12080701492) (lf 7305703369191469744150) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1409359877) (lf 105562444922934) (lf 999887084515262496) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1144000075715231772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 8412634134196832010298) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974510) (lf 792708306576998408) (lf 1974510) (lf 1974510))) (node (node (lf 647199) (lf 1080983766665396314) (lf 7305703380186586021930) (lf 647199)) (node (lf 16040452267) (lf 864785690750533676) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547396) (lf 8412670170690432434248) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293443) (lf 7305604284502109274124) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519248530) (lf 126455917625396) (lf 999903577189777470) (lf 954862087519248530)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 1144030862041235540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 14227947604) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1008911876090232886) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596166) (lf 5682272789415183171592) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 14630871130) (lf 891795194960723990) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 188423) (lf 136348770959414) (lf 7305703376888051138596) (lf 188423)) (node (lf 101166882259080) (lf 9371846795140289593372) (lf 101166882259080) (lf 101166882259080)) (node (lf 43985633050636) (lf 1116994970223198266) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 1080990363735162982) (lf 855785096081817648) (lf 1695919)) (node (lf 132504104607919) (lf 9371810775139363586092) (lf 132504104607919) (lf 132504104607919)) (node (lf 531476438982475846) (lf 8486529204579442917448) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3211535) (lf 738667311682322444) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 16643981366) (lf 999917870841004100) (lf 85232590957989897410068490)) (node (lf 1532085) (lf 8855337974269622157364) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 1035951066711900256) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 765693305882492948) (lf 3244369) (lf 3244369))) (node (node (lf 1008894837821505680) (lf 139653010145376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926090784102505085681668) (lf 954875276826345526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 6272586614173472079880) (lf 57731273498697) (lf 57731273498697)) (node (lf 17046757502) (lf 720660608143589402) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 1138699) (lf 981890277923356683) (lf 828759099599880230) (lf 1138699)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 972852292208951304) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 119857237147676) (lf 999903583229689918) (lf 10805715081)) (node (lf 3557187603) (lf 8412670155297269645356) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 954875278302806092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 101164465651724) (lf 3162395) (lf 3162395))) (node (node (lf 17594132414484) (lf 116561118134336) (lf 8781650087062056714310) (lf 17594132414484)) (node (lf 34638576148527) (lf 8412697181293080428596) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 9150666050922397696102) (lf 7181475939) (lf 7181475939)) (node (lf 3244399) (lf 909808493958610964) (lf 3244399) (lf 3244399))) (node (node (lf 12013887651) (lf 6641602571436743295004) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1026943867054456886) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 720650714149552136) (lf 58830449360938) (lf 58830449360938)) (node (lf 1144000075715018763) (lf 84669375315994) (lf 1144000075715018763) (lf 1144000075715018763)))))) (node (node (node (node (node (lf 286725) (lf 864785695783780396) (lf 828753601639006240) (lf 286725)) (node (lf 55528894275619) (lf 7822194192156302082076) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 1144037459110920246) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 7305649318299359805448) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 1144019867797536832) (lf 101166210383910) (lf 1155211)) (node (lf 26391299260428) (lf 8855446047466539712540) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714439) (lf 9371900858127027437632) (lf 16040714439) (lf 16040714439)) (node (lf 8121139304) (lf 999873891047030792) (lf 8121139304) (lf 8121139304))) (node (node (lf 1543675923) (lf 131951865233436) (lf 12348686404) (lf 1543675923)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007636) (lf 1008918473831350348) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326235) (lf 891789696731480076) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 12885770304) (lf 1071967769371410506) (lf 88521223397517)) (node (lf 140200686117051) (lf 1008905279691817012) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 6125012669280108625942) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 981883684142137396) (lf 972878685319921696) (lf 1335431)) (node (lf 125906229436549) (lf 8855247889082935050268) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490503816) (lf 9150449853951027707962) (lf 13490503816) (lf 13490503816)) (node (lf 1144046262788145326) (lf 7010528434717234380808) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7526974222789667537028) (lf 116557293109332) (lf 7969885243834116915238) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 810742494550982700) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 9372062987713613070400) (lf 6107586627) (lf 6107586627)) (node (lf 140203773386943) (lf 666609717644263436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190509573) (lf 136350985551916) (lf 104458973904958) (lf 46731190509573)) (node (lf 65425170161687) (lf 918833285130797108) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060489244826) (lf 9371954912317672259668) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244331) (lf 693635711039127572) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 123158993305676) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 954865381221548086) (lf 4362469408) (lf 4362469408)) (node (lf 15369781412) (lf 5682263782215928414216) (lf 15369781412) (lf 15369781412)) (node (lf 12482723851) (lf 101165136740374) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 4630618117) (lf 116557292929078) (lf 8781541979780278698016) (lf 4630618117)) (node (lf 11879637129) (lf 8265006121918684200988) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 9371900854828492554298) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974947) (lf 909828288926007304) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1035951068926492768) (lf 7305766430581369323562) (lf 1302673)) (node (lf 35737416622125) (lf 1008900880973873196) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 8265123239698251857992) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 12482723894) (lf 8781650082664010203198) (lf 10256632915856606773254)) (node (lf 12819325107) (lf 8412580087702768582708) (lf 12819325107) (lf 12819325107)) (node (lf 140202833862875) (lf 9150593986731289870426) (lf 140202833862875) (lf 140202833862875)) (node (lf 3342661) (lf 8781370836397368541204) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808796176) (lf 125358956118106) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1144019866924613686) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 6493929528659879837704) (lf 135805726941383) (lf 135805726941383)) (node (lf 15301640203) (lf 8191327228716233981974) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 855774096133701668) (lf 1368199)) (node (lf 58827831894059) (lf 8855355975473992138780) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679500) (lf 8043681241621995257920) (lf 1679500) (lf 1679500)) (node (lf 8121147495) (lf 999873890375729160) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 139647305891946) (lf 891809487940780080) (lf 3288473613)) (node (lf 132504104607917) (lf 8412616112101741101100) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973385289) (lf 1035937872572366920) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773))) (node (node (lf 120409073901723) (lf 116560715481146) (lf 8191264204709729747014) (lf 120409073901723)) (node (lf 1581213) (lf 8486421107193269551156) (lf 1581213) (lf 1581213)) (node (lf 53332622901328) (lf 1035953265735155812) (lf 53332622901328) (lf 53332622901328)) (node (lf 3227993) (lf 891813891221798932) (lf 3227993) (lf 3227993))) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1008922871206674486) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 7305604282303086018568) (lf 62129454227529) (lf 62129454227529)) (node (lf 810733704162213916) (lf 828755800259641370) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286731) (lf 1008900883859898412) (lf 747685506053357600) (lf 286731)) (node (lf 11611185315) (lf 774704904928591900) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 1117018059967332406) (lf 48933703852101) (lf 48933703852101)) (node (lf 110620845065368920025317422) (lf 6272640657369000624136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 1026930675532202056) (lf 972878685722574886) (lf 1155085)) (node (lf 95119232770189) (lf 1026906484061798428) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1008911876761583680) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712122584) (lf 6051198665889813790732) (lf 16712122584) (lf 16712122584))) (node (node (lf 10403094675) (lf 11543167020) (lf 108864000032838) (lf 10403094675)) (node (lf 3557179428) (lf 1008900881645305900) (lf 3557179428) (lf 3557179428)) (node (lf 1794139) (lf 1026932872340865100) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 891789697402585100) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 112163608428616) (lf 1071978764487688286) (lf 88521223348365)) (node (lf 140200551866527) (lf 1026919678201331764) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331)) (node (lf 136348770959367) (lf 8191048005539336503318) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597579) (lf 98965107064884) (lf 7969849211738563002400) (lf 1597579)) (node (lf 56628540203047) (lf 954848888547098652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 8043681238323460374586) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 765686708812726280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253969) (lf 1008926172627337306) (lf 8781559997477323096102) (lf 253969)) (node (lf 7449600047) (lf 7822230229749414133804) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 8412634141893413404744) (lf 14698569923) (lf 14698569923)) (node (lf 140203706269886) (lf 7305586270103599759372) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10182981059645083369476) (lf 105565196386356) (lf 1071961172301348926) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 1035926877187260468) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 693635713455046676) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 131955086458956) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1035930175722176566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7010429355525432049672) (lf 1892455) (lf 1892455)) (node (lf 12886040640) (lf 7305766419586253045782) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 10000343173) (lf 125351036895239) (lf 828753601907441700) (lf 10000343173)) (node (lf 12416491657) (lf 7822320292945868685340) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 8486529196882861523002) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 855758700554993672) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1144037459983581280) (lf 855777394668585002) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1144008871808253996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14497259668) (lf 8855419050058031251528) (lf 14497259668) (lf 14497259668)) (node (lf 3178765) (lf 7305631306099873546252) (lf 3178765) (lf 3178765))) (node (node (lf 10604437638) (lf 14227767350) (lf 972886377069330500) (lf 10604437638)) (node (lf 12550758555) (lf 7527172400960118521908) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612367) (lf 1117012562409242714) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293511) (lf 7453223277486374420500) (lf 3293511) (lf 3293511))) (node (node (lf 123705863954589) (lf 136354072559706) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150531) (lf 1008916274136809526) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846534) (lf 7453160220494521352200) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 15436177510) (lf 6125039693076896153626) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 9740205138888510980100) (lf 102263910383674) (lf 90166933356580) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8265096193911231774748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 900825485704495168) (lf 6376005711) (lf 6376005711)) (node (lf 1040503) (lf 7969885227341442498568) (lf 1040503) (lf 1040503))) (node (node (lf 5435957257) (lf 94568469331996) (lf 891809490222497840) (lf 5435957257)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 1080973869248757832) (lf 8120901705) (lf 8120901705)) (node (lf 3293461) (lf 7010555458514021908492) (lf 3293461) (lf 3293461))) (node (node (lf 8043618172539944263818) (lf 126456320278586) (lf 999907975236288582) (lf 8043618172539944263818)) (node (lf 864793395117523100) (lf 8412670159695316156468) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 123710025179297) (lf 1080989262411546724) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 101165002719252) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 1080980466318344246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282160193960349040712) (lf 693629116385280008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 864776899690758172) (lf 101165405372442) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548899) (lf 1080958477897957420) (lf 7010555469509138186272) (lf 548899)) (node (lf 125906229436579) (lf 7379508363183486566428) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 136347495776310) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192058031) (lf 7305658325498614562824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000833945388945089052676) (lf 1144024265575612488) (lf 855775193229410342) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 1035913683316555804) (lf 11611185293) (lf 11611185293)) (node (lf 101553901283135817486237712) (lf 9371972915721065496640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16711876792) (lf 828743704692031500) (lf 16711876792) (lf 16711876792))) (node (node (lf 12013723795) (lf 112161729380396) (lf 118759604551760) (lf 12013723795)) (node (lf 12148170901) (lf 8855464070661142249516) (lf 12148170901) (lf 12148170901)) (node (lf 51683154083866) (lf 1035940071595622476) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227941) (lf 5682272796012252938260) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 125357748158536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588751483038) (lf 1035926877456089140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139264549) (lf 828739306377019400) (lf 57731139264549) (lf 57731139264549)) (node (lf 11543830572) (lf 7305658333195195957270) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 7158066364012550996100) (lf 1116991672963498036) (lf 909815090625675296) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1035913683047727132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8855337977568157040698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796432) (lf 7010555456314998652936) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 647179) (lf 119853881704459) (lf 999890383721447462) (lf 647179)) (node (lf 16040468655) (lf 810742498040643628) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 9150503904843137646664) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 119858847760436) (lf 891817186803892286) (lf 117110136283269)) (node (lf 136352328261812) (lf 7379535397975390371892) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332690034719) (lf 9371981933915436531796) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162431) (lf 828750302298767380) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 918839882200645686) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 666607517010395144) (lf 57731273252903) (lf 57731273252903)) (node (lf 14228185172) (lf 891795194289618966) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 11074183301) (lf 126453166161974) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 96768164659336) (lf 8486403079600620503068) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633099844) (lf 8855473085556978401338) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023635) (lf 7969849198544423469064) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1117018061242564708) (lf 891806190077001770) (lf 1695879)) (node (lf 11216124835161333661712) (lf 7822284272944942678060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376022039) (lf 1008916274808094792) (lf 6376022039) (lf 6376022039)) (node (lf 3293453) (lf 7010501415318493364236) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 15435874358) (lf 118753162035268) (lf 50031738707987)) (node (lf 102816351084699) (lf 8412616116499787612212) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479582) (lf 1026943867457142880) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342667) (lf 6494019607249497178132) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454621) (lf 15033253984) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 1080973869248479286) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 5903651732698609958920) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 16644104312) (lf 720660607338283034) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 13490004101) (lf 1144016569262653498) (lf 828755801064947750) (lf 13490004101)) (node (lf 837765199679471754) (lf 8855392004271011168284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 8412634137495366893632) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 909801896888844296) (lf 974903) (lf 974903))) (node (node (lf 9731940489) (lf 105563585773596) (lf 909831590682116158) (lf 9731940489)) (node (lf 3691421747) (lf 8486421102795223040044) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 9372026963314640552008) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 101164465553420) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 139650460008506) (lf 972886378143219782) (lf 18143888236557)) (node (lf 35738356211759) (lf 9150539922645040398388) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101264032) (lf 9372026978707803340900) (lf 15101264032) (lf 15101264032)) (node (lf 3309929) (lf 81370840334356) (lf 3309929) (lf 3309929))) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1035947767908483126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320979018) (lf 720650711733633032) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026906486276390940) (lf 84667764604954) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1204357) (lf 864790088797028363) (lf 792721502327144480) (lf 1204357)) (node (lf 12148056197) (lf 8264952078723155656732) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 8191102041038283653128) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 1080976070084001868) (lf 8781505954281794551846) (lf 112711552868493)) (node (lf 3288719399) (lf 1116978477548781596) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1080969471202246720) (lf 1728595) (lf 1728595)) (node (lf 69826908110910) (lf 7453151215494289850380) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1220629) (lf 125355869110316) (lf 122058139566174) (lf 1220629)) (node (lf 828761849185206420) (lf 1116987273641803820) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 6125012668180596998164) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1144013269855191092) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442468) (lf 630578719991365640) (lf 57181383442468) (lf 57181383442468)) (node (lf 12080734260) (lf 7453277321781414592534) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 2483101701) (lf 109955995058183) (lf 87967910101024) (lf 2483101701)) (node (lf 11879637157) (lf 7379535384781250838556) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 8486421110491804434490) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186096) (lf 8191147077034557440008) (lf 16175186096) (lf 16175186096))) (node (node (lf 647215) (lf 1117012563684425818) (lf 792726999885283370) (lf 647215)) (node (lf 12819226791) (lf 900814488306368556) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547348) (lf 8486457146985404858440) (lf 48384216547348) (lf 48384216547348)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 954862087049461892) (lf 12080463924) (lf 104460584615998) (lf 954862087049461892)) (node (lf 34088820293674) (lf 7379562419573154644020) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376087631) (lf 9372026969911710318676) (lf 6376087631) (lf 6376087631)) (node (lf 3178821) (lf 7453205263087864905748) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1026926274868150326) (lf 5033730115) (lf 5033730115)) (node (lf 4353900032388126785574) (lf 5903633718300100444168) (lf 4353900032388126785574) (lf 4353900032388126785574)) (node (lf 15033491552) (lf 891795196571336726) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 319495) (lf 139647305891894) (lf 7453277329477995986980) (lf 319495)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 1679562) (lf 9150666026733141884986) (lf 1679562) (lf 1679562)) (node (lf 1728691) (lf 891787497708224520) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 1117019160754192486) (lf 101166881570864) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 531476438982475798) (lf 1026930673317609544) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 17046683702) (lf 118754235842628) (lf 120407194837147)) (node (lf 1532077) (lf 9150485879449511854132) (lf 1532077) (lf 1532077)) (node (lf 53332690018385) (lf 9371981940512506298464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260753) (lf 828759098391920660) (lf 3260753) (lf 3260753))) (node (node (lf 1008911880453079196) (lf 126459138850916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681079912863791333380) (lf 1026932871938015286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 6493947543058389352456) (lf 66528037642343) (lf 66528037642343)) (node (lf 17046683659) (lf 720660609754202138) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 7010555472807673069606) (lf 106507)) (node (lf 24741897609229) (lf 981870487788011548) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8412670166292385923136) (lf 13893198023) (lf 13893198023)) (node (lf 139654621749478) (lf 999873890375827464) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 11879456905) (lf 123155772080156) (lf 104465953521726) (lf 11879456905)) (node (lf 3959873587) (lf 8486457131592242069548) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026697) (lf 8855392030659290234956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 101164465848332) (lf 3195163) (lf 3195163))) (node (node (lf 17594132414476) (lf 119859653066816) (lf 1071965570348154950) (lf 17594132414476)) (node (lf 69823216705591) (lf 981883681927544884) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806339) (lf 9372063008604333998182) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 909808495569223700) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 774704901438930972) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1035951066443415606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999)) (node (lf 810742494416699403) (lf 738678304382681120) (lf 810742494416699403) (lf 810742494416699403)))))))
set_option maxRecDepth 524288 in
private def p33650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a41fa52db8cf61a3a8dec3c3237946560339194a50b19d4329406da50a01b26dacdb502f2367296cc1b1243f019490f52d7810204240ba8158a5ab04340a6c065029949460769250829301940a4472586d204e2119c05f0e4e08cc3924f3f9e7e05dc0ba8e9e9e7f3b440bc8f3ea5a70a84078839f059d053e03281b1029d49fe0d2805f064a49fa968c1b5259f0d940ed52cd80b601b2965c1b50ade0772964c56f03bd0fde03483f6a41b06d42ad473b8ade1ce60da85588e3b1dbc39d43858556069419d920d070a1c743c287389f4b422c1928fa48eaf1cf43ab46fd8f0e1bf2963c07f01ce0a04022809484671e143c487170e3a1cbc10682330bb20b42962c107028d05260d88148a58706c406f524b880a492a8d1c08b234549b633886528a27144c329476d80be08ca060c545018249b43b646e18dc20302960c05f064a48d295fc4a523494af62508652941b283404c52bb85b6037a376c77f0dd94ae63198496a56f0e7c0e352b58e921b0a93bd277039910ee1e0843aa46b48d406052b3854a48323a9c7890ea51b6e04582b101bd111e046844680e3016c06086db0f0e1b0c038800724210ba617480de8897023422552b188261252957c55d09351c7e192871ea55b19dc32952ab81f6119a954c03b01314a96235805b07824a92953c05b254b101c1f552a38eb2125a950c0fb0c891b9637280c0887717cc21d529f8ac64a2235cc6c70eb90c9e206805b0d710c8619383210ca54a7619e8652a5371b6c0604ad195a22b741bf8abca4234844119521d864a48728dcc05723714a5602d9294a5331b1c398529781d601d602d8074a52b00fc036529380b648b2932c05b24c94a461cf82d4a47b158c24d521d85561c7e02d923d0ede1c7c1188013000e487291ec05b0d961be491e5235a46a08d2911c0190182488c35a472b8ede1caa947c10d25154a3615b862aa51701940df814a8e871e143a14a0d941a030236ec6dd0181489619d80c1244a05628d4c0c123521252944c0c1093646a68d486daa50f0adc31e5285a4ae071a941c05b01c6025403792818d8e1b4a93fc10b028d09ae19d826aa4fb12942988516a4f7020c135527986ea0e8293bc6f50e1949d63b1873d0db149ce395876f0dad493e04380fb0526493a938c93f24df26f40948904a40f0304903806ea4db1dfc37046e38dc60302935c2f9062149a633792678a721a82932c419008201c2931c5db0d0d498617f837f0681497e17c83408e3303dc38c525d80ca06f40a4525b875a03f40ed47238f0e1c8a92cc7850e39495e38686c78f0a1b1a928c05f24a1495617c830ea46f1c9491b82d0a4a7013c8df5251807a01b2368c7890da1482690482d0a49f0154052524d8f121c9291ad2350e39491602f9244a463066c0bb80c1012e283636d87870d9d1d36073828105a11c66043804d01491afe5068a2304122a32359c7190e3e1acc35f86c30e9e48c236fc6df01811ae606086db0dbe1acc35c86c30e9a48c69188070a49703041f586df24931e143a652478e3e1dbc3a7524583da08ca921c1bd248301940a7523f81be00ac0a5523d80da00140a3523b812a0b3c91cc6d1246f1e243975233a466030237ac7850de948d63c286dea4671b8437b81468e671afc399523180120faa379c7870de548be02e803f01d648b6036922b8182481e90386c28e071dfc3815219a4321c62914c1a3028d489e3c387188dff1e2437f47498f0e1d22912c6ff24471e2436e52218e1207220b7c08902dd487e0868148a43b051c036921b8de648663c386c2a42f1c2c374c7890dd1483e045920ea37702348dd52158d7e1c7a909c57d0bed484638f80c10d7e1b8a907c2bb04e548360f68230a4170b3c904c0c10e5a481e3c386daa40b031c064839aa40719b434f4171811205c2900c4850ab50e56332868687270e5406c8392a3ff184c35551fd83f207ec3304fc19f823e5c2da8fbea3f719e48fcc3350d2147de27f868e813b027423351f58cce178c34251f382a605f28f8c6650d4147be16283a0a3db128425f51eb8ce60fa426e51e981ba15628f3c1f3006d479633886a0a3c707141d151e18cf21aaa8efc11d023619828eec1d70aed0bc68ee866085bb0bc416e80dea3bb00c40198590a3b707fc15e8270a3b30aec13751d7857209c28eac4fd0d1d474e33883790651474627391cf894212f2146c1f1051a09ba8e6c4852361155e1e18556a397023423f83c3089547268e48e7d080a39ba8e4d1c11d02102473651c785a21c643c3872ca38b031c06585548e6f1e1c39b51c38196036c0ee51c18836100c73943ef80d20fba8dfc06301fa01ea37bc77f0ded07d606880d7006d07ce0f981f50cc146f6034847f07dd46ee240844aa3730c6c09c51b781fa06c40ed51b58c7a191415b91b38912037a8d8c1b50aa91a5633d86948ed703f40d881dc83cb1e1c3b541df83ca031c0ef51af8a021a5a8d6c6790d2546ae24a874923531e1c3ac51a7856e18a22abc08d08fe110a2a9c2210b59089e2ab80db0aa5085e1138217006d46962198514a3470af413951a18866146a8cfc5cb2329467608e816ca33719ac3445199895612b401b51978d12192c187514785fe0dcc19f509ba28e44d42dd909aa32b07dc15c823ca32714c48c8c4a50a2931a627684ef18d1342624784931a11) (ReplayFast.packedGroup 6 0x37aa04c48707e9501e158828903e209baa02c1b3056a0ebc1c8405180a201ea674c5e90bca33a2a01c5df0bc6176c67054018946145a9ffc57d0b414ff6228844f1d354fee16583a0a7f303e475053f784f649ea91bc5f3246d49ce13e9272a7eb015c09f5273812a49cc93d53f38b9608f29f8c7030daa025a9f7c1a3021605629eec04527b94fb615a8390a7d71ae424b530d80924c329f4c08b0576037a9f3c10702163a2a9f2c6b50d894f8e0f5827f24f54f8614e81eb04f609b29efc47b0b660faa9eec4510502026491c82d0a7b718cc16a53d9836e4f5e08a814aa78311fc9e053d583720d5415d8390a7a70d548ec53d181f602a2306c2630c0643422a1c5430c1a1a729e7c5e107d245c29e6c4a109ca12fa9e5c57b0b3d4f2619a86968287043c0b5413d8286007c09e53c78c061a7a9e2c4a909914f0e2448628a7830f0c1f853bf8942139c25f53bd8d1e19542d353bb8952132a28ec5410a394ee625484cca76f0dd41a153b585da18fa9d9c66527254ec617b837906554ebe32d85a4a75b138c2b853ab89d212fa9d4c6030bf5146629a8518a74f199434453a5897e4e8e3248688a743162c2c48036a73f12a429242e98cae149216cc2d905d14e7630d861927374e5c2ba53998c36037a9cbc1d5039e037a9cac10103b54e4e2718688a723070c2ba538f85960a129c6c12903014e2e2748688a71319a42f28684a70f0be41a25385857a4e0e0f88270a70302140419376a6ff198c344537d892211629bdc08100fe4de60e2817ea6ef15f42fe53758946146a9b9c05f0e9e492490a86df001e1db29b8c08508ee1dea7f9c08701f2037a7c7c467088d3e2e7c581a326e13e2e7c78f8b03563fca7c7c1a9034a06b47c75371834e06947d9536f8782103481b536d890a06bc9b0852103aa15529b5c04300ba03949b587870de61b3a9b5c17b01294da602080ed083201ba9b3c2a1073e1b8c38e8380a56b0104200903787d64ad40374ed19da2115481b5365809a029a9b1c11502914d86290919ca6bf032c0648626a6bb18bc2d9860e83e719840f980370b1208a2036c39f033e01b29adc1a9064a051a9acc10f035e06140b5535781d2011c22a8098a66f05ac0b7811d0a4948de13d81eb246d46de99b91b6a6ab00fc03753538a1e15528c0d18108de11e48b25181a30211b48b353518066044408983f7269f17042e38660a657069c995534d878e0f14330522581060a9c91250f7a4321db27d2cfa521ed4d2e14a81950e314d261b08390a68f186435453458caa1a429a1c42300f54d06361933f88de1dea99ec1b307214cee01d841308aa4ce60379281012d4cde16f8718a5870194961533581b2076a999c57b0b414c6e071931aa66307041c8532f867606940ac532d8366076a8d9c1c123654cae23c9210a653052c01983eea64f072404b86d10e154c462449310a64b12141fb5323853e16d4318860ea3670b0c8d95321890a0fd298fd25703914c7624283eea6231a9c988531b80764b3298cc455012d4c5e06480c707214c562b281c88d771bdc35d531385fe0d028e3c29f0b6a18c48e3876ca4431dec91052a38ef64a8a988c2c30c514c3e0188228a61b12ec096530b8d4e4c261cd835b07314a9e13c92a6a5fb4bf41c853078b5e0fda982c6a70ab54c0e19c8158a60307cc11452ff8d8e01ba923c5b7248e491297ec2c30d514bee2db92f9877a0faa97bc0dd07214bd616192f3890e037a91bc29d246e09b2978c75909294bbe0c980a4a5db1a9c1618398a5d7064c0ed52e986e20e8a973c339073a0e42972c19b02ea00f403652e38da61b1c96652c5834e1dea958d2cd243648a2954c2f7061d1c9e10587170e4d48ee0738045050248ea953c17301494a6e1fc850aa52308d4923d24707d548ee03f923a941b01fc506521180be484291ac05f246948c607292308d670184359522f833a48ba1c2c05f070909ae041826aa50703bc958523d88de48f28e0c2a1252110ee042843a8f1301fc9414787833a4b123c2c46d254d1e0e03f92a88f0310748e0407380b601ca037c05b00dd056604081588463017c118409980fe0262136c08304d9056e040815a82bb02040ae43eb80c20faa04ac07f012910e60428438846f017c11b423580be08d20a3c05d028d10de0428436812f01fc04b409b80fe026a3bfc49108ad1ade3c286b68eeb1e143ba47678f0a1d9a38bc7850e2d1bae3c286ea8ef71e1c94d46b18f0e1ac23bcc7870ef51d463c387508e7b1cf43c147778e7a1de23b8c73d0ee11d8e39e87628e8f1cf43a3476f8ede1e023b4c76f0eed1d063bf87688e1f1dfc38746b58f121ad238ac7890e811b063c4871480331b0400c46bd8d7a006235dc6bb00311ade35b80188d6b1ad400c46b18d620062036c0eb00b601b2970c33b034a0a9c1c052b380be4aca914c10b00ba48a296bc19b25ad496e0d9925aa5bf19ec8fb51db8116476a8ebc08b23ad476604591d8a5bb15bc8e6428d81160a32221c08d088502b604380ac8153021c054519f80ce467a222c08d088911260468448847b019c11e4277811609da137c08b04dd09c6045827084e7022c1394275811609d21f8c06907e101ee031807a814f021c05340a5810e0292055c0870155052e032814aa33b02248ce416d811205b20b5c08902d50fce03483f287eb)) (q (ReplayFast.packedGroup 6 0x42a63e58063080a101c201929b1d090e5e1b08396a06f0f0421b4fc79f8e36340bc8dd69f8f05ec0ba8d8a9f8701a40318dbb080a36ca741c017000e40da3e5ce830f963f0c7e390a907f2035c06985050aaa12a4199879d0f420bdca47549585ee23327e3c06900c6109c3d847cb8d2219ec7e387cb292a019ca4c9090a93f010403783df29231c5436252b5894247aa8c7c66f0d4142a60348063215245ec20f8e70a153101c2028e869d0742a47e1918f256a01a40318e83080e45d295acfc70d1d463e88e87b0a15342a488ec06900c610aa85ac3bd25693f0e7e18fc729221a3a854c7bf09d61ec27e3c0d701a6463a7e1d11d066a52440338fc3216a01947e380d501a61e84192949f22853f0e03290a91f85528638a83dca153447419a84d5292201a40698067215203543d08325226a527ea318398a92f189c2eb511da922525c88e549d8cda526e303869ca23b0194034911d221a13547d454998b6e447aa4bc0d701a61a4c8c7c6790ab142e609d836b027d42de8c790b7215216cc85c518fa31e45ec2da917ca31f16dc2dd918ea92b01a4886549386f24792a48c4e30ace1efaa47c311291b047c266548b8b0e1752a44c29f24211ace359876c8403196c32f8200a90f13b4540548583d2520e156876ca903125497fd2ff0eb951fe02680f700f51d56235844f086e0f743a18754a4e7121c1f8470581b6032c0f14005867609f43828159000a004c93947058e0a1c0c39586d504d6001c04a547d8a220572939c29d24e551ee07c8187014951e61e58660a8ef148c2ab4237854a08daa3ac1f704e151ce08c814aa8e3015c2d5546f9f1e118aa36c42f0bed51ae49d890128d304a44dc523f80ca48faa33c9570bb62552a32c1530a2d518e33c868ea8c3184ca2fc67d0d5151763338684a89713fc26444c187aa130432685a0a86f193c189543587aa4dbe2be859ca3ff192425f50f787a617a42ce50c38c8e1a1a7f5c1b327d13f9e759864d0bed3f8633286848973193425c85a09f13161c2d24f1f8bba3b8e2bd859c9d6714d428a4eab8c02233e2c185f68fd30de41d142df8246021c04582df04320a6235dd0f700dd15ae297856a886313dc34441238f521e9435d81230f360d9c3ca832f0862054c04480871d6e024ca1887b488630cbca1184312866233a218c37f08623c843f0443186e21fa41b3936f0cf210c4349856f0d59233e06780cd011643041cd8f210f79048e1b38123065e20643fd94311142024c78f808701163b8a466c6750b06194a35dd4310d75230e33e91fe915f198c1b886aa91530bfc1bf941a8d770cbc09186bb10322334454944f11d122a6450808b0922239413190c2909b0dc4a0d47878cea15ec32946bb865e1e1c297884b108a1aea425c08d011214a23c3c32f0f4a1e1c422c6790d211e1e19780d1019e03341cd85590f0d1fa6067802d047a1e3633d86908f0f43f41bf87e08d771aec457853911851aee2988541119d10c6015801d1d660d8c09c42618782488a093c4910acd048e1979423011a02243cd944b06ce22a43f4884d1f122124091884b1e4214a4295885f0a5e127c32b865b0cd213a426e869d0d0a0f942d985ff0b9e215a091c8490f1a021c03e808b0112054c9ba9431108a024c2188eb51d5606040bf8261024e048c35d87869f133c5c425815301160224a1b8fe691531e6ca11832f06ce22a4a2e82ff010e0224a1a8153068a3adc7c4827d04fe0d047f58fe1064a08fc7f15435a86a22a2a2ec3630fce0bfc3359255062251543448203023e1fdc27184cb28b7196c2d348a98f360cbc1b3945b1152098c17f80870056007404583451dc605e409d8f589153510c454545ba8861fc2a2cc37f0c19515e1eb859ca8a30f5c25e544ba8965142a2ac20924a9514e2199192a8a30d9c3ca544f85da1912a25d44b289e212478b884b24fb054c93e544f8cd651362768688a89713cca24c6690d11511e11085a69e473cdc79181771d2d51162798688865f0cbc1b2879aa88719ac9c54eb39d8e3b2c19d8eb2a88313ec264543f8bca1f22a1ec21d053150ee17b8310865f1ea41b3832ea87311dc308876f0dc50cbe1d9832ea86f098c42c54359e2e1ef2197c795065e00ac00e81391d8e50ce13187d0a0b73ccc0bb8e8e9d67021c0448eb31d953bbe13f827b1ddd3b5e76b827d20b550c6046808708c53cd62be859e9e43023404485470a513b1e0458f211d8e05dc0bc8f349d8f3c84043808b1d2605d4763542f89e64e9278bc08d01123c5aa16c7950f3e04a43dc542b823e0c427c2c57d04c610cc2fe4f1f84c6239278bc4a90a553ace75983251e2e3e140bd8eaa9d67021c0448fcf1e3e05ec7594fd184c60d12790c0870116022475a8fd102f63c82a0fc37f110d4dbe461837f10953f56239936e9d97021c0448eb99d72507c79c81791d953ae675c8fd4a853021c0448fd31d6e05ec7915427807601bc9408782a84b0dcc1d15423805603340a5542189e6466a760c17b02ea3b02792c4a3097d3ae6792817b1d71507e0ba81771d314996932921b028d50763059202a837098c19f541983fa07fc330541781060a74371515d810a11d43bd503d855606b436f503ba076157c2b2903ca07745742b1903aa82b03ec14580a8a82706e41aa816aa8230404a07c1b301bd5036080940b836a) (q (ReplayFast.packedGroup 6 0x1e0a146c2bb05194d860dd9360a9a709c415e82b10c8553469dc8446a99f16ec35954cd82c614a2a65c08101064e1aa64c489057a037aa63c5830bf952d61eb845aa95313ec2b854a582c645d2a51c6910ba209042d454838cae1a4aa0bc66f0d39500e33d91f8825f12ec09751db86b20d7c8ed52ef81f24bba99cc0e326714d9632e85d4a683486c0374e8384f64b4a359ce830d6508de0f682369e730dcc0e28f38989f17942ef8c4ea63f0f5c9ff52eba32e28a2972c9e3135e0f5c4df529b8a824afa6b5c5e70bc217ac6b55289880e1fd293fd27f19da1804679527f8c0e180c67351c9933e177c4cc440b881647223c0c40b1d021e047424f7996ae32f40948a548817102c7bc52518bb2179c2f28ceaa3af338ca018cdca2f703dc9b24afb96160f5c57d51758952149a8b7c1bb0285435e2c78036a15313cc3424ffb877e113c21b4ff583ee475a7ecc04b0822166c1ef4f9d822a4972311c1ef0479188631080dd0c453e6615080f51f2718d49444f8d8102042c0d192229ef7199c3434eaf85ee194a6eac5bb29051c5e36987170419006e00d8dd50802101c8ba47bb830e029a3c5c4a309791cae02194b4876f1c6c3b6434f8a4605b2146c34905190c6e93d872b282d01663e587d680373754034929b003652946ea401b8636375400d83b701aa034c062806900ce01641a781070f163abc1d694a903b615bc0b98f7b083e4294876916f053e03b492881ab0d861bf43bd853f0722056c3dd81631ff53dee034806700b242ac8b890ef22f60a7c077925103564d02757c34f00d2019c75790ab22e243bc89b829f01de528a757c06900ce107c85290ed22620a7c07694a2869f01a4032834e9cdf0b2c1d347f59cde104c20c91708f2f092c2d343b78fea0edc03480d501a6031401381db06c20db4137824b1d5e107c8388f0f0f2e435a757c06920e64364788879784fe1e5a3fac3b701a60314975479186da02a200dcdd5003601a48218069083e41121a7cfbd083e3efa00dcdd5063601a43c8834f02ea006c209841f0fea3fd200dc0691e1e006c7fd434f869e15746ea831b01d600f403480651d5e3ef40ce931e9d5f375418d834f0f221574075803d00d2019420f87f5259a1b2438781c9033a066c7c647f580d2006c7884791869e15d46ea831b023e034c012808f02f61e441b0819702e2148c3fa841302f603ac034914b08a23f623fac06900ca3dec7de434f869e375418d80eb007a0354069806900ce019496686c30de61bf43fa90a51f7a3fec0ba93ef25ca49fc19c839d1d5d0d3e6ea806900360d3c787841f1e211fd685487be869f0c6c0bd801b0fea06746ea80eb007a034c0348067004a203485490a51ef605ac1a7834b21ae44c4152871e9ef7019c03490a5033a03ac06a80d3004e0d841b6836704de435c152871f1d5f0e44898480d833a03ac98f47f5863601a40328fa31f7a3abc85487f48037034c0628025003606347bd80a48feb03540348065004e05ec3fa836106da09bc4068f9904fa09fc7ce824b1f2542a62b190a8a98305eca6054c5810607b435a54c181ca025aa5ac17b264d52be32d84cc9cdb4ebc2664dd580d2018c6ea8e5f1cda10447394dd580c637544518e689bab0ffc1fd94b4863752bc03480630636397c739806900c6372e2088e6c86370c6ca5784db00ca018c6e583ff1ba94c7e98f92cca97f1b0c96654afa982106420994bf295d530e1408098a98352fc0348e6f9cde4532a5fc40d08020c6c03284db1f7552f61319146a95b181c2de52e38c0e0de4901529ba536442a7e4c4db1f910c6e97194ad0636102aa5dc1ed242152e615293e2a96f082418a54ad863652949715245854a4912a52c0691ef1528e0d4871ea5c70c6c0348063239239cc034806323923a1403480632392100c7404f7b86be05aa397c6c10e5d0f9e14f81e90502283404c83e70da649643b645d78722394218dc31b0bae3dec97183fb00c639a2971c31b0bae52d47bdc06311471014a5c45d7863601a40318e6d0bae104472f45d78636018c0348e728637138c45185d7295a3dec20c831b09fa1f5c465c6690d090c6e200841300d20194012801b25c645bc7de856f027e04ec821831b02e603ac0ce88cb20e14a6e20f910e9ef701a47bd914d22eb10348ad4f7b80d2101c737c41f22a1232e98f92949147528c45188cb0817101c206840a919752b43e588cb00d2018c27791c91d09228ea5687cb119601a40318f7b114613d494d8e6f229e10648bb4f7ba946035c06980691ef645d4a5284c89f87192c1884f7ba95a1f2c27788ca9ef33de420e841f22ed3de68b6842122e1175e03480630bae36cc7bc841f1ef5175e7e184070bad3f0e0318fc31b6d52b62ae84eb215252b41fc87cb0a1652daa5cc3ff1cc552de0318e7ca96b018c74054b38b0e169a918c081246152b685494ac8817102c8c454ada95a52bca58c40122b552be0349170a95b0fe43e58421081a142c034916c8baf10347c145d38bae19542e954a981a603140f14fcf833a3f3a971d10b0802441a7ecc03b25c6025a75ecebd1fb205e47674ebd82f605d475e50a9a952107c20e90a907f21f2c034850b22ed52ae332869ca95313ac03490a900c639bca51c3f92945529e0518466a94b12a42aa54a38f96142aa4cc1e929114a6e1fc87cb0a05) (ReplayFast.packedGroup 6 0x2c4a522c42f14ea56cc539957f242617fc2e9822b276a291457c8a2e941756d481d89fd14162c0467e809316e634ac1048be3050d2bfe332868909c61092505d5b513fa40ec5054af380aa02b2505c42f2afe282c54e8af306b610bcad995af2afe34bc6948c7f2b1611141e5952f14d22fa254ed5af16dd282e5058af30cca2bfc5b0809308b62a745eec6890d0e138c20a842519792d8667c8209061e0bdc5ee4affab662bf457f92130bfe174c5b093b515ad2d861158ac315f30bdc8e94af39a062c1c6988093153b0824535d213050e17fcad04a0b96c22de45b7857d242617fc3058b7121ee2d4432185d3048e109a4fec36120762bcc4fe8a0b14ca283c53595b5151d29ae10483d714d62a7c2d0864d0af612f454b84e325b529ae2d0864d09d212f2505d5b51415298e54e8a8b14c3199ca224a0ba0760d8457989fd16d227f42178a0b14c6298457c8a95152656cca018a8c94c3298453593ab145a15f410484b905ee49b2531d57f085e298c57c8a9514922a4cad9958b151a111433d83cb0b9e28d4534c5ff2a99298eabf842f14d22984535958b242656cc22285ff14c60f2ca974a0b885e56bc5054b6986c22da2a5ac20925512da6274959293fb55fc2178a2913fa28945b49543088a120c58995b314452da62178a251432288457cc3d726ee116c13f931e95e756d481d8af316d2035e094957f085e2be406b8093296a116c1e88cdf084a51e627191ec81af035c6875391879251e257ccaf92b0e2c525b4c42f2b6a2ada579d5b515e52c4ea5985d3047e190a579d39120762bcc58981292756024c5b4938ca75710bcadb95b3296e344c7c08d0c962704a421795af16362c64ad98f8116252bce2178af3025210bcadc86652b2e024c9c681510a4e127c9d5559795f6565aadcc1292b6e024c22d818307ae070c2ba942f1ab556dea5b8d14ab2f04a4a17831504123412579d5b70cca2bcc57dd3ad0d112bce57d942f15e52bee094942f06222becacb55b7ab5e2c6a9c8d3912b6b550cac655b38b06182c2fb47278e4e4dda9c8d03b06b64e42393c3d724260aa422d931f012602440f5872727c54e469c895b1885e56beaca9212a7232d1c5b28ab301264e445b4c15116d14e469bc817f27222e0aad6c4e30d2d2f8e162864481af2be45f1820901ad56ae24180deab53195c2934b698a4e0f24ac64ab7956e2e3c5b483d70126116aad3c055014d569617b8f46ab47478c5b655a1858a18faacfcb2d165e51762ed945cab3b080c2d6559b8252566618895978ca2130aacac5ff0c79564e34486490cca1a2c8cb84bd0b362a52ac8c60b24253e0696d84e31f01563e1d185ff06e21abaac6c4452b17120c31e4f4784060c3a798cf311e8e05dc7545589896205a4293558787ae1284261558589d2560e2509450ab0314e42b4557f878611fc222557da27644cc1fd9128aaf7120c3155579894a194a5b5cb6b16862ca45b68b7716f214d41bc91f0aaef17fc9095575811e4de2ab9c4e5274d0b9e173864490574ddc4155571838a274aab7c66f0a821a82ab6c0db073155ae0e28904aad352b46ae5567a326352aab2c5e50bce33c2ab1c0232aa555860119558aabf138c264555d821e04e2aadc1db0ae94d669ac8572aab3554c08784cc87cf039c1f3555789de1a22aaac4f72335554e09c84ccaaa319cc32940d785ee0c4a014c02901ad553e16283a6aa9b19c4aa5c3790d3d55263358686aa8f00cc011813e81af035c2255545825249aaaa0c483057a5502aa1c3cb0b49550613b80350895336627984f519b154fe0db811502d954f62988568aa73128ca9c5421a842284aa9dc5872a5d54e62a08514aa6f07140c155358af617642ce55338af64a1617b9284aa63141434b552f8cf6173aa96c12912153ace2518eb289bb12f426e83fb0acd54ae33c93468f030b8c321440b88161e02a94c12911ed549e0e28568aa4b03d4951550f8942543aa91c4830c81548625093aaaa3f03640f1551d89da51222dec3e90b79546e30194aa8bf7182c2fd551983e216aaa8bc37524d154561ea91d0aa2714042b8551189c61a4aa87c129275550be094942eaa1b13a4a24550b825212faa84c1292875541e27191ceaa0b193c18855038a1215c2901c607240554062ba81af03b553fe0d780dea9fb080c18a54fb82520c42a7cc5e31aa953de09488fea9eb04a418a54f3843a16b2a78c4f109e6338aa77c4f109e633c2a76c5e7286953ae0e284930ad953a60e2817ca9cf07dc15c8276a9cb04a49e654e38cf21ab2a70c37324bd537e0d781e0a0770b8c3224f81897e19441884f4389c63e042af8565207612ec7a14f819f0245642b09038a9bb13c42798b5e9f0312ec7c085611e81536e2798942a90303bca40400585420012912c1a5244904be024812ea95b176c7bd472b81ca1caa777c66d29591d561df87549daf3bbc76b4f1f87a63c7a9edc0f527b540f602f903ca9b303ac0e4535d88f64d729a8c48726a1476e32e91daa9870114a6154c580be5312451c40d11453f9e3018fe6a8fb069ca3e4ce98bb633a298cc0e92631504615a94108a3b129428e533b81d24cea135c2a704d548f6079923ca38303c48e0443b88e610ea3c4c03b0f113fee2358ffaa9af06ec1a754c180865302a6ac5d927954fce16093f2a5db0704976478381c6)))) (q (q (ReplayFast.packedGroup 6 0x16543294a7d94d6035c1af8acd251a10bc1b095af15022a547598a7c972f112c5cb8f8e9e9b199c3444cf98c1619b434e4b7f89e62c26104919694d7035c566817314d6035c1af8b7f2b16112c01a8033004608a40a08129239610bc9468cf9161208247a68f530626194426884be96132c248c98b0e96ff10bc5bf9539173d29ae5358129085e18f42ff95050bed4a36ac5928ca8d3082479a544581f20292975c4e308552d6e06b8b5aa51b112c7c78b970ae92e76523957a972f008c9774b5bab16111a535c42f2b5e035c2178a6b159b550cac5844a94d72df4a9c8b9494c7136c752482f905e2fa2453c09314d5211ea568a96905f0bdca35831089831da43a741f38a721a7206bc0d7087e13045c9861b03e620bc53288a714c6023442392ea914f035c2608a6503e62e4c30d843f011a2b3445392ea959b2e4c2ff9461085e283a532c167071e149c52cc6570d59283e90988cf1a5120be0f984c1172617fca30842f16e6233c5b841f38982035c1b095892076023441781f3141e2d6c5668a3914b229948fa8a9e959b2b34094950f2876305a5add46116b62e5c2738b9d23eb211464985ac973b47d45ce4c9384961912566d4e306964ebc2934a0f972617fc21785f70af21692417c4c106c240ec4178acd144a283c54794b514712b365c985ff06c210bca309213156b233c546482f8982035c81d882f085e0d6c55a8acc97bb138ca314ab5972617fca30928d29c60d1c1a58527093e2ad49098c93292a2efa55ac12924262f7455a528da4262e3a5c9c6af0d52195c1a58526971f04a4a87943b181d20bea30843f011a2e4c5c7882f172e4a34a71838d071e4bae8f780dea51b52b45ce4b93a8c210bc5c986810cf21aa4943c5ff14f547be177864494f7484c53d4b9386b651842178a750ae2138ca30842f16912d3635794110c812d265a495af17252d268cd959e94eb29d45a68b45168e2d24279945c94eb191431e82c50bfe0e9c90981c51705130606b84c106c229d2545d3b30ae129d659685ac89832a2c260842f06c229d4ad78a7097db17fc3214a8b9516035c2d68173165b2cb43224b6986e247ba552c66508612a2e260842f02e62a2c54e95af24de50ec5f64a9da8d250ec5f44a8384122a0a545ca9d16e52a0e9548bec94bb347c2f48cba8eeb1dd436f44ddaa9e190a260d03b01ae13041b0808d2b1207cc1ad944509b9291e943864489bb40ec06b84c106c20234ac481f316d20d6c52e8a471496290c27884dc94bb540406b84c106c22da421f8a5d15162a942718a82954b4b6c54dc63d251a1912541c0d720760d84046958903e62a6c5428a3309420bdc4668f8915052a6e54d84dd8cde137254dd2bb14552a2e51e8a63ab3a4aa252ed03b01ae13041b0808d2b1207cc5b48a5d14c64e9c27a84f314a5298e2178a9f2b663e2454d44dd894214e426e4a5d9516297455284f114c652cc10192eaaa0313041b08b692a0228a2a22c5710aea4eaca22550186c2289421795b31f12288a0f9c36103e5511628495010c8a149c32b865b28431e5c34853ab82021912999c1c52b012da606b84c102e610fc31e8645056e18aca598b2da49e119a0f9c4670b4a1c6432e842700d2119c2d285ad0cb6195402a81f289832cb481d8b6926660d842b884e3085e2404ad78a25141e2a7c104951314b249bc2605333965a035c81d933327565084ad893ab86c20d6c5245333965a035c81d9333275650861b08a25141e08243228467058a023c14353ab86c22a3a999cb2d2b620d845408a95146a4aee1bc92689f030bbc06f4b699f022cb45b44f81965a3e042b884e324db466c1b08a129f030d84a108a1e96630bbc3214b2da0762cb45988acd825233e4566820929e92b36a1d8acc99f350ec6054b31965a10bc59895af025210bca1d8c0f182256cc7c08c0897bb04a418a83110c9e17f412f827f04f64e341d0815106e20d625b3c3150622194432584c30b361a1a598d50f165b2cb45cf8b3106b629cc5a54b2dab6210bc596835b168d2cb6ad78b95165a29ceaca954c94cb13d48cd4a0785de4aea4fec1c51271035e81d83612b6a035c4fe8a07145e29c4a5a8a1a941719e435449fda07627f4ada80d7141629945808bed296a34aa532c35b085e2994ad78c7e94cb55fc2178a6514e6484c2ff86a90cf22fc4a5a8b0494e751842178d2914e634ba532d46114ca484c2ff86af16cb0dc4559d5a10741299667c8afd1a522fa4049867517ba116a505c9fd2b6a035ca30842f16e62dbc5b88b290e4e282c5bb47278cea498a06bd03b13fa0d84a3080d70e4e2acc5328a0f152e2a3c1eb820926652ace217836128c22acca3095af151a29cc5494ab3ab5e2a3451a85830cea0bdc7578689096f12dc188472786c210bc51295af1441035e4fe903b0e4e035c81d89fd0e4e0d6c217950f15652d86aca85f6956756bc0948ab3156a024c0c1845b07a22d84a1d8bbe96c30714a1d8c0f17a22ff4589c679156f14043474ab5a8762b22559d43b17bd1c9e2178ab728c255fc19c842f0e4e5184ad78a7b971a2e4c539c5830cf21aa4522c5ff0bed282e33c95770d511c9e5058a450e4e024c596845b23360f44271842516ad29165b394ad16c9282e55994ad156927f61b089fd141629ec50d8a752afe10bcad98a73148a29c4aa184450906) (ReplayFast.packedGroup 6 0x7ce336860703e50e561ca85e50bd6337a1cacd6f0bd233ba1a6c053014900a6014843106b600a41a684a90a4e059ca528a22869b137401484a90a4e0544a52834d06b60d2ca718395169628945c383cb173d0e5626e80290952149ca52834d072a24141ad84a90a4e0d2ca71835f02a2211c4fa8987079753a41e59332908f355c58782092552300226ec35b005252941a68a1909ba56d41af84a90a4e05444238d1b153e328456d8d60908f51845b48a7b108e2a3a53dc4a90a4e0544542811f27765344271937f268d13761af8029069a5294254852702a2286453d84dd1a362a7c6508adb96922c7a26ec029069a12a4a52852702a2286453d84ed09b92a16a74818118f2024c56d44dd80520d3425494a50a4e054450c8a7b099a047c9d384dc94f7341c5428a7b161d2da6ab48d5696c319542d24a9d8c56190a26ecca329d22a821a6c34d005210c61b0958b16de112a1a6c431005212a4293834d0cf22a721a6c0290952149c1a694a52ac256321a6c0290952149c218834d085e137433d86610af22d8226ec43f15350e5625485ad072a5562218c4dd08620d6c5b44431ab6210c2566c05301f60292218c43109ba10bc5668d492326356253fc5db0d0910c61ad843109ba2da42178acd2b5e29fa5bec0dd01b64c22218c35b086111262248b6f8792008c0199552886356c401484dd16d210c45b7946106c22b345468a3516e7160c3338eaf0d12127caaf4b6986c22da25b7c4dd08620d845668a95290e4e9a5b4c35f16d110c6ad8843096d71c64233443189ba10c4224803302e60f240119553005110c61af8430954b106c20a8409229910c60b991cb085e2da45528acd02e610c457fc4670e32109a218d46115fe2dac2ff85f70c8e160c2188cdc96d71abc35483710cc6478c634868895ff355466986670bc61a1a552c17316d2472c2178acd16d62bfc4e98aa5232633225b5d5671ab52da62ba8b9714fb036c53e44dd86b613725adc3d326dd2d3608f943a8d7f162c10985a689bb00a435f84dc953b0d2c35644ddab6a137210ac58b042a169a26ec029294a12a42938a9d09b92a0e29c856694eb12a458044dd8052529426e890909ba262c01484a9294a5624293816715062d3426e842f13b612a4293815114ea0714ac79212969b13744f24a23944615d25a4c09326f12c06a46831494474eac0ed44dd89ba286601486bf8952529454e852689bb00a4a52835f143212a429381672b122a0c26e8a230d7e138c9e246bfa95a4e9c8cb82090d7e51845084a23a90e4e9c3449197152a199ca3086be89bb0d7c50c842f005212a42938151294a56240b38a8309ba288c90985ff0992138c580937f0d512c062718a8ba74e2632511cc7714f62b6226ec029085e288c90985ff09ba4f1427191972336082456344dd838a1372511c4a90a4e05445118d0514f62c2a511c4a90a4e05448f181c526f253a41b883a7023e132ca6884e309064e9c8cb86af05022c6a50cc0290952149ca528a8b14422a7401494a5085e2d2451192130bfe15f450c8b0121ee285a5a4c72714252c06abf85d30c86091c975926c951700a4545892e953b5564266805308cd2a2e254852702ce52942178a8b1276484c2ff8b93153a19049ca8574953b12a45c593b309912a2e254852702a25234a744a8394fa558c2224a7d8196556a53dc093291a06021e5c4e3079529d60e294e9023e132c27185690a7227ea50fc0f129310f2e08f93ba872b12a406bc057099900a606b8acd143e00a45b98d2b06be2a0c580434786f20e82014c0d7159a0d6c014839506c2287c06b91cb085e562c22583cb068e54bc2ff9213153a29c21a3d58b08960f241e5842f0c7a17fc53a8679068e538a53ad2131a6231fc6948be906f25072014ca1f072a035c5b791cb085e562c22583cb005255dca974029943e0e545ad80d72b162dbc340842f16e229d4943802894eb10bcac88b7894c354141384395a89e0e52507c6590ba90e5650f8a61072a283c6428a1f17720bdca308c810b06035c335957918f5283e06b8acd072a287c06b946114ea10bc53d85ff141d29eeac5802894eb29d4223439581ae2b341ca4a5d89da34821cad5b1072a287c6988a8b1a5d0e5650f80d714f610bc1ca8d1d232634921cac9b5085e472c53e92130bfe464c69393a7072a138c52e8ab58c86174c123842a94fb52b469b8a6b1a4129ee50f8d311a5e347c535c6652899298606b8a7d143e2ddc06b8a6128c22dc4a568acd16dd298650f80d716d5287e53580d7143e19e4a71952b08960f241e58347868e198250fc0d706be4a345358a1f06b6518453d8ca1191e298464c4a7b81ae29ac5ad835f14ea112c1b0802308ce4a840524a758906548c5b486ae943f035c53e8a1f01ae2b3250fca6b28c210bc50f867906c21aa42ff8a7524262ad409485f72876160c6044a758cf21aa42ff868128c210bc53d4a1f943e035c5358b5b2b16518421780290bfe0d849098b8f156900a6014808d0d5e0e341c780df2556190250fc35b01ae2df4217958b2aee035c2258023006629aca308029011a10bc1b08a7502822d3450f8f4316912df62178a7f9706464c5be4a6b81ae29ac53ec35f251929ae06b8a7d14d610bca9c8361150a3acc53f553986c22a82a8cc3d707aa32caa82c58b2a315406aca869c9ea7)) (q (ReplayFast.packedGroup 6 0x5c90854c5931a27740e2890a865b017402f832c876f53141db564d8a8e149ab25c6130b9d59262358496ac8f0ccc1109345a68a169ab22c6170721590e2408442ac8324742798918ac7f123c31b563d81fa0772b1dd199099129be2748a6eac73518c27192e8a0af097c13f9056ac6f16ec2da910eac6b0ed40ed5633835e05aa953d32f254e09aab18c3c108e6018404281a30dca1b743ab924d0da210dc93d815301354ae607a92b8a40f016c903560981ea0b4424b87630e69536601e810902ea03ac0ad960900dd44762278fd88f8b15840d094d88f630454a6b479d80361ec488e87a12c62138c33b801b0f3a1ec417b84ff0f6e128418784bd0ca6080c2bc85990b521f12b18c4e328921f5ab17c22904ad58ae076806e8fbb047c9dc4059ac5e01623e5d62b0f9501663ee87bf0a720162b17d51d0f7d58b607581c724ae01bab15c5390fb958a62719448ac4f0be432953e5a7ca01ba9edc2a327b5530e07394c287cf01841f34233853e08caa1cc085287148ce02e9232a6cf067c9b3544d8cf65132b12c413008201bab11c6790d520b0ca715621843a52cab0fc04f00f5587611d85d0ac3715342ba438b83b20e2a1d2c2cb07494e6630c9398ac330adca06438b87160e2406f56178a8e15d2a23c587288d585629a91e4ac270224046852aabc7022404380c3019a578a30bc2db0c2e190ab08c0f70151583e2c485a4ac1b18ac31e560b89c615dab04c6ff0d89581e0668558ac0b172433044c38946130a5e2c375128d2dde5e28b76aa3f12a42568170994f0324a8f4c1b9836329a141c2630505580e13d83a0a0bf12ac26650579db6417c13e9056ac033b5c85d8ee50502414a55dc37906ea2aeaaefc1612bbd4c660239318ab7f07c413a4be7837205c2136c5f304d92f165f384f717894ec606395be98c319c49d84c1b98c20dcc60d55ff86ea0e8a1c2c325070907d6258816103ea57f6817852a83eb1494293844502c207d2afdc15f0a4d2f165e58bcf09e62f625d9cbb3178957e68cd8bdaabef0dd45d24c7789da31daafac1190cc157ce1ba941c9937101420f8e4486070c0c182803696232bbc58884f11609316606480cb0c551a8e34e86a30cda31641ba8c9a984f0b0411e4bc5984e0dfc5e255ddabba262a5f8c0a308c52dde5bb8bf0abe313cc5d355ef86e625daaf6c5390a822712a46c4e5291957ae60f837f17712ece1bc8375176557a61ba833eabcf04440898660abcb0be417b8baaabc7078c0cb55e186ea480aaefc4b10a4d5776274897cabb712bc222443d88c63e3c21e91baabb313a448c44ef89d213bc66055d789d213bc4c855d59382139c4cf4b998bb617945cc55d3874e57460e18576ab9f03240638398ab9b15c42bb854b272d572e2ee8d7c9f03518430988c30a96190c1c68f80ab7b0f5cade55c98afa4ab22dec6010b79571ea5a8bcaab8b14bc2b855c38cf62adaae0c5010aed56fe065855a86630cc434855bd87aa32daaddc3d327fd56e62be8eaeab6f14bc2ba55b18bb21804ac94b95a74e2e52a15c2f72336138ca1584caa1af196c2558a848b1f163486b42398b1e08e2ad7c4e9136d568608f84ce960308245804f9f8a5e3e7aacfc211043e00daacbc5db2795565693a84948d1713cc8cb878b0b361a2aac9cf350c7209ecaa9431b853a0c6aac8c4a10afa55eaac7c6130c7956369fd8926ab170f5c1ea8cb4995b0f5c1ea8cac9a171504685558789fe518aabdc2f7255955de29889d0aad314bc350556789ca560aab1c4910ad955862178460aabf0de4605555b8afa194a7e1cfc30d41556693489e69fcf179c24986370bfe282c2758fe6aaaf4aa44a552e9a5d215a2511c2cb27f60dc451191e0aaa715f42fc554fa3c21224a71553989021552979c06925e512ce01a84b2aa6f0824187552f8bba4f2a974c52f25d2538aa82c209263d540617b84a5255953a61998844a9bb19141268426a94b4d341fb54a387ae4dbaa46c4eb1321521e2738994991f323c295544d8b0e528aa0bc5ff0a5e282a9d5c4890aa94cce08c814ca5d70cc442252ab886626c2950c42f08bd4a3633785392a014a1e297837129c549b62829462a3a3180caa651938cb21a428c2c601227b0b2c31c508181961562817c48108892cbe8cd8b2e9fcf14bc2b34f9f8bfe1aa27a1c6190c7912de25b88cc847308e42ea4b9383e22e4a777c5ff0a5e52aa759c52f0d5135661e891d09a4f161c50c4c058a5e51825c4c2230b590286050846696ef30142788bd886530bdc335832896ab2d545af8b8909e22dda5aacb5529ba13dc5a84b5596aa13d45b64be797ce13d45e74d2580361ec2690cd2109ca13b44e04d219a4a13a46904d259a4a13bc65d4d2189ce336a68ec4471a0f12042418a0a9933160c30085f8991f12042ac4c8589d624c25c0c5390a622e0263fc4ed127131ee29a860b0866461263cc489236131de277899498d331a489e8565206131a62b0855f20593006817913b0ac6450a5cfc307061200da5cbcf9f064a42025c9c2b104e12e3e24486aa970f03742aa4b6f825a485c0e44b6988663f9a5a5c2410d212c3e29c941695b719a4aab4a8f8c061504a0b4a858baa174453dc48707dd28960499536944717fc31c4431859610c250cd2a9108f080c2d444dd8922024c22c4431838a0e9a1e5c3e91ddd) (q (ReplayFast.packedGroup 6 0xcec6ed8de91b7a11cc1e0832510a6216c2f38c24908716bc0448d9f1bb2210c71b8ddf06761ea2421c5af1b3e3764066802b0296030c043801d0112228c42195c325be078c09f8197285a36946d38da91b0e36bc0d18de09087224c432884310f218d41b98e549bc305dc0024dd980c2023403e808b011237747168e271c4611cc1e081a505421b7c92483eb080a38ba6e0c8c31b822114199879e9b83235c472883706ba0b7c47485e70b5e2214044835d10ea0184046808700fa022c42e942306e636647298de31b92389c23983c10216098c13483eb10321d2c10c86b5008a38126d1cda3108a2394046808b1c4a391c6e085f31c9937066d1808d1c8e02246f088450d4e212c72588be9b4709ac6d18dc1070e0cba6e0ce090d3216bc03080cf019a030c015808b011238f471f83911ce20904122814b1b821a9c1b081db1bb237747118e332ce20a8c82b4dd983d637647068e032ce20aa482bc6312871370682b81eb1c16136c6e050578116371426d8e309c7b39c41228d9f810e38f46ca80f51b3d38f607380e91c793e36043808b1b2603a47174e3f9c120f042398061019a021c015808b011238fc6ee8d9320ae1a9c2e98e330482380412280450296388c6e282a31f19415e0458e3f019a00ac718814b09b6371271fce3f1ce3174c30980cf019a030c00e802d06660e441af82f32c5d38fe043808b0482091414c8e3f1b2a380c13f879a9c7f021c3cd827d04f6363a704c08d010e022c6ce8e2d1c7e39c41208e09048a09fc14c879a9ce3022c0468e2d011237a42d7807d1c32174c15281ed0d4e4cac73c4e3f811a021c6ce80e91ced368e13588d711ca15f46d185ff0c2623a42f385f711ca368c353884b117e16bc043847307820fac3a5874f0da2485473892450866415c2888da11c3e09041228e0b298638fa82bc0870112376c6c58241048a3764a618dde9ce3023404580891bba38c428896a29b47021c04585d30482091414c88191ce2368c2f98e419b2638041408e229b47368c72082811c1939c604680870116367482b8e2c84d75a7c13580891bce022c71580cf018639c498594b90d4e184c72888e9067621d41ad835f110a0bcc40c82cb1c714c2e738930b2c265a9606880cd0ab55a8619d8e50a617033c066865f29724c2c0448de7011638ac72883592d4139c60448de7011a39c2b51c529117d5a8619d8874a973022c715808d1cd639d42f988e48baf02340438f21117e10cc23188a084d719ec348808b1c56021ca01833304d609141208e390532381c13d879a84d716bc0448de7011638ac06780cd003a00b470b81ed248a1c6c92694b91c0e08a413c835f04d6175aa5cc08b1c5607b40448de7010e366c06780cd04fe52e413583390bad5a7e3e787c90bba109c3d94e718a5239c445f569d9cea16d470b553b811638ac0468e6b1cea17cc472953b11b50c2e01a8033061552bea5785aaacc714acb31852485fb0bf40908310a5030a2c38c4783a5021e0a5ccc0fd00a12e46495894f025223ca5c6cb99171a177c5c8569b8a4646c2b4cc64f061d5a5eb3c89d4ad2b075c2b95693853e1db2b48c46f2901094e11e8252ad1f03bcb12568d805e0fdab45c12914b55a262ef89e2ad0f250c10489e4ad0713cc4ea461b8c3618faaf6d6190c7955deaf6957713b95a068498fab064a43fab3ccf8913a6563c4ec96812cf2276ab40d6812b1e27647c489d30666254c49c96830bce265496f8677136e1284adc89d6ad075a0419989391f12274cb4189d728d20d7c48e568393ae5a0419989392806254ca31958f13b23e244e9867d2552080cb4185ff0d561aa40e0839101ba0ad415f82570ba2174c2c6842307dd5a0e9b792130c6e113c217845f134d5a06b40968287930f2428f844aad0b14ac8b78524ad0721144ed56819f12274cac789d92cf31794b3c567f8a5e4afab3ec0ed252959ee02980acacf355244a95677843a169ab0cc4892c3159d619b82548b7b17842de567380b601740308dccace3068c0cd8dbeacbb03b431a965cac23158c0e5537380b603b414e86e0a4770e7c150923aa5334a6494a4fd38a6a52aa5b7c107033a2dba75bc04d2c2115fe9b98fd31d6d0f3e140801700121c6c36886c1298608342bf83cf0b39533e08781130a4d4dce0bd8eb6a52343d42db9084a30f0aac11a4c9d8b6e4dca612c5b705564a425e0cc9d184a0dfc5e0516988f6533a857c27f08a6245a856c0e300dd428e310862509121ab27ebc2bd04ed3cf62f2936e9e773ca485691690b76461a794cf29214616cc8574f298b6e16d48b54ebb9d7605e40ba8ecc9d773aec0bd8fd69d933b2474e4f279e4e05dc79d4ec99e7a05dc7944eb79d9205d475b4fd382f23f4a797cf451d4e05dc7974fdf82f605e47ef566f91ae2064104883690231fdc408827f1d8d1c5e02282810e2e530ab36c0310271025601d8094acd7042c0ad5669a83209ba725c5111c9539c673885111cd5599e287816ca5334a6416756658126249ab31c1bb02d559860df9240acbf1ccc8e05277833a49dc0a3565d853a0b52b2dd089064a43d2b2cc7470db12a6652b85e715314c5649c8539128931a60799314980331a46005657809e04fab2ac0fd03c5594e920814d018e007c03d565188fe0f0c1fb564f8b6a521439087770bdd4dce9b983eb0022) (ReplayFast.packedGroup 6 0x365413f92a881230014046808700fa022c044885304d618fc3c7885d11ca221445a885b284621d444d83731bc6389c6cc8e531c6e3724133826304d2039c23983c10346042cb1886e1244610cc381809102b5216e043808b06be216c40c94b3048238946cb827d1c6922d6002888510ba033c045802d0112237c11e882d10ea0d741ac88370cba2862416c89b06e616dc70a463f800a09ac42980d1019e18fc42c887f110e20b48f0463f800a18fc42c91e101a2033c416463f800a09ac06880cf10b218ac443863f1165221e06780d10c5600b411e88872d3922ce06780d10c562374470885711b6180c1bc8e5c9127224c44388da9137022c0448e2b2d42379a443c5b71b4121662c3867b0baa2d2ca59482d8c8a1892135c89b04d6206e443884484d709ac4599423011a022c044881b06ea22d442c82ff0ce2591c45e824f048656943488fa5106219ec2968263104e20b47f485830a2522f6043808b2c012166043808b10b2098c77290bb0502414c12790c0916b0cbc3cd481b90be22d4197881a916b52f447348b391661ea2135c8b310a609ac43148b3811602241ac86590cba1a4412785a684d7214c41e832f1106201c131826b110f093c2d6426b91060344067808b108a1a44443867b06fe09ac43f489b819e00b444d823d113f090ca59489b865e2064429888511ca217444d88df0b0e216c2ea88750cfa0bfc13195e911d9226e442808b0112227c44d837310ea0d6432e85a6913f080c11092a9106d0cbe043808b2879001619780049137021c0459291049e226a197c32f0fb5227606780cd02460e4244dc2992c022062432c65926c9216e2e9808b01120d648ed8a0e865f0cbc06880cf10b62114348867b2c19216e197881184a21912197c0cd01860234043802b003a022c044832f0cf2518c422807b23f209441278333156e13fc14c96552cae11840cb942d0fef20443fb87b49023021c0448197011a3d3c7b9859b10223a7a3fbc08727fa1fda419c08701163a4c747881784f63a523fcce8f0b363a6a3fbc08d010e1184045889e8a5b023404486570a550cbe046808910ca195c197852b2d490cbe0668865019e0224045865926120d640618087003a14b434b8251049e0cbc199829900f6544c00e80c300f6195c044808b019e033432c930906b219ec310808700565954a259657032e50b43fb886b10ae231c43f8f390ff11fde3fb88d90bb223aa3fbc7f711aa216c41994b5102d1fde0438089032e17643038f310fed14b60468657011214b433d80c3003a1a3444d91af00f5226ea18862111392196348868f23f2034406780cd0186021c015801d01160224128824f0666092414c807b10ca189c55b84ff2caa595c0cb942d0f9e0234043846101163cec44d93fd113f3d447ae8ea1215e3dd244ec89d1166226e44d85d9113d22ce04688b311d623244718c7b117922ce2ec88d9118a234c5b488b2913b237446388db11c222d45b4889c84d718ac30590d0800b00141358c251b4216dc468885711b6368c1ae882d06be52d44094da3819e03341cd88929b43033c068862b019e00b411e808d1c32022c6d04c25819e00b411e808d011630946d18e191b43368471085b311b530966128da38b6e1f3a612c02b019a033c016823d184a052c6e14c25819e00b411e808d1c3211cc0438d910112376c0458e0f00c20344066807d0216068c26d8e1f0d4e3854153833b09aa387461285550a1e057438186e101d2386a612c56f1c3637c407481772449224ea1180cf005a08f4068808b0c56224c6128da10b6e215c470837f10d5368670785f31c41309671385f31cb9224e067802d047a02347298dcf1c323ca4192885690cb03440679496800b00144328889819e0334984487982ee0722432c0050b5e09ac046808700fa022c04487db2846224c4328f8b184a36246e28dd31b9e0a9c23c83c11ba20184074924a90cb508c44980d1019a219443c85590116023471680871b26570c4448e2890f3023404380890676362c6f488792b863794444c46111462222432d6a501a203342ac808d01160224ae1852b0cbe228c1ac8864984b1e34a1188930b5e021c015808b0112136c6d08ded1c620cec1538c250e96493437f93e327de382c0b98179237236e2612c08d1cf20f0423983eb080a39fa449c8931b92136c72c4893811a394c0438d9910f2570c4518e4f08c22226229888890f30344b03484386f2390a002c5af04d6368c4618dc1000a235c47288e90bce210c429c36506b6048a421c8d7061a2214421835f10ea0184046808700fa022c044885d28460dcc6cc8e531bc6372471384730782042c13483eb0e961ad4023804527fd210e44288e9019e030c00e802d05e62064114966f0596380a002c845000a0ede1ad832e800b211418688c30b5e033c06680c3010e00ac00e802d02960edc1b0835f03b604e417982291b3e37640028ed71d961f8a002cd9f1bb2023404482a7000a37a46de81a9108500166cf8dd9054e023404381a51086367471d8db50009210e6cf806100fa11cc1e086df2492228c1f543b7819a00ac0a5830d0b5e023403e808b0112210c122824b0f520edc6ee8e2d1c4e3e347078e01034a11cc0f482ab24210ede04680870112214c6cc8e531bc6372470a8e050782042c15281ed008a0eda429c08d0112))))) (q (q (q (ReplayFast.packedGroup 6 0xac00e90b8800b1f6c00280d1005e0fdc00280d1005e01f41f74091883e10647ba407da8061fd496f809100fa1ebc06680c303c60074015813f010e02240cb942d05be1ea417c88290fce0714763833d1e350b7e3cf80cd0186078c0438089003a00ac09f8197285a0c42048c09106ba01f406680c3010e00ac00e808925b613fc0f1813f032e0d7c400880f101253943f1409186ba001403e80cd01860234043802b003a00b4044827905be170496d84ff03c604fc2308197285a169404842df84f20d7403e80cf019a030c1b081e10c7a0bcc13c802b003a00b496f8141285a3e2411488330c7e09ae13f827d1e95024611487f680fb0014068802f00fa0fbcae183f680fb01f431e807d0122184c2ff943111422394476866f04d64a6c45f426b811a0224294852f0d3901f60488005019a00ac0a5885311ca23a413588ed0c0601f2135c88510ba19dc47480cf0186023433e8f21117e129413586ab0b960b7c1b9887506be206417982cb0bae2e5a16fc8e9110a033c061808d0116022416f881905e60b2c7cd90bb1fda438483f83230bea144a16fc35f10ea1ca41b4883684d7221442e80cf019a0dc41c8835d106e1e3c1d095b9058a0cbc46b4091800a0344b46407d91da2174aa68884800b1f0c135835d019e0334016823d04320e44002887510c621ac199884510ee1c0c948400584d608643e1800500d60244442807d10fd08661ae82de81231f0c135800500d60e743dc87db00fb033c066835d072200b411e80d1011a022c0448333108a09643e78219070e1a44296855b0c563cec03e909b0a22024440547b9819e0334135835d073a0e443e1802d047a001403588df10ae0ccc1b982590f720864409826311b51f0e13587c30feb0ccc3c647cf8f9e507c41e47cf8e060dcc42f47b9810e022c3dc47c38b5e09ac1ae8005010e022c43a885d06d2048c40c889d110a0dcc47282630f733b9401d80e3011a022c8648fd5218d1ca6043808b074249541628203053109ae002826b0fb51c0e1ba837910750e1e7f885b71fc909ae42980cf019a021c015801d01120e1c381819706c2047c09f83911e2e1f3ca31826b29c51c0e42980cd0186078c38187290f721a3c33d87c28f9f1e7c3de87af0fc21ea42a083751f851f0e1b087af0fc21ea43e795f30fa11ee606680c303c614043d98775881a1fd2394d4630ade538a381c0cf019a4d221c3c853019a030c0ed801d005604e4381942d010e022439484ff0f2a0e1c3d94703803a00ac09c87030e53518c06780cd010e02243ca87e127921e941cc87af06f23ae2381c01d005604e404380890f2a0c6c20687b309fe14043dc93cd0f8518fe76387948bdb416c78e44359d8a3f340bc8f32870f103418d426b81a2033478b84fd0aa9098623982608123219c13188b880fb01f42da85b320f101f686d85b720f50016002807d012209ac12694b284d7161cb3b838706b609aca59823f10b50e1e2c383872cee048a1c3c587019e03341c8967704d7033c06182f32966230c125885910ba221442188ec812301f400280cf010e022c016823d012209ac4298435113a17b41c3824b0c7e1ca4381877504fe200c402882d100d1dd670385b71bfd1c0e71585b71c1d18fe44e808b10d6215c43f88db1026098c1b98e268bdb09ac21a889d000a01f404880d1019e18ac44388932a7510d6002807d10a602440458089086a22d41ac86590cba508221ac0050186033c135807d10a60d841ae8091005a08f4066802b003a0e641c3824b0272076c3e780870116022439485ed0b6e38ac70384351b6517b6043808b0112383c6ff8dab086b09fc7e387e2870f001403e8091019e00b411e884511be384c2db8e4484d7001403e809101a2033c06683652cee0b8c32a862506be0e443558887116621fa048c24d04a20b1442985a70cba19540488691019e03341c8802d047a2174442887511be0dcc9484091819e0334045808906b20dc41cc88450742221203ec005019e0334048826b104201f421a8387261110d6410835d019e03341cc881b019e00b411e885d106e5694b3a431b9d7a3b2203ec005065e024413588210c7e0ce4067802d047a0334046807d0056022c044814b1b3e10d44098703063638e471d8e231bbe38446e38473054a07b40d19210863759cc0028593011a01f40458089058e09f4165831b1bba38b46e285ed034611cc3ba4703811a021c03e808b0112364c6ce8d9b1b1636546c88d8903da11cc0d19488886b021c38184350e53366c2db8d908e0738e42db8e10886b59cc06880cf011a01f40458089063616cc2db8e0f1c32376c6e18e2104fa0a7423981a30c4a18b4904431bace6023404580891cd638ac6f38e171b9a0a940f6827d0346042c40a927b06361ca421a870302b9208606780cd07220d9444e463f819e00b4135823d01220d7431f8387107a208417b8f4704ad18fe444809084d7024400280cf019a09ac42d832f113e4c2444e8387110a201c42282410c7d216e06780cd291619f4984426b800a161c0488371019e03341ce83990cfa173c2ea8613065e09ac124884511d21e3e9fd881884d7001404880cf019a0e741cc85870cfa173c309832f07220d7442c826a8c7f021c0458e410c7e363c13d8d948c7f09f413f8e0284d7021c045885d106e23a440c82cb1c46) (ReplayFast.packedGroup 6 0x3a9436186cd0d8e1dec3b188b905523a6475493110d4e18b4957855891b700d406583f691b311ac2368e9f2ca23a7246bc083033a0a94917921d08de11c474b8e991d4a3aa446ac3ab25d9234e14e827b25324b9c93d48d188de4a7a464c0751b0d231e74b82411d1d23164168e8e917b018c07f80de9173020c15386de8e5b02cc05e846d08d611bc2388e9d1d3e3a94754808d2ca258643968e94916b018c07e81b50ade3a6cb2a88b51d3a3a841de846d07f63a9c00288830912037c14d82bd05823a4c9238e90916b108c99094030a1522ce0cc819d03363a249eb8e8a913f0fac44dc5b71d4d224e0d581a710263a22444c4711d51221e8d98a62910b03bc037486b800a03f442f806308da01844358011002e0f0474f8883090622142db8e910582037c0cc81b503663a9474c855f1f3221fa442c0fd00c611b426a84d11d123a940d893d9247e58648d98e8b05823a5474c81a51d2203d4a44486b90d6220e754800910fd21ae07e885f08da21ac1f585b709aa13447488e891d4a0b040d88489247d21ae00280fd10be018c236874f249248543ae888310ee3a54435886e910749243ae885f08da1224752855f10de21fe74a887784a23a5a437c0f50c6a126a435c55f1d4a06d406f829b057a0b047498e9103da219e2db876c90c70024753485f87f63a6a42dc2bd0906111401a885984ee0d7c138485784f60b421e4c4810791214e04194ba90933a4c9ea8e8a908703d4156840722d120f60028ea69077148c8e5477d8b6a4914390873d107617cc3be8e9e90774c8c419c4711d4109ce2da8833010602040078e931d16471c1aa82bb04f209ca419c29f242252640f68e8f10630a34749482d849e3a5a3becea100123a748e5882d0efa3a62416c1ad034a3a942918e8a8efb06643be8e8b03464904744477d8a463a940d58f9d1d111aee001800f0d751cb62d781b5090a01a42e58e911d4e0a7c002877d01be3a8407e8d87083e20a474f872d237920a6042846b00e11cb675380fd1b0e172c74885af036a20a474c872d1d120c9474d918724324da2414c0fd090a1a9c39d842c8efb3a9c2e58e91053e16bc15e861f1d26020c0f6924524221c843b1877d104f3a84412c46b237a3a7a3bec1b5090a0fe42ac855d1d4218d4235849d1d3e1cd6226957e8e5b052ca398117269d1c7e38f8e888a77052c74442438d321562004c72d27b616cc20282a30c6603d4236806100120fac3a792490ed21dbc3ae85ef0be24d74308849b27021b7c1bd853d23e100260088633054603d42d9840508da0184004875d0efa1b7c24d86110a7619bc1bd86a08013005c0048633054603d439682d104f216cc20286c724b201bc3b68d871d22090c747827b1fea3a4a396c5b3080a0a8c31980f508da1cc4396873524921de43b193df0c224ae424d83bb078214e42268e9f205e3a9240dce95054603d420391691d22206c410c2411d2d206e74a8ea70b66101c319846d01ea3a3c01f806f0d961b343b487630be2547424d481588da3a82409d3d91d15203e3178ea0901701dc216480985fe506a2bfc57f1e45201e5e08c5b06e63052402cc11192e0dcc62a480390062efc1bf8c2290070de41ba8bac90032f041bc8375175d1fde5688abb159e0dcc56947f18c7e57bc4c646238c46097231fc63f12bd1fbe5d98c1a8fcf1f9c1ba85d706f257c23f3d5eb09e61f8e5de837f18411f8607581c68fab590449345f58bea270a3e8c91911de04a448647cfa7fa3dd23e4c7c91efa114c75047c988aa113c74f47c381de4bfc39447b988da1594201849a8f5f041c91947a58a964d1a3cdc18f02811e5607194268283014c0a0478f889e1ca42f9875b0ea610e2394c44f2c911c0e93a84968c7f2f144a445f5aa5a25122ebc37506f22eaa296c11b02d50ede1bc95f6870f2fcc6238373190d0c8e20383fb1cd10b7e208916c8433196c32b964a80fb584c3de4005800a0dac03e4005800a01f61c3879e800b0b7c191807d06ba08641db80050f5201f406780cd07223b2c1b987a4800b0c8c78b87f12a1a00121dbc2190fde3b1c1ae886306d20edc1318882876f0d8c4034323a8620e1c16f802b003a0edc09c8322876f50c41b487bd0f2a1e6c1ae83b728661ea21dbc35d0f6a0234043808b0112024c7748eb50866054c4374323904e1f9c412883108660c8a1c3c30d05be0234015801d070e3c5c1db817302720c8c22f87bd0f6a10cc3e84323811a021c0448f3f06463f6c0bd8ebe876f0b7c04380890f2a065c08f836124d61ea21dac4fb0aed0e1e186801d005604fc1c382df010e02240cb942d000a1f2418882f716ce21221c3c2df061a0074015813f010e02240cb942d2b3a0c52191c08d010e022479f8f2a85bf50c41c381c3019a030c16f81db06da1f543cd8e6f0f5d0b7e29681d70bae0b7c00e802b064604e41c38005285a0cbc3ea85eb0f650cbe27d84ce85bf007401583230a5a075c09c82df076e0ed40438e97011a3da40458f591ebe0cbc13e8815101610cc48b45d7870e1f54a1f80048a5b033406181e303ba0d941b081228a2713ec265438790a6070c32282c5074e1eba191c0cd018608641b581da85bf033406182df10a6076a16fc00505be075c790884b0a5e3c5c3f0832329261eba191c6652716212216fc0cd01860d9c0f1407d9e2e)) (q (ReplayFast.packedGroup 6 0x3a84028846f1d4a070474c81bf1d120c940da8e8d03764f9c0588565169649da028c0511d3206f40e08e891d4a1b842698ea28dc323ac6c388871d3a108c117c0db018e2da2028cea1016208bc4758d8715a2014474680271d22017c0cc82ab0dc21c3c5698e89037e3a942b18b4b03992e5e2118b6987de2d9e011807a96970e7c43f4ad3804e3a4475080b115a2066415592c095a3221c74e80db010a020474f8e8b078606dc0dd8e891d4a134c1f784231d4523ae75080b1004e3a4447580810006003474581b703723a2474c934126b523ae0288e8d1d4202c411780271d2206643fc80711d4a0aac14f856300ea1b2438783a10399014675080b1045e009c748819900a206bc0d98d871d163a6404082ab00e102c607780f301610dde4098e8c845f16bc4438e9d1d4208bc6c388131d1a23ac2118ea71d363a8c2b28377110e3a74b288ea1004e3a4402f819901b23a7c3e483bf092a1d743ac87430ef64474152829f1d1e3a4c74a81f1051209c2475c8871d3a036c1fa422f95a6009c74882ab045e3a644758ad095a716bc4438e9d03323a6c020920706ef02141bb48879d422b4c74481b11d1a03cc23681b71d1602040cc80271d2206f474c82ab1696361c2038887240d2d2e5698e892ca63a842368ad31d1206dc74580810332009c748805f03623a3407981bd1d320aac36f924916952b4e750846d004e3a440cc8ad31d1a03cc26d8ea5038206ec74c8e8b27ce0aac192808124652d2e1fc8ea725f63a6a569c1b514c52aee1fa8e9c91d7486c03a48e7a83209da3fcc0271d2206640df81c11d1214fe90e8e9886ef594474f402791c2009c167c0f101da02c674688131b0d009e06c8e97049209046c38e8f15a61b2c39980271d3202c474481b11d1a3a0c9698e9304f251d2058ce970492009c74c82a11b0e2b4c36587330ff23a94363805b04823a3c55d86fd0de602c44738ea91d1a0ddc16784db04f63a748cf8e92804f06f45a58e891d3a02c4754802727e50dde0cc81b1035e06cc4758e891d164f9c74c837706e602040ae853f0dbd2d2e0de81c114c63a2255dc6c315a62aea441c2a311052b4e75388e126d23a6a475c1b1035e23aa568c1bd037223ae4758e88941f107c077846f240d1fe60e081b5141d02c63fc81b301623a3255dc72f1b0d1fe639787f901023a2c0d78a0f91ce3a323fccd871d320abc4738e8d035e06d47458ea508fa283c01f8e8f047e1fe40768e94941f06d4752847d055e01740cc922d01da23864718e9481631cbc0e08ea508fa06e474581991b0e03ac47080b11d4d239e47188e691d748a474548e781b23a546c38e99073e0a8407588211d1e4a6413c827b28ea3a4a471c2451d2d220e31882d48ff302040cc8883252502c606c8d8701620aa41518e931d2a07dc11f8e8f007e4b343658769047a16bc74d87f90832203c2f748e18102235e949888780823a6a3bec77b000e52fa34dc069000a037c9f482bf056a3a4c7488e95010607b434d80ed0efa522229ec2ad08d2121423f86111d4a3a8474f841f01de20a429e849a805b03bc903402783ee3a4c0f78e8f005a009c46b85cb05a2221c74e48d783ee3a4c0f78e8f006a00b401388b51d3a136c26a8ea51d4612248d986a711ae1cec08148d98b9622d624383f6910700fc4634877892207341bb83a090af0404961443988d60efc21c4817848e218c74a481380a21cbe1248e9680a33a9c07e8e9111061cbc75188571d3a108c40991bf00a23a4c01180391d1e1fe40f6881690af1cbc75188b51d4a3a6c4418e911d4e001407e85b707fe0ef423c83eb0e9e492490a875d248a3a4c15e88571d124b0c2418ea11d3e21dc74a80f510d718d439448578e5e3a8c45a8a628e5f3a844418ea7000a03f4031886b1d3a121c4098e930e5e037c96181b51d12134c752472f91063a4475382b71d2a03d431a882d03da0a9474d8e8f0ff2012c13d88570e5e083240bd2730b5e491438d86c11d2e0834128881691073a9c7488ea91d3623844418ea3082a20b446c48839d52238474d8ea71d22220c46c84111d41220e75380fd00a2108c75088831d392386753863110fd236674787f92c9d130626085f09167106474d4885877e4472409c48701fa018c04582bd01be4b0c0da8e891d4a134c7518423237e008c53d469b800a16dc2da8e9d25ea3aa2307c2b91d26020c1598e9505823aa402e829b01ba036407a84710c661b9436e873d0dfe183c30885f30d321a6c74f8ea50ab6143c2918e8b27ce0cec0ae45c98c665492168c0830b963a740308ea701c2032c06380c901860b446c380fd117a3a847468e9508da18d414e827b11664822168c5cb1d3a3a9c070803f081a01bc36186cb0b921ccc74a829d04f60b4431a8ea08b933a842e4846d08e23a742e58ea88b9304047468ea101c2032c063803f0106236474e8407110a1b24387881301760a9c1548e991d52170c2e488db1d12136c75286a725da15641ce88dd8aba073246dc14b022e57d2409c05b245e1dec744819b10252366750803f1d4e107c44285af04061b0c36592270ed2236474885cb1d523a9c20f862f0ff217ba46cc1eb054a1db246bcea111b2038407f8d871d42040474688d71d22032446e8e9d11b608f246ec1011d1a03fc6c3819d0106016c75080e10196031c20384db26aa) (q (ReplayFast.packedGroup 6 0x3a2404081a3020a02d426a8ea309b63a9402e86e30e3a1b7437f936707020564746839d02e64b22057c06b1d3a171474480810346041405a84d51d46136c752805d0dc61c7436e86ff265e0cec970817326ce0e749648e8c80e301ac74e88150e0e16bc2e28e89034602040358e9d016a3a5c12483271b0d01ae2e28e8900ba02d411882430b5e01ac0388e910b963aa475380af1d1602040d187070dc61ccc3b780b31d32238c74a8631110608ee1bc861081671714744805d00d6090c0388e91015e3a2c0d180b501021c1c371876f0dba1bfc75385cb1d5208ec2e685af020a00cc00f80250056009c40780b306722e7c2e184b102ba18445a591cb0d32156c16840b387361a643548611090a1cf406f80e10dc902be08d811d0b8501c60598d87048616bc11885c51d1200cc19280711d323a5c05781ab033a068c7528e8d1d1612141d693d51d26491491386c3113d01c62e28e8904620c9474c80b5048616bc0358e9700e23a541d58ea10162214c74993d51d16020490881e9051a3a3a038c0b31b0e01ac12185af016a00cc16785c1090e0fbc1fc86bb00e11706167806b0b8a3a2411883251d32217c75440b38462171474486f70172090c03585c51d12204c746819d1d4202c42d78e9704a2093c74a8e8f1d4e526413980811d523a2c2e385c123bd01ae0358d870462171474480b30def3a6419280b98e5e3a42059c06b1b0e11a4012802b004e02cc06f82c310663aa2059c079104d01ae03580b308d200cc44f406b80d611a411885c51d12009436192271d4211c4237872d1d523a9405c8e91064a1bdc74c8e9711aa040a37bc2430b5e08c42e28e89004a009c19292451d324fa474942438066090c1fb46e1808202c43e184971d3e1134a3b42439d4202c42e28e8900ba11a42428ea5035602d423f8e9f010a1dec361803309a60fcc7518423046f3a6cb128d8684631714744805d016a00cc1188469090a11fc2438ea51d3e3a8475481ab010a02c43728763046e0fcc1fc8e9b1d4e18bc39442378462121475285c51d1211a40d58ea1016202d423f8e9f010a017437287630dc61dbc2438ea90196007c2d783ed00f6361c753841f0c5e126c29c8610846300cc1f783f904861bdc36486e11b0e08c474882371d2a0b3c03a40b988e202e211bc237106602e2118c6e11b0e090c37b86c90df248541fc80b50e4208c474a80b3046d1b8612186fb0ec60fe440984231d1a3a8474d8ea30aca1fe44758e95046e1b84444423187f202d4118806e8e4358ac118c0070461090e1fc85c51d1200cc0138bc11d322f1405780bd035606740d18ea51d1a3a2c409811b023a361c5b48e9107ee090c9a793f90d371a6c7544243846e3a5405a8033004e0fdc2d7934f046a3aa439086330ec61cf424d86110aba090a5b4c2bf16d12f162e28e89020a051a5e0c5c51d1204140d48146846f1714744810517820adc15982b505623aa47488e991d263a9c2da8237242a1be49ad4bc18b8a3a2405a8105004a00ac01380df117a03840808ea11b0e3a340ce814724661bdc00186c900a201ba5b4c02b004a009c06f85c51d1200cc0d5819d03463a947468e8b26da046c5b44baf91c63a4205cc0b91d512eb606e823c96d3170c1fb4b4b890a11fc75285111d3d2b4e380925903da23661928230918b0b3c2dd94991189227e03a83f907dd217e1398ea68d371a6c75347719d3e16bcb28470781623a822e2c0272481170e2e285cd0cc10dde19c8276817300cc46c40b5816a02e475482a311c10b46752947d1d3d02e605a829b006208f405c84871d3a120c74f83c109123a9475080b5017e0414019801f004a00ac2d78ea7080a0fac3a586ff05a20ce45cf947d05ca047474542d18172187414d8031004e09dc74982a707363a6205cc0b5053600940158031004e037c05c82771d260a7474a837705a2231a1bbc2ef0c4902e6015829b004a02d4019801f00622e7c05c8349847a0b962e19604817300cc0158025003e2e7c05a829b0062009c08c84b1023a3a2411e85cb1d3a02e426d93051d4902e61af8ff506b102d674882ab054a3a6474983491d220a7c74a802700560a6c05a82ab1d32009406f82a51d2600c48ec82e5072102d674882ab1d320a6c01380b507360ab475484831d3e121c74e83c109123a9475082a51d260aac74c80bf020a0ce41aa8e8b28fa1c04924885f113d02d61568ea909063a7c2438e9d078212247528ea1054a3a4c14f8e9505563a6405f80bb017202d414d810500621a64138827705120ce41aa8e8f1d1607a4288947d0e021c1c35b8771007e15146c3856306ed2b460d088d08a7b16d4156876d0e421d8c39e853c8f0b16bc2e587851d3923ae41e8e9d110f135474484d12cc23a9241ec3f90aca02c475386350e6a12723fcc0b11d3e1f2423584948dc3121c01382b7107a22f21f8c29f10263a340788487033a017c21186e10b5e0fc49e0932107763a7c7528e9b22ba4ff439f8fd91d4d1b8614f81e90eda1c6c38a8487237a0fbc74f8e9b0776447475342a981d601ba136c2a904d908be753931d07863a6c75084610f9210444c740278dc2361c01383f9110e08bc74e46e1804e3a84028c4131d35009e75080b100a211bc75280270ff2361a013cea100a211ac74f88871d3a009c75181bd884646f2013c0271d22) (ReplayFast.packedGroup 6 0x1cdc38783391d4a073429c8382816315bc11840af828e486c94a400981663a7400480af090a224c75240af81663a7405b8d870012171474481a91d3202bc01381a31d16022403481ab1d4a46cc34d40099d4202bc0598e9d01620024748829f016e361c1678e9b0082104c90386bb010a1dc20f6c3f9237902e60ce8e8c815f3a8405c8ea501620024748829f059e02dc6c385c5015e3a640598e9d00d211c42358ea91d3e02348d940b988de3a82059cea101620024748829f016e361c167840708da226c359400980120b0475480b11d420afc74c80b71b0e009401388631d3a04742d7814b1d1206a430740099d42019c05882c5004e3a9c00280df017207bc74e8009016502e605b8d871d4e02c4012802703da3a742e5848508fe3aa47528e9f029602e411a41ed8b5e11a405b8d87083e02c431a82cf004e0024754848909063a9474f92a50e9e4924399875d10de48f42ae8e8d03c60e74b2e82d71d2609e47fa40b983563a2205ac04108261f0a058ce951d4e2ebc0588005004e16d42db8ea91d3a0adc97940b1816e361c058806500ce01a474487071d223a7420680b910aa0c9474c8e9704963a3c01f806f0d8602d40f68ea881733a5c05880b900d2019c2e98e9d00ca3a240f6c8d514c502e605b8d8700ce3a4403287071d320aac05740b1975e02c4754802701721b6c7498707248a489c36180b71b0e22cc05b88c881730ab405b8d8708d21c1c05c8e9d090a11fc7508ea51d3e18bc20f88290a7a069c0d681ed1d163a647498355280e07a474740b9881a1aca058c005016e361c01382b71d42037c0588469090e120c2448e9d1d3e3a9495280850e9e492490a8fd5007e3a3c11f8e91207a49144188e98816f21fc75080b9004a009c29d829f059e3a9c4098e8d033a02dc74e846d080a327205bc2bd10263a340ce829f00be3a9c31a82cf016e08bc7518423104a1b8c39991c11d323a5c139824f1d520fc4747422f816e204c746819d053e017c7538635059e0014031841b11a23a941178079064e11c42358ea91d3e46cc41e8e992cbe1d82193c29f00be3e4a05bc29f1d4e021405b800f1d3e0f0c23f83271d46106c437875d24b24c1c3b64327810a06f474f42bd90263a34013855d0ac63a9415e808501023a7c74584810a46155215ec8131d1a067441688131d1a159475185631d4a15741678ea71d1e07a415e8e9d090a108c1f7850505a30f1426642bd88da16dca4442b989060adc45e41f788da0fec97c40b39d5212240598ea483df3a5431a82cf090e11fc7548e9f047a07bc0fb8e8f246e3a4a11ac41f00b60214151846927fa17220b0c6351d4d04760288e9b2ca2010474f8ea711c63a5431a87c2816b489c3a48dd5002e4f7a057ce8903521c7a038c1a122b901ae90e8e90804b00cc0358e9d00e23a2c012846908f211cc15c8ea4804b1c1c0358e9d0b8a3a2426a8ea3023a3a441688ea500e23a2c012802b015e06740d48e8d1d32204c2b7828d1b0e3aa405a8ea110863a54a0683af0e0902d62b780c901ba1cec8d8838902c2537a057c2bd023a3a440578e9900d63a7444d811d1d2201c474585c51d12017405a803110a6484474981e906aa4f4c9ea8e8f280e09e41ce920b1d2902be0358e9d0b8a3a2408e8e91064a08d41938ea9015e226c05a811d246a3a42193c11d1d2201ac74e80b50b7648d415ec2d11d4a01c47458033010a3a7c159c481056508d61688ea500e23a2c01980dd046a021415cce9f0567148c2254235823a3a442e28e8900ba02d436f9259046a3aa415e92b31d2508d60358e9d016a16ec11a411d85a23a9408e82b91d260b047548083016a0acc74a82cf0b8a3a2402e82bf1d3206a4372875706761dec38480dd004e0c9c746839f035223742aa433b80e23a2c0358e9d0a1e148c21d8e9e864f047415c8e93010602d41598e95059e1714744805d057e3a640d486e50eae0b0475480dd05a23a940388e8b00d63a7426a8ea30ade08c48d88e9f0a1e10ea08ec0711d16047408d803106763a841938d8700d63a74471881a86770d24754432780d6205c74e428d89121a9c39d423189025a6a057c0711d1600cc0188083010a3a4c74f848304ee05a4225407180d63a742e28e8914c601ac74e881504623aa40388e990d4e00ac19d8e95051a009401382cf064e037c2e28e890346020402e80b5020a1b7437f839b0672057428793b080e30cec74a80711d2217147448325015d0cee1188ea900e23a442e28e89034602040358e9d016a04143838ea108da3a5c26d92331d4a0c9446a8e98864f08c475485c51d1201ac74e848914c50b460358e9d0167171426d8e88815f0a34167803105a202bc05983771d250b4603588151d390a3616782311d5201c474885c51d12068c0358e9d016a041401980dd05860af474c8e93064a0cec56980af02ba11cc287844b1d3d08c6383806b1d3a11ec0388e910b8a3a240d1808100ba02d4371921504623a544628dd50efa361a118c5c51d1201c47488e9700d63a7423d81a3016a020402e86e3242a16ec12594851d1d01c6018807104620b3c74a8243856608f2118c0710462171474481a3010201ac74e80b504863aa474b82491d4e361c2d98326848701c40188c26846301ac74e803108f6309c75441598d4e4ec2038c0711d4d02ce0358e9d0b8a)))) (q (q (ReplayFast.packedGroup 6 0x32c06d81da912714bc8d2488989f6510426784ad0271221ea2d84c8910713ac252853123d521fe0a984f090f306ec0b748778946054ca0084bf0ac247ca431d4c324721d3242fc3b7187521562798f2490a7563c5ac46fb8bd21bea424cfdf1daa05d476147138d621c4c10648438a5e524a41ec15324c120ce0d9832a90633b2c3fd482d86da03f496748298cd21a1a10dc1291e49083e107821b006d209e4da8129126d205640a892c904b03e40ed482193822424094894289e30dcc989445d87a2123427884c50ada05ec22e481ba1f24374319910085e314b4178816a902f2e0c51081c5168d205647a812912cd0aae0e29424854f0aac15390768e0f1c1c4eb481393b226240e28906901f57941884805a9de3582401c1752bfd1fe640188048fe30dd492f47e18cb2197c47347c5822e497239ec19b0e791f0e0cd94d885af010416b47b981e61ee2191c40506451eee041937281db03b403a478588e24ae20fac03103e91df623990368873113c21c42b9811a0ae23b8c03b215908ee0c7823a84e7061413946a3a9561a8a3b7c0e727b907d600f81f48edb575caea47618aa229923abd1bd08c5188e311825a8e9f03e43dd40b38a4602ca3a4c05723cd1cf607288788e6f4f1409e409584fa0252397c0572c764fd2396c6550cba08d2390c1350262163a38fc4e9239d1c76a30838911851c1eab589868df71a1432390f68df3176c67346518ca20d0237bd2a10a291b861c990fe8d77512c32b91f68acf124c31b8f9f0acd1ad62a793468d6713f42654119821a0464265469ba8e6487c265463f89fa4f2204fc09f087905f6094817c8c6318c46be860b1b0118c630186071af50f3e6bf8d850c02360a105c1e900be0a04022807f0e360f3c36886c10d6a4b1c17e820a8c3757b432243b3a91a521c4db419183220ecc0ef460f86164d32189c2f90625173615f823c8b93195c18c86928b8b14bc8ba45c388da125a2e0c04707ba596404b453fad32167a29ec19706c2547a29dd58b19860f4c67f439785860704353839688f306740e4439786ce0e5a21dc1012c690fc633e854b0c3a1aa21d5d34d07dd0e6e010803102750e2615f93308707032499a438196ae2d3c1eb8b5086ef240c4dd812912790d2607c80aa867719f4356432ba5fa1ab2193c37306fe31d216dc59b00e652441f042d7882e1f1492b82a8859f31a490b930c84c3021413041e1818603340f042bd84c63262152c10f02d90a3676a8453207d09ce08781af02d908ee07c823780a6029a11ad34d07e508c62f488ca845f53140ef9026801300246b5822f0bd2178c6b4422f9ad635d42c98d6b2b9507be02380e502ee4fc40ad41d3892218da0b0c2db0c35051e2d28b892741047614c835f2a82118a062c033004604e205fc08d00ce0b04ad540bdad06297205dc08d0902502a008c0111de63b7413d8eea817314e46a140b79a8a14e46a940af815e276c27289c0816706eca9c40af89da56ba036c32b09a64792035c1c10ab10146161940e804f18fc3f8837906fe2582012c04f2685004600890bf04fe4182008c28104fa4162007c0f3267d00268eb8ce924a233d2003c0071d22238c05b800f0021001e74b8007054a3a4c1558e99055a3aa40048ea1053e3a542e28e89016e361c0078e8d017e02ec07083ab004a3a3c01f92950d921b3438787631d4e107c46a93d51d4a3a2c2b1923d256221dca404025800e0a7c1258e94801f001c00481011d2a0a8474c82a31d521714744800f1d3a221c26d8ea3051a3a92007c007053a3a4c1518ea9053e467c748400780120314003800f0e5a4fe2007c0b7001e00460818008801f001c05e85c51d12002407080b71b0e20cc7508ea908de003c7528e911d2e235429f400f902a3a7405b8d8708e23aa42e5811c800f171474480110172002400880b30d861c8c2e28e8903463a2c00780071d2201440358e9501c2032405b8d87004a009c0578e9300da231a057d41303a64f52036c1eb11a5004600780071d220144008800880a3020c0408e931d160d54a734007801e1714744800901c202dc6c3805b00a20e7400386c30d9201b43878e8d033a1f843bd80810301001e00480e1016e361c96680b30006001a036c3ad1d2d01460578e95001e17147448009016e361c0368007035606747528e8d27f202cc366876300a23a7442192ed1d51014600485c51d12067474693f903563a940d18e8b016e361c0288e9b02c21b82028c0090b8a3a240ce8e8d27f202dc0288d86816700242e28e89033a3a349fc80e1016e08da003c00901c2032c05b8d8700b61dec36f922d0d86496400380750eda0fe41f485af157502be0078e97075601ac036c08301022122035c5c51d1200240808e8d033a004607080b711ae361a007c5c51d12002407080b71b0e3a640d4806b11c217147448e99035202dc6c3805b00120384007877b0d863a6c05b8d87008201b2007ce990b8a3a24001800f00223a3c03686c3244e23644108e9080db002407080b7259a361a008c2c5016e080c12b80091d3201b474693f901063a4c8ca85af016e361c008800d0b8a3a240d4800901c24a5405786c30d961d243bc87330f0a3aa4753863104764f6a036c0b71b0e020474580851d3e000c2e28e89035200240708025004e0e7c036929502e61b0c364816b29ae) (ReplayFast.packedGroup 6 0x2c92038c71d0282258c0ab807109de3384576853f16b913be277853315aa2cfc29fc2090a7d14ce511891489df31ac5738b57227a0be42ff91e106e231d2038c15706da01c45a9954514a101c64ce815706da128c03888f90687054c3ce946480e3113427781530946519429793751416538c2ff83710c6e18e492f8343053a2cfc41180710745055e1b48157199e319c5718bcd06e64fea0abc85502ae31c45768bd7297a33ba0abc15705fe128c2998ad50c7631ba299c2ff09460dcc9fd95c915d5055e251815702a651942978a0b29c617fc1b8863906820d0c327859f04f62afa0abc4a3089a2ed4299883f227a0b2c6a185ff08ee47845058bd506e214bc131936f0c0a0e940ab940090ab33846358a2315cd1e7694393128eff17944ce471d8b62267a37cccf10c7715f4ac9941b0ca617fc45745b1932e26743b693888b0b2b8c1b68a508a672afc277c36d14550f6e662833d8bca20a2134c08f2ac1055e14283db246105566909388828305548fd81550282055c6558c2b1952128c659833d185619e45e482691962184c38e84579166174c24283aa867b128ca308cb1179209a617f88cc82af05541348cb9197a055c660426982aa050413484a107ae2f7425e42699992128c13494610a5e469466f42699992128c66e8cdf0b0609a44498a0a84d310cc522415582aa32a465584a3195e30ac65b8cb30afa348c32982ff1791099e17f866b0ca505560aa8cc91aa632e20aac1550282099c1348cc5295a563c65f426984d2518429784a307ae469467884ef0f1509a6251826908ae33c4675857d086617f490991a1067a16c432944579a8a1be2134c3d729463b8c673426782aa050465e8ce30946337c21991a1234a14bca308cdd0cce160c94e94c682ab30c461c8c2f185a0f5c0b7878a8283263c4c9814110aa05540abc433242617fc3ce8a0a82ab050442a8cc12a3233fa0a0c85508ae32f466f8cc90866128c670888d111646848d2815302aa055c2978eab14aa282c66e85ff0282223c2fb826904ce334c2c2877f0a664df431d83d901ce488a22bcc35186230b46178c3708660f5c22b94a290ab349442a8cb9198232f42198ccd197e19f490985ff0f3a1aa2666ceab198521566b08d6310aa33346678cef19ea35162be843309460f5c25e936f23424ddc341929c999b35846b1885507ae35146688f3d199935166b08d6310aa0f5c6a283950866115e22b92129a8b0f5c9b78d4519e1115e317845690ab337c6718ce1199210cc25191a1234a05440a9852f14aa223c66984f310aa558c9be811f0386023c0cb488f8036223c33e945f07e21ab4161939a9ac730d46188c3718721794a514d61932e0f5c6b0871f19e935861eb953519ce3cf46754d53ab0a33426a2d0c328ad12ce01884b29a8744f4a0b85149a4b32dc65a8caf0bca1a1c691c66b179134361eb8cff97ba1e2a5d7d16122aa2b962888ff887032d7c5a883810e3d225e66295bd19c522464988209132d210650b820914a91f5e5848ae486030c2418081388f9713f43dfc5470ae11edeb458cc4867f151c354416f89d230b20a0c67d06761aa41b885ff067e193c2fc40638036021cb1d814080b30d540b7401b8036018c19a8d250f6e016403147b780c614043db45bd8b0616f23dbc69700c51eae1de83dc8f43138c8cd479d8a5e4642214c10b0851110e28784428853143c0ad40698cbe133200dc01b0f3a0ccc031c7d700c6138c8cd87a080c701a4031842b1a490e668a4909f0b6e44e206ac3732c06451a069cbaf1f65019e7a984bc80373494034806300ce1edc00d84fb0851006e3df801b2a3a1f5a033c01b0fae510c3d040659e323d9c26d8f6c8037211400d91af0f961efa00dc0d501a621141cc87ab108a01a4033801b1082225c1bc80650d2219ec948889080b3211402c406580ce0194b404cfb8d02141a674c4db1f9532765d78fb0993312a48ce4c978cc20d5cb34432386463a04a58917098f70f3c8a44c7599be506c57347e185761f82191d289064639ca62dd6612486538a62ac16906dd17b688f910f09b63eaa21ac4350bd930ee61d817902ee3d0261dc00702ea3b4a5c0c45f22f52dee62f85e718710e561ca8d712aca3602513c08929fd10d621a817b02ea3ac2510ca17144e179c51048e1970223845bd4c27a0963c549b58f8296232c4477e80f51dd92c4607380e921bd235646a8b10984b358c66c8d229847024c00342df87fe0b7a60dd15f22ee0fec8c44c159e1e4594229914c978b03d4079901a80e3158c038461188e20a8c3198610851b0a34824409988d6114424a927501312f068cc84cc975f2ebc26d84d322652ebe89a84d522852e0e3308b69896212bc01b455b8d56156a5a7c4710c66126a31dc4910c7617fca318a0b09c614bc0934b4b8aee06d42b84ad395a6066c0d18f9095a73f3c7c34abb80de1dc401e800694cb13a44df4a6389061112435c0f5082221aa52ec08b299123ae04092c480e311ac079807125e10d4e0dc83530a59238e6588cfb07aa3432470c541171523762a08d5a91b300a49cf48d7a2c643542f9915491ab13d42798ae491a7448cb1b909291a3241c09489409193253c274895c84d709ac00348c78d565864356463198ee267a1e7c631079d231626884d31f5d22ce32c865d0ba1227e06294d09137)) (q (ReplayFast.packedGroup 6 0x5732033c0670cf247e4038806724da151c133409f8a8e5934aed852880cf01c40be807100ce086c0aa8363013e258c4cb82ab14b655145af42ab9a42517429f8669239e0aac2ca90a882ab01c403381550436027c4b18d21132e0b6467884a1097e1edc22f8b5f085e0da49bb826315dd0b66a2e853f28ba0c4c449852f2b1e15a452b81c518d9086e038896300ce0db41b5809f04362154690944885571284334865305f2214a10dcce3104616120aac07102aa05f604f8cbb2a3a33120aac21b02fa019c4b18d2105ce05544cb421b813e01c20aac2d9055605542ed84f105d20e0417f884d118505f60be821b1a420f6c25e86490d120b621c0ccb12ace3352174cbc92ace2f3a10dcce3104651220bec06712c601c42a3946102fa0da4174821a82fb05f4277896307020be4a7d8a5b2b0a2932277cce31ef25482174c54728c213ba10dc54719be3374573858304c617e42fe85ff085e0ba419f417d8a660db44b1817d04362bbcac28ade8b635474669453380ce258c038854728c21c741b684ef89de086e10d8c632b0a31ca10dc4f104c6451c10d8bd889e332ccac28cf089df2bbc5748727157d0f6e44b951d19590e960e2963882ab2bac55f857d09420bfc956406780ce47ec0aa926d00cd0556033815500e10d0e48a88912aad0d0613185f882ab19e42a386ad06e2585c0e183a312f1050699b852880cf258c038814102aa16c41a08cf5013e2f6417f8cc506ca2bbc69084a10cee019c37c434199ea31cc1a08cdb068614bc690952714b6119c1b6808f19e22bbc131938e86872f6417f84f102a2149c24f95c919e10d066398cc50a8e0f6c52d83430cc6192c3df86ad06e20d041d284e323fd0e960948b5f06d205d41d28aee87b731cc5ec837306da2bbc4048cf0868731cc5ec82ff09e20544b26849f2ab633c2189c66909420bfc03388ca85571a14323866b28ae2f220aac14102aa0f6c661415582820aac0aa8cf50a7633648e7415582aa0b6665b956719b50aae0a082ab196a561467a42ab82820aac0388cb70f7e138cac142ab8bca552410dd585179105f6669951d19c5055e07d846282831c7465e409f8a8e540a038c21b0cf247e40388cb9185a32f4632809f149e21fc5e5409f86d60db41a18b5080e301c410d8157013e0c4c0a0958f02fa319c5288cc705562f320bec4a302fa2cfc52182f902a60d04943946482fb128c16c84ef02a613c40a98bcf164a07140be44ef942e295c2998a2a85b32d5c7bc943b17a1050651f8b37025250ec5d2409f82ae086c33c814100e21e94189836f04ce006ca18854d05b2190404f9398862753a410d42678cf2538c419857482af01c41b5836d04ce0c4c0ab84a309de5154251958f15d22afc299c2f90f0d13beac78b59164a0bfc466893e862731ac5ab8bd105f20dcc63a4267986230bc59b958f094630cc2bd92851749086e10d8267062630b465e8ae106c651545a843138eda18ec299821b04ce13bc1b1831300e2086c13384ef0a660d8c25186390d16194425182ff0cd61a147a9878a8d17280ca2a8a168ca35194297945d11250c4e6718aef16be1edc10483128c733de4792453393260504038826709de0dac299885519c514ce29989968a7f563c66a4533894651748cd86f70a5e224a277c4ef1871099e038836d0eda14fc65c8c2d197a331452793a328ca14bca2e946117a6339c2be826684d3054ca3088c30a5e0dc432885168437086c3b694491989086e03881410a6618e410d8d2104d233246688c67198e2234528426989461e741348c731486222ca3242698d16336c52d88770f6e09a45af468b894651748cd888f112614bca93868b04d2285a449d46117a5223e5298cd50faf3014a32479d8f3a334a10dc21b0c720dac3eb8cc919a22d4c5718b7f198d1f5e0a0807106d614cc10d86390fae2d5446a9455104753c466947d790460dac3eb885596be515457747d78946517442a868b0fad21561b58b59180a1bda411cce30b0b3d34ac78cdc843718e429980710282208c2c2836d043633445a98cc7285e294210dcd2104350aee13b8fd705761aaa10dc4a306da086a2c2c82304f221546688c67198e1614279888d838a15a4297945d28c2332a42acd2104d3128c1b5885518e6296c66d81530a3609a49bc485586d6215452181532802222e297946128ba31b242ac4a328ba0dac42a815328ca146c297842f28c21184aba8cd490ab295c41fc61316ca230a411ccc919c6334c4118b57285e0db452a482386d61e7652a81530a62500231cc53300e2050429f86390e3a055c251845f085e145429795028e3b54346714639932e193c271863919a219a453f958f1995193e2b88577087a4bbc22f8023237518e61b5864f02a618e2327c4a314b6517422f8a57085e518429785148c73128c950851a8a7f0504038853306d2265c29f876d0c7218eea248cd08c73128c10dc6390436296c8cb88cb0b3612f231cc4a316be285ca32852f28ba51845ac453f81462fc417195231f1d14ce61c84e909df466c5d2415796a6515457140718e3a47ec38e8071197230b465e8c6529d22d440ab8a4f06da0d0eae38ae082af054ca708bca80e31c740388963133a53a44cb899328c6138c0ab836d12f21e2c2cd925515564fec1b98b2482af128ca3184e30f16166c92a8a210686) (q (ReplayFast.packedGroup 6 0x4c7c49948938f4213a44494a0386f2227a449cb950b36473a3d0d50f0cce1e8495486672a1e1a1c3d0ca2d146a28e4a8289fe8b0b230ca3081c10b0a59123b6cb7916862d545b6468785ee280c188466780da119c38c9629085916262be8a228ae7117c9e28abe80db1a1c2b9806d15d115ce2f5806d0bc61a1c4f5406d800a1a1c56d87a100da1afc11085a70cb616244cc86670eda15cc52d476d8d021db2036c7a115b60d7403647a1965e2b6c4498a2b0bc617a43438adb165e224c60487a1112d224e73685ad0266224a597cb2f0d02142444b4b2f9456154c56d4a2b8bc617a43438c092aaa28aa574c68115d12b6e5978adb12612cbe5ae8b2f16b22866a15865b14312d765ae85db15b62cbc66f8b7317a12d7e24f942a96bb2b6c343899891c70f444714b2fabae2d7434385e3165e13d44dd4b5da3361a1c7a68bd2965f178c3438b5d165e56748cb4b5d8bc617a48cd8c0896a7185406f485f8cd61a242718ad48d0f3e245a9868709c61a0c5ae8adb00ce252c4bc83b710bd2d7656d835b00d92d6656d894a96af070c08f818296ab524c1bc856107452d4e63b868795b61a1a451c54706a61ab23bac7751146372c72f4b5199363924206910a967f14c46a54b378cfa184c46194610a9a115c15f858507210ede1bc83b6964b2efc51a91e317f92c3609e800695ff0f446884afb91523142577c1db15d701e42164ae9a3922672573c0cb05e522d645a93250d512b8e324864495c313ec56ac005110e2b542644adf9cda16b4098889295ab12ac2568223042600da55fd1cb08492aae2c4858b0ae513de27b8c2494ff19a454d848915f529762a4857494b74e4c2654893ac1e00142d2865b0caa224a3b6c76d0d11295e31c85a494ab22d431e4a5189da13a463e4a4f920607144ea4a4da05e00a2522d3af0991288e31e8a2308bd290e27489ba947f176c5c28b0d28aa312a515c5e929f1289eb288afe944717fca3644f393a613cc4dc4a218d42499c46ec8dd1a81285e8ba8481140f12a4b424a03a8d608243e84963818e420247cc6150b9d23562548660919710b402784ce918f32347e98c88896312bc25884452c6614a22b9c1370ae522ce2ac81bb0a5522be32d86510995227eae883a2912f00142b8861b0aed224e36d84cc912313a449a488f85d215da445c4e3232d217e4f385e9134121062ff869e8faf13b44ee47b389120adc06f478baca2109a3c3c4ed13b115ce099803686ff13a44dc43438942542a193c37f2c2905be4cf806d929615cc036834312c60c9c41e899280db15cc4a5878702de0bfc1bf866b00d91e1e8cd894a876f0e8c0e183b68d0f4e9c03395f88ae7019c4d043b7aad215ca193c37f23ca14bc989815122e909a61348bb504d20c9c60e426990be0dcc1db8bda80cf09a433c91f900cd16c644f902e867b506413a4067867a09a433c806723aa0d844bc899528c6138c3c388f8867b0cf4134899712c653a43c58930868b1544a7181b922e90cf681d833c84d3267c134835b12960d1433586310d110d164cb826912c61a1c2d88067067a1ecc3eb82ff068a0bfca9b4345927e0d145a947d78cd22f342a3888b28c2138c53f8bd28f670d9448a45b1932e16c44b18687067a09a41b287b30fae21040a982ff1fa254dc49f4841942e210495447d7964a28ac10484a50fae565c5e947b39556280c55f84a50fae54cc574468786c609a21a2c263095259340a883448b630d9c134c99f12f209a434385b1067a26541b0889311f116c62d88687932e0cf413486690f661614931899884d30cf41348c6b295a563c63642698d0e0cf4033899712c6223c48a836d11f2225c1b6826911f1223e498889124a91a1e4478687067a25e44cb8897932a224e8f194ad06e2230c4cc4687911e019c4cb833d04d319a44b186890d0e138c2ed888b133209a44c9488f86d623e23bfc54711b10cf64a580670efe223c19e83431262265417b835b12c649f44c984a9291e24c219ec0670f3a0cf2447c77f25d60cf2446d0a30d551dfe3bf9463067b26744cb833d133d222e25493bb2c9a151c9ac477f92f2019c3bf84fd09c60d0c4ca8787838a4ba23bfc4e3132e1dfc3c34343868623e243fcb87072121de99e86ae90ab226c312485390a62154228844f1ded215688284551df5214e77e911308a6441a426c29d20ed208e5f381710a9a1ab23dbc6ad18f21aaa3cec67923a91e2e92a820912290d0e1b5836d068624c23bfc77f133d1e1e465899e8e93096412a80ff00f51cbe18583aa8437086c47c4585a8c215342c2401b80362f02393c01b14b91c8600d8a268e3b006c5c146f980362da236dc01b0e911a2e00d88c6841f006c107465180361c8230dc01b0c35192e00d872e8c93006c50340bb803602ea31dc01b2735163e00d858e80a3006c028463980364e821c5c01b071517e600d93988b2b006cb0c41478036051a2c2c01b1f010c0e00d83028a7f006cacf453380362e7a278c01b1fd513be00d86da897f006ca0643db80364fa21c0c01b28210c4e00d8ff285d3006c9cb42dd80364e7216cc01b23650aae00d82dc84cf006c8da42178036085a06fc01b01bd00de00d803682ab006c8cc40679322019c0aa88f9126204a4a1d894a843704a44984155a9d20552033c36100cd05f61eb898e82ab54344cf40718036) (ReplayFast.packedGroup 6 0x2dd21f6d19b07da13a453b43edaa1226fa1dbcb3317de543c51d42fd92820bdc4f889e30afa0bf21dad44901261e1a0b0c09302c10e9e3018d6c86f7001432b823902a90ca64f3895506f2260a102c5e502cb13b44e9416186fe1794532412597de17945f44093a076024a05ec801100d024e092806d017a05940b0836b0125058600284fb02c201c2049c165024a2b7c0498361289213b4102412582ca02f40368005289e0dec194814723de3d0c0b0855314c2037c09286692a3a4e4c267811f0d12203c63f437ba95213ec1da854d15dd0ca6049951d13a6176c4ea430f866e188a102ca3f13a5059605e80051e86048432286490a9a4eb4a24412586120e3c0b28358817b024c1f68125040a2b7c05e87d7289102f604983ed024a0dac1878205024a0d8404986690d0200149d387d5017a0ca40a386bf003e09d4054944f07260cdc3f3869f1dea43042da827d04fe421486e823f20c502e62a080b8861f0814092809300da00142d280a10c7216b422f836706c21a0467d842d084a09348e586432bbe17fc29786a2840b08140368005061e049410280932892519c1b5837b076e0e9a1bdc5db124252d449e420581260dec0928093040a129c9d384e30ae214bca3384f30bb60dfa279d4931309129e9d991dc840b024c10293a6824b024c09283ed94fe18f21bdc9ef0bb6279a092c669024a1f5c344412582424e9c2718ad5274e024c090837b28ce0fb42ed81252b6633e4305842f0a5e55349cf88c687db26141bc8a4f07450dee04993a728ce0d8c090837b0bb60ede49d8b7313c10deea33837b074f13b46aa437b86c60dec49e432998b22cc2142ca2708bd081605e85db09e50496092955f192904965928d5716aa3252049c093040a0d8440b8124840b01b40498285000a0ca427d82048653024c1b582852892024c7c483a70fae0d84271868318fe0ca49359255023e4eec265849f2c4e165c3fc8a20865325b419494b512210e9e1b38092865313b45d542858126048403680052892138c102c617111e18541f68ab482431a04057944881270484a23958f01250496a3088c303825912049c125012604841028a4b142228f455094bd06ba2902102c205012629cc4794205824a23dc049c093024a0484102944906ba138c013889e840b024c10284e3112d08160928a8a812704841ae812501260a1410282c50652531401383a286532fb4aa642858126049401391e312a508161a383a1074e0dcc0e28c4c812704940368093129219ac01387a10409024e14282c505de024c335868909c615cc0558329048a009c10291e50d3e14bc2ff85d32afe0cb69cf957686530e4c0ef8027040a479477a90210ac205dc9308c20850b0a143358a510d110a165e38bbd2ae62ee2049cbbf157a2e8c5e1857d04c617f4142842f0126117c5db420598522f1c56e8809194505fe02b8036824b0d8c090cf89024205fc0928a15107e05fc0908125142a284c8cd84e30cd61a1c10283b714510496090817f000a049430988c30b0a0dc4a8e8ab31689049603686670d0e04840bf8125000a0814187c3b50c3652a2102c66b0d12081455c8aa916aa2ac2102c93f2a3a2e2c5a288a929262cf42978029273e2382092c005164e2a9c5918093024a230c2c2837123c62caa092cb35274e138c09283b516ae129a0bfc12100da1a1c102817e843331fc34442058cd61a243b68c7e82ff1db4092d51d16550486090868702fe081417b806d000a0864524919b0622047c09284e3152a129c5aa8a80843301b400281250cd652d45088a01274e2d5427183b714110816090806d0d0e1db4a8e88fe82ff0484343866700da28b451a8a3913fe082458484e3062a047c9e2832f1462514c51941218d0e01b4002817f0242184c9da81258b0a0864a15412182fe1a1c333853505ee16bc316806d07f20dec2f7876923360c44271811f0242049418793bb094e0cb40f4820506522b641bc8b1a894f4eec1da94a91696144c90692010cae196c47c432d85ee19ac19684a72a3a356a29ac06d0d0e1db40bf82f70cd6199c2d7862d07f20dec2f786890ed20c44271811f02420494196830f2776279c2538205123d129e4d489e113a61f1c4e385350d7a129c8d2437b85ee19ac187859705fb2d7c329417f8d0e01b4002871f02fe230c2c2837104322c940368b01157a224c1d14219918651840e0821909520b261f6855482ff1c7c34386670b5e18b403683f9105e17bc6088bdf1592302c428884f177e1dcc3bb866505fa024c37f8a1b074e57fc1d1817f058e0b241bd815d0a861b9250dc1c3038a0ed45fe482f8e3e1a1c036882f157a2b3c44983a7058a547456394a91dde190a449c1c3038a0ed4563482f8d0e08248cb831509c6568240bc61327691c7e03686870eda199c38f951d17f91db6176800509f60ed45a586170c8607645a9471f921e082438f925506b62ec238fc20905da0c548cb811f09c64eec4a68bed242610cc4a84687800a1c7c3438a1b0eda184c4618371276a1614ad18b428edb2abc49f8b2916f222a459c835b16864e9c1bc84e3113e1db23d0cbed0d3d1a1e38f882f0e3e1a1c954894e8d0f08243438ac28e3f1e8447887a10cce0014449861311860dc49da85850e3e205c1eb8b4123c62d8a40bc81707462d1a449c7a11276224c33387a1127e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1682509c09312ea257417f8093004e249c4ba941b13e528463fc8a010b4502de87f80b721f9282613487f9017a28049e5499592f2252c4ca92bb1341280e06e8ae68f9f1f3c72b4a01817a17743fc49ff872618c428589a3804e268a4fec0d9018e0bca4d7ca4f1309268e11395772285094e17982529333405c31a902c817327cc4e7897513ca26c47c28926816f02e405b43a78c020e9a46ecc8f0a4d20ce4198d788173237405c85d90a722cfa05cc0b90a62353246ec9990bb223724ccc0b91abd23e65908d8118be30644548d84864f243c488891d12360c9c49448e19f760fec7df48d199ce33bc9018cf2919330f45ef8d0f15ea22a468a4897912e2c5a463cbfd1892355c58594591ab5225e44b8c0c915f2bfc69648a39a3e0f44682489f87a60f5457847878f0e33ba44bcd7715f635ba444cb190bce2c82419ca931a92314c41e8c0e900f201c60b47cfa276104c89444218a2239ea20dc8971066108420a841b1cc5101e20388890802104c8984407a24e393c20391248f931f243e78f72912f20cc44b8417081e3a0244bce69083a456a449c45f27820c8a407c80f163d20ce41988930822104c74248939cfa10648c4488f99ea32dc2488cda911726744c784911329222672883fb1ca9217e42f89d9091e269a403cd83153e317441e8d4e8eeb1dd44cd4631900e18c242fc48d092626ba403cc77100d21461238864909f00b490380e31df920fe41f85b50b6e444241fd0890b664252419d15f22ae107c732482f8b965022414d0fd1f520c9484848259a760f4468d48178066008c09d428985122e4a407cb05286a2c623ebc03d0076001a3bac7d71339073607581cc86471dd4191480789d6276a401c0cb00f5082e0f4820b2d25200693f899c8f1f136c88840b78f1e02da3f8c65d07991f9e990940914151f8692196610d591f5e4cc89152b62265a3eac5e113bd1e86620826315f902de6b28541016d1e3e29880b68f0f33dc5eb8c3711522bb23bbd111212a16dc89147739a66480c69e476d99e649a466b443396a210ca326c3d50b3b167432684bc8e3f15dc5a593948dcb04d49dc4215a95e50c482f846700aa006c10a80a501961af6225845e887b15dc21e8b4b104910f621e85708d47518430984568d135a5c4ee46878fe2200c935468385821aaa112d4af042a089400d466b8a8e517a334c4a92bfa45d2333d1bb00511996a94897c8c2f04d409886388bfb2fbc5f58ba72bc22fca2f7cd6f1ace4b8c6b945d19a6633f478f8cc08b7b23444df42bd95ae320c64082bd183d165e1c183128b0b4904b3081b10ae915ce4fe88f08ac306bc324454387d2436229fc5ab28622aaca574535981a30242538c0a8a272404ab8898289ef0fcc1e284c8876b3c841da44f381ea2d3a04ac0e3012912de07984b6876f19641db4059837201620fac03303e913a60338ce489c30d443f044dd88d61e3a16dc05b27c900fe01f82da84c3018413043e7808a0f9a119c1e90465003e0d0800e896f0684b0844a78ce616f2219d109221e0fec88d43ed89da29ba1f2ca07088a036c0a18a16876f197c451964c86ff3f5c2e9437b87aa0f4c4d142fd8cbe12b4255853f063d086634084f6840b08645f741619fc21a14335895e8267151cb0b812190661ab2049c06d105101c662b85db18a101b603680710126048457094490d022322090c07109d25122049c0930bca2554038c66b0d12024c099820500da058409984fb0cd6024c2ef85e505fa04844ef89e100e2279ca8d93c70a5e0de4b4a898285fb024c03681610266177c2f289df06f60d8c4f0837f09f61efc2b8852f0bca271c95f89a880e3001427d88af0cfa0bf4b0e807086f713ec26493c511960dec8e5845e86ff27844c191d113cd05860998161233504ce42f81330d0202bc8cd43219a7a311c64394bd160d085e33e837e826701b40998121042e024c3358ae10d12138cb1086812bb24774aee95d11cdd085e0368ae1042d0bf627d80050c3e01c210bc0930bbe290c8cd413380da04cc110919b2966024c2ef8a428267001419794410b5a04cc2558216843334e469f8b031152310a049c09307ca024c4ad809304320edc190836b0cd20bf21dbc06d15c208621dac54707e2517c30f863a85270a4c9e843218642154c090432181260c844ad411982320532190c06d04320ed404984fb0cd20fb44f889e3131215f450189f90f7e52a42bb8b4b139a14bc0e181db094a0e8c03c8321076e13821f6c36302410f963c384a6824b00cc222412180da04841f2812515c20fb21f2c12507ca179449d43e5824a024c4a04125824a048403684fb11962222092c12507ca177c2198beb06ee50ea219c5df12ae542448143e5812626fc0498669024a10cc4f583e513e110ce049895a87cb0bdc25b8688876f0f94215437f8c3e1742092cf89024908660498a65289104961db85e528d604941db85e506fd04969d2809323360492090c1210cd20862090c121076a177c036851309e61374a798433278a138c8cd89568a2713cc09085870b52080c4458ad489e713cc10283b489e70ed42f2919b12a913a6276895289bb3e2422f84672ca2109ca7987188867286451b8bff17c22b2c6098bf708661372253c0932336256a1f0d19b1255006600c874707c10fb6a868934876f024c1db83ed2a1a) (ReplayFast.packedGroup 6 0x50e310809307260cf2034c0690a060024034835d06d20dac06782110e32494c17281428423006c004806906d6033c1cd82428287494c0278575027601ec08996852761033e27e85c9099101a600d836306ba0e4c50c401b86ba1fd400d944702dd006e1b1835d06d21fd403482030442006c0a180cf08bd050e049853b04620bfa067c36306ba0e4c3fa80930fde46f4451401b86c60d743fa8369019e01a418e821f0422006a067c093019e034440c4069a9661fd4034836306ba024c3f7836906d6094c0a1831f0cbe0bd41829663100e20cc50d943529da08bc551414384a61fd4034836306ba024c3f78393062e1fd41b4835d06d652cc1cd82750286014c232853b10ea22244074143873609d409d8113028628ea129c25306c60d741b583690fea52cc034871905fa0c7c17a80930fde0e4c233853b2afe449489382ff143628a4201864c85fb0da41b582530e3201a4004925305cb119c2ba8817205d094e3fa836306ba024c3f78393237a101a034d4b30fea094c1728069063d0b961ae836906d6281c049845f0171094e1b187f506ba024c3f78393011a46f42038253057b0bf4266425381261fbc1c9813700f64d7c07f881b13ed08be2f48b7b0bce361460c883d1aa1050e172874880130d8c1ae83690012080c18e82110442087c0a1943104a61fd400d822f06420af410295ad09710c861c98621112e13a488083a70a6a17bc64a42bd845e08141ea86910f0e200433194d50d3e33b212ec621144d094e1b4800904420d741b18093040605bc12988f9098a179c1188f350579094e0048211028650c410f831d003508c62d1839527fe0bfa117c2690ff20e1c1ea8a108287002410f822104220c74101836306ba0e4c1b4836b15e609d40a18621141208bc12e889709d2231c190849311920f44893422f86c60d741b4800904420c74108821f0286188404984cd0036195c348860c82870da41ae827506c6024c1c9836b0fea05bc3f7845d1062006a004c143063e19742d58143063e0bd4034822f0c4219641ae836301260e4c1188691001108c613487ef140254441e7422f86ba0d8c04983690fea52cc0b788f9098a1fbc2f38a1b286a2014326422b8a1a08aa10cc7f914020e1c273864c828708c41b1825304320d741b4836b07360ecc2828b6b045e28cc29f86930286195c46e453f8726268a129c23104320d8c1ae836906d614fc5b580270eea0e4c12943cf84d21fe43268386867b1fbc00442318fea52cc1b1835d02de0e4c2858631046243ea115cd2121f5086610c850304321fd431083692c8e0d8c1ae83930456174419e87870eda24542748801115e564a19ec36306d60d7410c87f52c8e08ac2e883ce84a7101c1fa83f301ba032c01a8252845708643fa862106c60d741c9822b144e08ac1b182190fea0d741c985bf006a0cf22dfc22b026e0d8c10c87f506ba0e4c451824310060fd2115c2192c8e0d8c1ae82690fea28043fc80bd026e0fa4339857b0b7e08ac3a44503a3260c7a1e7c3930a060f3a1fed57d07fa449c201912487fb0ff420791308a0700cc1f98505076655f21e7c505076604ec02787ce867b0fcc451421986c60d741c9836904320c7c32f865901260cf43f783cf296605bc266845d8df623e210cc36306ba0e4c04987ef079e52cc10c43cf812618841e79141111e34246528d852a9a306210cc11f06c60d741c9816f11da3484281845d043214ec89448ed86c60d7428593c513fd23a642586f90a4d21d6862906504fe3c0240cc6270c191cee06e956c8c1b022c1c988e5103221d447688e90fde18322fecd1715ee30fc5f088a91a3113d6382873a864331046988d2b0c1a2bf215ec3d51a75081627a82bd040a0c848e885fc91a316d42d990988fe3197c3f848afa25e166c83448a3914628a489284112261228e89b8a2b227d13166298d79181e28fc58c44b9898a12e425e4825989a32441b98c0685e70adc179432186422fca3d0d1ed070d1dce2f185e91a510b7e16f8aa50ee6456c201915089d3337467084e917a24b8c63542df98360b7c8ab8405229d1dce20783fd22e117463fc83872a2a09a2004c00918f511763fc838708ba0f54262453b9482290c69742ff81261fbc17f44f58ee634e222ec7ef09ea0e1e1c395eb06ea0de45d3425d8c42097440088d11e0a44bc9098f3508a614ec2ec8cb084bb2854a97857d152e35742e8845d1a2d090e12e824304b10bfe6298c0f1ae20bfc51e46fb9a12449c86588251482290c3d04219843244a489d86fb115e124c4514a4387a20f546894a4187a60f5468045eb9032098c43a421996ee08642f59548947f22a46b84a3d98a6506c58c4a1b94362c1237dc5e90df619347f08d02906307844184a3b93e625d44fb89270c1a27ea383d5770e0d0c9e0138393064e28ec4a347078d4228f2193c0270726077c1139577064e40c486682630e0d28f6a62856913b928ee0ef82272aee40c48f294c4816f089c05b4a398bb227da51bc96b24d225da519c0d9018e094a518c9db038a262a515c3fb225928a620283ff224d289e40091009447256c4ab920312bd288606c89fd0c45286e69d941b1889286631080930fde0f3c88042318ff208c43f74a17812602e2117c0931a420e4c87d8bb3045d26661c981df0a26225c3fc8999206528562cf85e70a76)) (q (ReplayFast.packedGroup 6 0x10646fc474983e20024114472fa54217da396c72f07dd098e493826312e91c7e22a91ab03ed1c1e235844f2505170e1fd85c28df703d490492a304f2113475b46e1808201bcb4780eb20191af60d981b529c51ace9a688b481a72314069469b8ade58cc2934389a3c20e245054683a06a10346fb467f856a4782327c3f507e6032c5b3463185a20fca30bd32128121aa22f5d687124d150e018801f045103462de85f50c0e0dda045c0d1005e0fdc002808b11be22542a185eb11c9183627191dd015d17f61fe85a4863b0c7450545ef98763f7461d8ec11e5902e652980b9150d17a66138fc4841f083c14c45e3a64259441f983c50a49175eb28845e8ba3139c89e85ff1d664ad2055c927136204f441080ab184624222e4c60b0d3916fe02a944484ff09fc85e43a7a27a17fc1d345b18e5a16922d5c7d5132d09ae003826b05023d5a168c0c505a1168e0a9925e8b3f031482f456187aa473a2a9cba10bb22e6a1d3ca0b09420e9a29fc2010991143610495a10a1914ee06c80db0c5501d635c80748a6b0394993450da86e167a092c0bb0249140e2a7861d28bd13b689b85bb213913a63a892f089bb015c9878138898b1b1403943cb8af60f2a1bdc9a913720f444cb40cf86f6033a258c4810b611196004930080c7014c031445d81e62b4221ec3bf09b910ee0b98814807f106401f41ef833607ba205d5a90d51100e1859390813303a404c43fd8cb6185c26643e5a7720f3e06283e4874f14bc8f5439b8f064c6a134c26907d202f21cad34f06670c8c2138066864318e438e425d84ba249a164c61305910c6695589ce8527015414942c98cfa517c35585cf03820b2217ed41905750a1625084a514d908569dc821484bb13b448e425387d23c320b0ca8909ca29e2004c35d0011006e2f3864c801300243fa836301260da412e400980120ccc422816080130d741b5816106d20a14129801b00110a161b4832084a70da414283630012024c17e82530c7a50c430c83190266585c32b86450ac2593218cc43d28de142438c82e58f16117a142c00906c6024c18c82852776262c32782e4850b0c840048319050a142c31e83950a8e585c8ba81af087619121cac61920be1af21bfc02101490c86049836304a7094c4c5431dac46189218bc0c300f502de219806680130dac1ae831d016e0022092c4830d5102e6249848f14bd02dea7480b706c60494049811f06d20c5a05bd4e90172024c09293b9015e0c8418e80b6824b049405cc31d108a024c2a9836901710cf679f8fda864f3aec7938006864327944d89583138104961b18124863b0da418e431f847a17343414125ac2e151c44d84b1013e14940929632863b0ccc049836306ba097218bc98b124e26c44848a2513b5094e12989f683a718040e94231a51608c2181d1a3241e1aaa17fc9b1139e514c4f942fd93160b964ed8909045e478a15ec391111909764ba892712ba262ca5e89f284a708bcac64231a4ba1ab2117c97506e62572115c5512bf5088642f888a843f09ac7a44071989e01c210cc92712ba20244f94211812625d2102c8250bae1f8a0becd832aa635e20b7d4e706fd05861b4836300120ccc1ae8a12828727cc4fb860313f504de5188908819b502431e40b78442169c32e831e8037191423382ef0e32493c0528021048500261ae83630726006c05b8009019a009c31e8137084e537403b831f21fe00141818b9d0fe104de2438a9a819b00242a980b700360dac1ae8363019a1a4432b8659099a0c7ca9882110ba2050c5968393026d050e1268644826f43fc09b80cf21e504de09b8e4f081a449209bc41907fe3942067c99102fa265a066c0cd00360d8c1ae839302de009c067813708be4f041fe413782de009c1c981370dc1033e1b1835d06d60da400d80cd02de033c23387191125033e0b780270726033c09bd0f30a761dcc2f188e2819f009c1c9912d09c605bc0b0853a819b02dc1b1835d07260dac15e80930112021c06180cd0fde1fec0ed8eb8816f0c74004835d06d20dac2d680cf026e02dc8d786450c7a2b3410f413bac3e090a05bc0090276013c05b413b863a0dac067839b0036090a09bc36b019e0e6c40b831d0b5a006c1b1835d06d204dc121871900ee04ec08985912bce198c33f869709c6119c0a180270e0d04de28286970409033e18e80090b5a006c1b5835d06c604dc1158219019e05bc33f91ef0e9201ec121803523fa0fcc263840a84570da41ae8363045e08ac509422f86c6002418e91ef026e006c03d8243006a0fcc1918994845713fc34b421f8736205c233821f00ee04ec0898143142d087e12c93f3084d006e1b1835d0fea006a10cc64509f61c7a102c0930fde0e4c11540b7a3de01ea034c1b10d350026004836306ba0da41b5855300d246bc3fa86910d2e195c27184ff016e080cadf802704321c6412684671332081425c83d70bfa535497242199442288c19388dd02a24c4c51b40b786d200242a9835d00d21a5c27f84e30d22196432b836306d646bc3fa8393063e047c40b839b04861c6403b846702761e8405b8143a99e40bcb42406986c60d7400dc36914250026004836306ba09a400d839304b900261b1835d06d6006c03482210286002410c8393114608469908a7d07e9050e0348221063a006c004835d06c6050c27e94830d65) (q (ReplayFast.packedGroup 6 0xa9606380c901960c4c76f908d08aa030c25f907d01fa384c44580990f290a8e28782a28133000c32e86590cbe032413c827d01310a8e7fd908a8133325c83b40799c26222c94b400380b203b406180cb0006032403c9007097e41f404c8e13111623243ca4079a10e02647098079211e00ec44582a90d9a1d8c36286d1211a159400180c708aa4c6438394c1111d05161a78f54813301e484780031116423407080c701ee03f476f90070aca421c22a809902e605ec0bb8f551fc60d3c152908b0a1e11ac2748ffa813303dc76f908d210e115403c908f01fa401c2b280ff20fa222c07093190db21d8c04c849c82070a947f140798006423407081032112018423681451dbe01e407f80fd20fa401c8438455008e0a8c84290930c6a170c3ae875b24921d4c36881f706aa20fc2878158854703f480380ff20fa01fc445908d01c20a840cf8099254501e60a28edf211a040c844846d0006032c06480c31c260a8c80384bf20fa01e40a280ed1dbd0a8e76f8e13211a138c44588330da60a8c843435581c2031ca6080970efa223a151c7710d8a1c5401d8455298247b43d54145911603dc07c8e13200e4a5c84680030206422407c900701f641f4236888b01c2032c36186cb0d9a1de43998763028a126c2ae90932382421403586990d4e425441f8610828b03ec83e80992119040e081805980b23b7a081c0cb0006424c843888b211a038422a810320fa040407f90071c2613cc0f79095028a5944a52908b0d4a1ca431691a683df11c43f14145a10e423422a808f2126000c44580e1018e4d3c1e4908b08c211ac24a855d12c64714422850f0a4201b47f1947317ca07bc0a28f948207000c843908d08aa023c065909311160b1431a82a30846384c08180790ade46c405a847121164254b28851f269d0a8e99083ab133a171c32140799116423407090930ee218d49f54003800642348488563200e03f4080825a80074244001908900b23b7c03c900701fa384c01d908d08de222ca4080ed915e423203cc07f00c24234237888b01c2068403c845d0dbe20cc70980ff013241f203cc2a3211a11bc03c8e1301fe41f4150829d210a41dc42b875b0da2423407080c9115e530c82781f127063f5c13c835501da026a279c8330eb90a8e84a82a320fa03fc7098101200e0184445908d09e61c7c462923c8e3f4234237888b01c2182438f90869067222c46144f3a00e01fc846888b001e1b0c41942a380fe0184846846f1116038415184f30eb21dec475817f8356217a04cc6352125016607d80f704b5000e846909108de000c76f80f701f6384c83e88570eba1b1c04c4003a1224234237888b00061b4c36c86c70ec6215c83e80ff1065000e848800300b2422c1e180c300f2384c07f80fd20fa401c151829d212a41dc531844d2396530ca60904f1eaa533c0f8817e918b1d74461c6c70ee101e6846846f1116038403c86cd0ec6230a076c1771fc501e6445877080b34234237888b00f21d743ad86c70ea61b4402c907d01f603fc4198ede80b34234150829d210a41dc0768edf210e3fec98c850f0a2205cc02c8fe281db222c07b80ed1c250266b47908680f3222c84680e1092a114476f80fb013241f2001d08d212211bc44580791dbe03dc07d80f920fa02647099007211a222c070800280df4f647f1400380b61d743ac86c7001e000c0374857911602648464079a11a4244237888b01c201fc03c8f9500ba06ac3bd88c480f34234848846f1116038406580c9018601e480380fd10ae384c83e803b00de1b343b1809990de424a03cc07f211a4244237888b0192231c007805b0002384c07f907d00f2422c04c88c984f20a0413e904f270641da03cc05b1c2601e48de48c79116423407088c58eb2230e24a88af88aa421a44bd08f081e421a44ac05d1f29223e7aa834f2115222e84690930822421a444d08d2112101484948758dba066c0ce885f9fc621469ec8f94869f05cc0bb8fe3021e0d3a41ec795298609e413e904f270a41da419c7711c2520c64db81c511f5209633c8a0b26621aaa40dc6212245206642883228df319ec284420184021be22adc3db0e4e156a40bc0931942305c1b98c5c902b03ac910478fa2421e3c7d6453b8126208210dc21b1321034e0698c9c857313fc4de8817102a2064348867b0c7a2a6c29d84870571206619a8819130d20564228815066a261a40cc81513ea140494689d68573109c32294dd057216b422f89e107ae26b240bc4ff2a0e26f240ac84509fe26f440b83711029205e461864509c61284128824b05ca16b44d6945113c120565f183a0901f002449f480992a62534248895a900f26cc4fc849113b92016291964290070a7c140807f00c211b4904848f07cd2006400880311c23f12401c3ff080a3ee2400cfbf1f7a10447db47f189ca24e22a9c5732c7109ae2a987f0843f09ac10f47f5804259b23f8c009127517c604985f08fc718bc24b47d58e161bfc085815b0f9f143c11343a9875215d23d0d11508a23bfa2e7c4d11f910fb632b868f0cae47543828f890956197c32d84ff150a0eac2e782c107da189c34882450c890fb635e80672caa0c8a18bc01d062d05861f681608f17009c87f47878a660d623c1d0a709a63e5a3bac5d907bd194632884cc8ee72954213476d80120cda341c68307fe) (ReplayFast.packedGroup 6 0x240a294a704ba0594827824d03e241f483b827d0477065476f41658b3605942f541cda11a12d42639087047611341398e1308ce07349a58254839b000425a908d098e421c0e6823b089a09cc70980252126422415181f709fe0a4ca6e828e85470ef43a592490e2a1d747ec904f049a41f407a86350b850a3e147968913c90a4e56f94f316d50a3e2ed8a3884e7096407780412d1e1b1436687150ec61eac1ee83e321120eec1df908b21260234b2881ef0b36425482793510b8e1b6a0e6c273089a0732139d08d210e096425a80012c3e384c020968f0d8a1c543d583dd21120efc137d1bd2115096600083fb082642240128e12847742340e6823b09fe26c403690928477421c12c9089077a11b403083f9000211542278edf0476014c11b900702e6062c7f18081033609bc709801902164b547ca426f833603ccb4786c30d921bf438781c90ac642449478f9509b21454b35425989fe421c00084231c26424cb4786c30dfa096422a844f1dbe422c11d82370aae401c0b9818b0262143c7f191752516066c1a7425980da26c20e6d087211a12d400081cd211200948de8e132116104c020968f089e0efc12c41cda10e42341fd81cc84b3528436241cd8002263c22a8edf00a61e4411b417fa1224224268908e82ef13542688f95251e42420b5c4d51f2905662698f94829313448444145827a04e408984c882370a4c12c41178326401a088c2a7141d040e1c0825a81ff053c7ca40f989b63e5207bc4d3211d03b60a7900681c30adc24192c2815303a43818096813b1044849409b82923e5204cc47108de42542ca9090809720ec8484019a126000422680a904f2012c12694150032413c83b83d707b207ac389404ba12641f412a86350df60a3c4264019849a505482790770096166c0f5801880df0204849907d04aa18d437d849705420a743ad908520ee1bfc0f8828f2606476202cc10f027204fc0b9818b096a3b7c02bc4550b8100ee8449095107e4f7c31784c0805b00040a6801f00f6108c8448061211a11b4079909307f200c48438fe31eaa04240ba819b2122158c03c8edf005a490c842402d81023e64912907d20ee0ac4145928106c209ba001c0090279000602c80572122000c803908d0ac611bc44580e100fe03b424a875b0eb21d7c368870f005a12dc04b8001008a00ec007904f1c26093483e82c7013500b60378f550006401c01680c702e605dc081406fa11a015c8488003200e158c237888b01c205ec04e400380ae424400180cb018e032418981011dbe41f40378f5501ee1c0407c827904fa026483b8fe3034e07f4137817902124c0a07cc0f70da6031c06480cb06263b7c8469357210d03de06380c901960c4c76f80fd1066384a037c02d00ae42441398fe3034e000c06380c901960c4c76f807f01fa384c01d810120fa423402b909108de222c42782a1053a42142709076805b015c001865f0a1e149c0378173211a015c848846f0006031c08d835302d642141ab81ad20ee00b476f80f701f603e4709907d200e1eec2b1839f0e1e0732016c00300de05cc08d80c702d60d5c83b808306a642141538057212206b40168e1301fa401c0bd81591ea900b68468057212211bc445803b005901be001888b00de3b7c07f900701fa384c08881171f2a05fcb3581451fc505fe4618700828b040483e80fd1c26222c04c8788822f045c0a4411180ae42440d3817e81ff01bc76f908d00ae4244237888b01c2158c04ed08700f31154aca931880df423402b909108de000c07080f701f603e4709907d200e016c03c87c5210a0e7c15084b70e1223ac0374079a11a015c84880f9200e158c07b80e11f2a11e438686c700f1015e001888b211a038402b9007054a421c07f8e130dc2010436186c50d921bf4368870f013a3f8c08893192c5a072476f855d01f6471483e850f073e056c842810b028904460888058813b421c445805701fe384c37086c30ea20274001908d018e046c0b694d705450446843888b00ae03fc70986e10d861d4404e900700064234063817702223f8c845811b02da072e2878ffa81ff027402b90070006031c07b8edf01fe05dc0bd8fe31eaa14b40acc04f060103fe843908d01ee3b7c22a80ff20fa02740018057200e0a9444593190d9e1b6437e87630f0a42540e587c506a605647ca84291fc5072e84680f71dbe421c98c86d50e1e03fc83e800300ae401c15280e1256e421204ed0870006015c80382a511164234070817305a63f8c1aa80ff01ee41f476f804708aa4c6404e86d50db21c3c3b18785212a0e5c84283b9073e0a8443d81cb18c648c42b2846d211e108c844435585a63f8c0b990870006015c80382a5111642340708e130dc2010499d86c30d9258b476f86fd0e1e03ec0e4907d0aba0e7c8e290850a1e1f141a7c15b02163e52169c173210e42341698e1326760162169c173210e000c02b9007054a197432c888b211a038406380ff01ee41f476f804708aa4c6404c86d50dae1b6438787330ec61e1484a8397210a0e7c15081cb05a6122c46d889514190a960cf819d210a05163e28f94822305ec0a240c3908a141a02bd0870186032c06484bf20fa031c1898edf01fa384c00186590cbe222c84680e108aa0a947f1933b0f2a05e413c82811eaa413c08880570db611941dd8593293d)))) (q (q (ReplayFast.packedGroup 6 0x526845847f029102a69998526802b4234843809d211a421c98c86d30dd64cec70980251eaa010c0aa908f002a12d402b812b0152422421180470a0902a698c86d30e864924367845500fe018405483bd03ee0f7c358818b840e535202bc0251eaa041c084885e802b4c6436986eb01d2010c02b80150259055698c86d30dd603a425d930d002a015a03cc08d004a3d540218771267211342ab88050a1e01e47f140a988da02a208dc531212102a622a83fb015101e60128f5502f2042436186c50dfa1b440ad80251eaa05e400081a7034a4244842848109e20e0403c411981e24ada085c4db10a1023e0128f55037e06d40dd8f95200e3f8c0ba8478808f157484680251eaa421c023808f0332042c709968f01de1b24387811908de42442b781bb200e3f8c0ba81c88233424c8468e132d1e1b343b1855d08264a0c437844d08aa41f408d8ede8217036c0008b96811f011c843855d211a023c2b7909108de025c70984230a121e343274097ad1e0254366908b0ec61cd4941408f808e421c2ae908d004a3d54000900701e6023c04b8e1300b65a3c04a86c30d92422c387808d08fe46f406f8501053649047ca847902ea3f8c41d9091001e54343ec4097804a108c8de810b1f2a025c9ec84850059042e843908d2116113c235808501e615740128f55000201740ce872b1dbe021c5c0817308f24884385871105361d4c3b180df0872126424386052129023e8469007008e00947aa90870aba023c84881a10216384c21191bd2116113c3958113a8fe3b7a085c55d012a422c8de850101262702047c55d011e03deb308f94812f108c9944095ad1e1ae4383408f890a423480380f3004a3d548438049000201740ce8b6f02e605ec0ba8edf1fc650a406f829b1076422c04784131702384a047c08508d6113c8d44047a10e423c0128f550976424c34b806d138100ee216828e804b00ec02380251f2a4b642bb4025804a011c08984c90129018e029908e804b421c023908f004a014e20a9092804b00940858fe300c6014c0868e1280a7401c84380250076157400080410d921c3c39e8edf00a61c941a64063a10e011c012800101ee42440da908d046e04347098097011e3b7c238834d212a0da414b87270f3614fc031410d809e002409c410b8216424407bc04701ed042e023802526c245bc264835d0279010602082a8812f011c847841d0ee21b343b186c90e1e1b1436880e3004a00ec2ae849508de11c42359091212a422ca6b808d107a3f8c83e873d0132401a023d087211a025c0858001007600940238e13011e11ac137410b800200ec01280471c264224846846d011e421a04bc03b09f602560128002811f009401d855d046e5a3c35c9282808f587c27d8002804b00ec2ae800102e6011c76f8053031e062c8038fe30102066c843908d01e6072438686c72d1e384c04a908f004a096404790891f2a01841de846d02160a9204ac03b008e3b7c0c7960a808f011c8434079a0ee025483e4047808e03a4846404782e600ec2ae8001008e423c04b80252c3e423484483f908da01e204bc1731c264cec846408fac3e13ec086404789c6011c7ca808f012e384c08c810c812f3f8c01d855d082e1dc4364870f0e7a4b64803408f90a2011e271804702e600ec2ae84d509a64224848808f030a401c23c870b0da2025c226845328ee422a047c047011e05cc7f181a30216055422680970d9e1bf40ad850f239611820aacfe30076477402381730aba055404b86d30d9e1b5437a86fd0e1e48a49f78479284a25ea0aac4532afe422a061c29b01bd01ce0398e12807700ec843407581e601d201dc03b211e42340aa80c32122157c23781b1200e134c7ca810d1c265a3c16b86cd02e61d8c11b92828363030c848803b211e42340ac8155000206c408681c6818700ec84781550002030c80381b5039658f40f193c90c19072e00080c3200e06d484681c79c2609740ee40c3807607340aa80c31f2a10b4086c10d009e42e2061c0c31c26067401d908f211a0554004813d2cae05cc0878c691fc61f548d680ae8187423401d908f0aca03cc0aa968f0d921c3c23c81730005016624280b30376422c0e58554807742340e683f902aa0004149900701e6421c11d8e13004a013c844909300120ef4002813d2cae01640b9810d1fc62b4c7ca84db2122030c0e3839d0a0e1a04422803b05b20d8415840c381861f52152c0f308f201e43888edf0ec6006424a423b84760a9211bc001089a115411b8ede8477421c0b9933b04750ac60139084854b05540014293a11a0a4c84340f981f24242149c1cd07f2055400082931c260094844909300120ef4236813d02e6063c76f804708aa4c6405482a30da607dc3a1877485270554000805b01de5a3c36186f30dfa0974965813d03ba42440cc81b1035e06cc2378f951fc60d74842810b245223ac1be896b0a62057212ec173031e4cec76f41cd839a05541d9908e839b055428241778c7a2114244878d1535055612e8e13211a0734847815502ee422484393c502ca0a3eb4786cd0ec61c1c137425d82aa0004b0f4177839a05dc8474155839a055412e4273935226c42ed89aa84bb423c8469087278a10942ab908b089e269c0b2c5650abe401c8e6909082ab424c00281cd211e132452288cb0cae0554843842d0d26) (ReplayFast.packedGroup 6 0x34845886b049a41f200bc00d211602140128f55210e01241df908d01e611ac227801707f2108c7099093012a5a3ca4f855d0d861b342cd86fd0ea21d8c827805910d63f8c83e82890212066c96b929305b6099483b4017804a12141f783c5002e13340234017a6421e34285400f9166089a006c0251eaa003c803800d02aa3b7a006c02d211a003c803803b2122158c2378019211203cc226800d002e46f424a842300ea384a01dc0192112003c803800d004a3d548de883b07f2108c7f18e130f86143c8e54019801e401c016908d089a00947aa908700ae3f8c0408109033605d40378073003200ec04680010536037c0e09085054e0a8483e828b06fe09c2039c0251eaa003c80380571fc605d40cd81090102006401d802d211a1134843808d0002529c1b0806f0536037c0e09085055e0a9c8d1909480df0fec23683bd00c203cc024877b0dbe4a8c91186e70e7e492409583df031607da02bc18d0002006429194d710f2007c1af80a480334234007900701e600947aa9091003206842b181c902ea042c7f1403b805a4234007900701e600947aa8481087e424400c81a10ac607240b981751fc6136ca9f8f94805b003c8039087004a3d54000908d01e600b406d846908fe120424190892122006484a83fb0342158c0e4817302ea45ec0538fe31c26007cb4790b500ea05b4361923d0a1e07943038544805b00b4846800f200e00340128f55002e00ec8448557237a51dc28784231fc61f0c709403b8076384c8bd836d1d6d00ee8469087005a14bc0079007004a3d54217968f0d861bf401d855d01663f8c084819b02ea46440ad403ba11a421cb4786c90e1e11b4030802d001e401c079808d004a3d54000808f01be0a6c01d8fe30a46111a01dc081033605d440a402d801e401c84680f3004a3d54848846f0342158c00c81c902e605d48bd8fe31c2600b40859088805b423404b90868033421c006870d0d8e5a3c7098019037a422200cd0870e1a1b1cb478e132122003c803800d004a042c26d802d1f29005e84383f907f646f4844400fa10e0234000908d001e384c02d80ef2d1e1b0c37e80170032422423f83c32126053c7ca803b01be02ec3908199036642447f19265210a11bc475837d02ba012e287844a80770234846800f0032422423f814f1f2a421c709968f0d8e03648468e1301de016c0008103210a06a412d809909de22e483b401981fe11b40069087001e384cb4786c701de016c00084db212215bc05980bb1fc60a6c04081a30dbd005e0128f55020a041c04d400f801e3b7c843800d011a0004026807b07f2108c844909300c20ef423680170546015c1f5883f09060144842801920fa03d431a82a12c1209e4a3d87191fc605cc0d2806e8033023400080e10b2a03e200bc00d0002003c76f804d00f6108c844846d210e0ef403083f9004a3d54226874f1fc602040848019034e068c07b9090801f00947aa8079001a4d8c7ca80b1212206ac0128f5500ba01fc84380490002423407484db08de422423f91bd0e420fe4211829b245601ca006d087002e05cc0068fe3001e42440d380251eaa042484784d31f2a423416780ec802f00ec0258edf002e003c848800d1fc6423c0128f55099e4234843840f0abe12ec05184f909a61a040238f9502c21dac0ba90068147157c237840f009a0004053844d004a3d5408487650ece1ba43ae930d09a612540ba8f9501ea401c8db907c8077003c0bf4017801e00ec848400f801e00947aa904f211e421c25d84cf212616b434b859b00da34ba007c0c300963b7c00780a3004a3d540068fe30002493c00b817525a2401a00bd07d00963b7c061908d212618d400780a3004a3d5484790870976133c3228a76801f00947aa908f00963b7c061908709760124846840f099e11340068fe30212000408a80a502e64c3400786e70dde1bc437690070e461bf439987470d9202ec1f183dd2d1e0a6c2c980171c2604bc126874920fa41dc84980f5254e18d41d182d4825f00940258edf0186133c84380011eaa00347f18109089a423408a80a502e6423c9868049081e12ec378874707c6413c2cd9092822b00947aa908f09760124207804d00aa384c827968f0d8a1c5437483e3025e082448c40c38186008c81740c3a10e12040128f55001a3f8c084804b1dbe423c00080a702e64c3437386fd001e401c22381f50a1e056c0d1809a801f00947aa908f001a3f8c084819b059e4232006d08f001a42440078f9509aa20ec844400f801a424408a928a801b42340258edf211e05640b58187200e134c7ca81b7210e03cc2af81a103921c343758709011a10bc0128f5500024c34005800d0292030c007416b82b2423c0128f55210e133c25d88fa82b3012c76f908d0076423c2af846f004a3d540b9917b089a421c25d840f02b212543ae8767012613e20acd08d211e05cc01d80f3200e06c40ac404b804a3d540258155200d012e0128f55009601e67f181790029012e025803b2122423c03c9089002a05cc3d8816a80f3012c01d90911c2601e441d8fe280f30f0c0128f5502f207b403c404b837e423c0128f55002a05cc0bc8fe303623e54269804a837f422484780251eaa00540b981791fc605ac0d8c7b10ae21daa0c7c0251eaa05560bd80148077423c709908d0abe421c268803b2111)) (q (ReplayFast.packedGroup 6 0xd7c04c821329a602741e4845e813b583c04c82232c2614cc0a38169013902661af80990b4e2e2432d865d0caa162ca699613064205a4ac4809d8a560d6421f80a28133117c04c835d087e00a4291809d014f00a4046865906b2028e0e08ae2813b02641ae80290a460d6c1b08441087e0234217835f013a563c57181c106b21e1c32285490c7a024c2338acd2772028c40585ff0a0e0ae42fb92130c8e260c4aa954b13cd028e32e8a8507de091440c8691133d02761ae8029087e023454d809b8aa22b8a04cc35f08be534c0ff81fd01320f2404d863d0d4a198204dc35f08be02641e4852f29a610fc12f863d153617fca0c80930cc619ec34e817c81330d7401440978b4a50c41fe40958cde14e425084e52b0247b4541869d0d42067c0798471055e1ebc26f408f936a54544e3407990422c3203ac4111b6101cea3f961f032d01be04482c1091208f406f81fb03f219843528c5880c7018c4a0405b80b624aa031c6451256024c4a1805b05da563c422825100c21aec449893080c324e4020c92f00820d842a9405d86c2010202dc63d0f3e016c4a2861915c61af4b0d405b8cee191431e85ff2a960bb4497405389c6014a026c379125501261ce8935009224fca768930809324bc96f95c30091010649780411259011e505852f289a24ec0238931126a139c00d804c808f570c49c89350fe2011c2b440598126250a02bc645049a1694a6e83c70ee5014e49c80532a3a250a029c0491272251498a8b0f024e17fc026c63d1281012649c9639008f010449683610ae5010649c89350082545c4a280472c710106a6d8040808f15cc1b6890d127e52f4495404187c2250a01fc035004608a201dcb8d04d500b62c1860b068100969ec96610151006617480158a8e0cfc16186ac801727b43f7800a801b003400a4017a16246342dd9170802742cc2db9172801b58dc3bb400ba52243fa000d087002e0fe40128f55002a384c01e84c5004a3d54009908f09760054709800d21160efc00b803d07f2424c01f904f0016401c00087150dd20f7422684531dbe569c0b9818700764c32009c01707f200947aa80151c2600f4009800b200e0034845808500024234849908701de5a3c04a844f000a0efca4f86c30d9a166c3a88763209e3fec43581ef0a1e41f484a828925ba121c0289091210a14dc0884017a11a00348459087077e00947aa80151c2600f4209968f012a1b0c362855d0ea200b408d8ffa802b0054847908d0026003484580251eaa421c02483bf081e113c25d83dd0eaa1d142878741212601b427c855d02c900568468013001a108ca3f908710a6118404e898e8027002c803814f2112002c80380011f2a136c26a9091211e4b2c0b98117002a3b7a005d087031e3b7c005908d0ac6003484584750342113c04a8e13013a03cc24a875f0e1e07240b98b8080170034845800b08d64232005d087002e423c0298013212a0064842819f002e423c848800d211602140128f550002002c709803d01d60aa402386c9054e1c3c393808f0aca4232005c0251eaa4244009909500020064842804100160134153872703763f8c0ba8109033e005c847908d059e421a005c017211e003484580251eaa01740058f95211a421c25d844f00ad01368488013212a122400c9085033e005c847800d211602140128f5500021b8c399818f1dbe021c026805902e605d40528fe304f206ec06f82b725a641f202cc19f001a422c042877b0e1231a4846404780b648ac1544013a10e005c847800d211600947aa84bb002601740058f95008e015c227908c80af003484583bf004a3d5402483dd0e7e1d143a886ed086e04b4287817302ea54fc7f14047802e018a009c017211e014c00b908f00324214009804181e64232009c00d211602140cf82af0082384c1df80251eaa12ec02486df0dba4dc43758743249a1c241ee844d08a63b7c026917b1d6e05cc13c8119261a41f4009941504da41da020c05b082e03ac9158040807704247f14019802e423c84680012122063c76f808705b2425444b80f300324224006908b0782424c31793df24921d743dc40198002021c16c909503820034845848501be0f6c15a907720fa18cc21e9086802f0064848801711110066848800d2116005c844847307820064843805700761d6c02383eb00c2021484680f30e5221d431685af0536182484a84890c49015e8438019001a422c00b908908e600947aa855d211a03cc2278095092a384c3ad86d12982044a023c019001a422c00b9089078211cc3a592490eba00ec2ae908d01e6113c24a403b804a3d54024800d21164234016c7150ea6113c7fd83df0a1e164c0338226803300640128f55210e01241fc800d2116005c84483c108e61574280908d01e6113c24a875d24921d0c84981f707be16bc2c9845f04e5006600b9087001a422c846844f01e60fe48449093084e00647f181bb005a170c3ae875b24921d4c0fb8ffb107e143c9d5402d800a000431a862f20fa1ecc84a4019800a0034845908d089e03cc0128f5500920f042398061010a00040848175002a3b7c016886b03de006483e9095209e0adc16c8885210a1cfc91286b120ee079c1458270805b05d40cd8109089e01241e08061010a1d743ad92490dd61d0c35b86ff03ee04ac1ef82fb0b02056c25295508033) (q (ReplayFast.packedGroup 6 0x347908619058617e41c080fd061d014600480e10a8e0cfc32b85252c9a59449ec83370f1d00ee00680ff0c890036058800d0076151c35686570a4a594408085470d5e1ab432b8525090603d414d80e12c9a06bc04980bf27b210bc2ff94e30012143c0ed8105066e058c02f90fd1052014440b405f8002017c58886990aba01947d38ead1f4211bc03f81ad0181019626d965b12b201469098c0e807700342a386ad0cae59349ec85252ca2538c00480b101c2075407e8337016e52a429d8064801b04042a3800d0192032c07e831d01ed00360d980e11e42151c00680510586120c0848390801b06cc058810102060afc1c6854701c2282c004833704b6151c505800901c20cdc19f86572c9a4f64292965104aa00342f6820313da00ec92a80708207151c19f86572c9a0384790810301bd0406070810101fe50140d9836103b50426a6681da81ff04042a386ad0d5e195c15b8525090603d2058c00b01c2151c05885290a4a06bc32b832b002a0cfc0b188548163151c0588a0b01c21abc19f86572c9a024c4f6965100120cdc08180ff01fa1c8415f800c820b061c2cb40ffa77203fa081c0dd1136058c43b40ff8a8e02c450585712ca2109c28440b18016120c058862481ef0024070830e81eb3c842a3872100a22964b2640b18192005432b964d0a8e588c070865501b217fc21780b102c6076a058c09313da00242d48203119e02c2070cf210a8e0d6c1b280e12c2e075c0e8838b03b2050435686572c9a58cc00f8033014a119c22240e1ac2e140c06d80cb01ba151c1ad81d70282120c23f8d07024a15c420586af0cae1a6c9ec83ad075e00c400f85cd01c246fc31140e1884e17b4006806d80da27b2046d045207e10046fe406180c240ec27f962913e613fcb14800901c217ac27d89db01ea13fcb14800901c22794046806108be167c217805d04c64dda07ac04714ea0bfa070c05700c102361b684ff2c5200243ed85fd008e17ac92a836112e902261b2898a80c70d6c4c54061ac5213fc27d89db13ee138c03089cf094a14c409386f713610186b1484ff2772047c4ae80092876011a02ec0550ccd016602c836100b725bca4a894680b3240ca4a88f280a70024023404d86ce138c26780498992051432d9470808f010400d809323f6250a020c05900821aec020801b125e518c280805d01c101060208931008e24ec00d867900c60134a3191d5012e0122026c053127a24d402680411262006c497806328c6138c02d806106da0e9c48640619262011c49d94f306dd016e020801b0cf2018c1af85d11219014e49880470111013649880471276006c020804d00c5011e00d804100c6179c03040418036014c49d80931286518c8fd8047127224ac499892f127e01042be84ff1262154c1e9836d06c2168448680d51259014e046801b00a62504ac7893d00b63dec4a1408d80b601b44a1405b8f3e006c0298941001624e4499893f0082583ca2989370cd247ec81d814703ea3152029c01b0c5a024c4a1867900a61aec8ea8f89126208843f393cf1279014e49980931286016c00d8845066a24bc029946280b7006ca31867909fa2adc49a8d591261006e4a2808d1262016c4a0801b1272124c6428a8281db19ec8ea401b8036016402d894101da2512046c0590036016c4a0894501fe03d2026c5e101ed006e4a2805b128219bc00d8943011a2244342401b928a016c4a0804d01fe24c4081893b126a139c00d4103928a013407f89311f1224f41f4805b128217844a286070b6218848bf40ffab86544c49e852f00b62504a4e894480b72514026809300b6250a07cc50127910106020804d1289010649c91fb0081013649c928d009903de7c4893c809b024c4a1893912820134a0181f31279013649c892f009a49a207ac09312861a6498a949d25be24f2023d1fb008d03b627e80f50cde5714a4d40618126250c8fd80610126250c07684e30a0213f4498864d126903b60498943125e574c165890d06be24b407689452bc203d696d893c81db024ca31894280c3024c4a186790d1e24e404989430cf2138c03084ff0ace24c2030c05d0126250c024893109fe0182024c93911e224bc27194ea808f03b449e892f0f3a01240238613128103b607a8931162603b207acf1f126503b6a56894281c3154c49c408d8bbe179449e80899f1224ea005c08d0112002cb0b40c3818611d423e916a8187459c23b917c8177086c1f4837681670c644f940b1812624fc92a8c5c811302240058574814f49544ba4089811219140bb824b0b59022632282ef0c7a14bc044854d014d022e049808a811b002c2ba80898c7a291c2448f890c55015e7c480570b59002e05886450b5a08fc176824b011218f4523856f0152024c0468361039e0ba416e93ed090e1854005408d8c8a40ec17680090112040431e8a4706de226c390805123b61692044c0b10c8a15bc2d694311096092c002808d010e022488f911b222a3fbc3d08511113102c605485ad0ae2186c3228087011a0014a18824b012622843d0911a815316942d6865519261a42053c5f92862024c47288a1257e22fa051c9b12cca242204ec0fb04ad026641f88d280ab028c22f83c901320d7c1ae809d007e0acc21f80a9014e119402a8466815307c4a6940a386ba00a422f409d813a212cac48146813b) (ReplayFast.packedGroup 6 0x25dc02b860b12e1015e024896b006e2c3c4bb40498422012428093c912c208440248501006e25dc2b88843128d01264b8805900920d9c4b08101006e25dc00589730c0600a489e40498012012402b8967018223d421d93be80b325c4024805712ce0304014943512d9015e10884fd2789012602b8009008e00a41088065011e13f402c80490429023e03288f50012011c4b48971018200dc4bb802912ce10eca1a84a312da002c4b986032a1618dc20784c280cb25a44b880c1006e25dc014806512ce50d44b6800b151e25ca032c057042213f4032405992da143402c4065899e0654233405984220194047897280af03044b2803712ee00a44b8805712da002c4b986032c7d015e0148b5a806f00dc4b582110cf2015c4b9805923aa259a02cc03712d6084433c8ab70182002c4b68029286a25c202bc057018201644b3951512da3e244b784a712e1016602b803712d6000c4b48211005213f40048571094a011c297805912ca03b44b6850d011d03b627e8a4480b325a48d2897080af00dc4b58b13042100de01b88f50422015c1d2896080af47ec108403792e2015c01b896e80af016407f403781da00dc4b484a502e60dac08440378b0616bc10886790f5219cc02b8037006a00cc257805912da18e419082f502061aec2f195430799040e95e896680af015c076405986da2444014946906d6011a02bc1730aba00a4372896700ae259402c81d312e5016625085af0206016402341059a0e111201bc55d006e1afc076c0ed02030db448840ed801225b4014805ba8d2011a01bc5af042219e43d4803703ea0db4488805712da164438e805b060a011a02dc02928d1015e108836d122200a41b3896100ae46144b9405780ae025c936402984221ea402d800901da25b435d80c1020225bc2f0897300162e2435f896b2c1e00dc4418969207604144bb91fb005207d41b7410580b60844076896d0d760304080896f0bc225cc4a38971001625ac33a85390b91040607680ff9f1225b2076c009008e016c10887a701da25cc2f385d9018225bc0309403128e518c4b0805f12ed03b602d8211020203042ee896f0cf603b4a01894712d619dc07f81050c2651841c48456820b25dc01386a08203084402d8009008e0184a318697128e25dc19a80272ade25a45a693ba80b70024023810b12d625c44b384a10422040406095c300b504060828973020225b42f08f8912dd042e4b3810112da128402384e52a1604260238971128e349c02c410592ce1284080896d12e2002c4b584e50012011ca858f8900b1040e005896b042219e4198896106d60e9447a410192e2259c00480472b22251a07fc52f0a7251844bb40f78c8a46bc2808251085903d6030850a81c3167c02e845e811f038407a836506be0e4c1af800306da19e41b880c10bce164ca3191d509c6023c32689670b4623ea07ac0e101ea21141b2835f0182179c3c540f581c20d941af844d0182179c186836d01ea03dc0138e5b07363c0c1488295052e433c87290672cfa1b0c39193e101fe03b409e8f710bea19bc9e340ff8bae101a07bc0c10bce03d41af830d0cf2553c396832281eb0d7c1b2844d018251fc12782512ca609243ab80f5004e000c08e91e081eb419c89b90e51e063ed484e83e703320674416903281c30304032892501c22464a76892281c30304032892501da248448782f70ce615ec2f383cb1252000cabc891a80cb030481d80f5124203342ee83e9221e0cd403289290cf20384a3140659226243c339837900c903d681d80c10cf64b6c070d1d509c6158448c40c19336252c00480472b4a16b4060836500ce26844bc80e1133a47444a540e180ce26844bc80c10f0229a44a540c1932e002402389150412555a05fd46b07f2033a02fc379068e0e8c166805e811b1a0c04640b7835e041202ec05d149902c60018822813f50c4112409bab3a53d2038c84706290196420863c80bf0bdcaa694932552474c23e81a129310146422881a805319e435a805523f653cc571809b17121afc1b7815f11d1006610482cb050e0c540bd8e6e802b3e0c2098f768007151c07080030cfa0cec00c801522e90066049801906be000c33e80e102650066032805f089a00a402880190012000c335861f0a8e1efc1f88f210aba01c43b080df2c2e0c4c07e88210a123db46d68f6b07f21f5cb48407180520024070836e80cb006400480e1066d017e00183f10a8e027c19d867d01c200560dc801480a3000c1da800300a2161c004867d076e235409e40518a8e533c00480030cd600a41db8139027a013c254839480530ed4001401980061efc07085470cd6140479083f10c3e00a406f96170cfa006407e83b7075604ccac481470646019a01dc011043e51ac2f385bc80531af452e40038006585a00ac34b065500360068a99151900362ee85e11521000e7908547001a000c0ea81852c9a14a432b8015024a0062001c547001a533c070800302421efc32b869a8007003400487370a8e00a432b85252ca200340018009299e04340708337027a13ec2198093133d00a6006800901c2005419f889b027a1dfc31240038f96000a006cf210a8e0034014952b29c60e04322402981c200340498547001227b401d81b300be0cfc02886570a4a00a4b288391057e0cdcb1b800080bf00ec0d9800901c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce34c864500f102b60dc81bb29c502ae33c86a2814f239c2598276814747ec4e84079939a01e44da80190bce50d44e54079803227344e880791fce271203cc79d13a1006603c80191399019e10484b88033274404980a300ce029c32282ed0031029e33c91f70d1e138c05389c7134a560c4da40a7908a18f4322861308be594412884268147513c4c98b610032002402389cb001647dc08a89c9136a128433985831d5e254200cc019191501e64e880790113024c02e407980f219e48fc897f0012011ca3184e30012022401b895124d60dcc04d93fb06da246a044c08906c2026e41388fc811347b44da4079ab0e0302031c27d0502415202ec111009a029c02689db00c60bfa02ac5dd01810136004805500c6026c07a80b30112249c051804d104204f405580790192032c05680fb088e00847b08f4f04e209ec7ad404d80ba002c4fb809b00c6022405180f5016626c4026832f0182123c22c404d8032262c02e800901ea018c026809b0892022405180b300aa59ec0628f1300c20304a5989ed07e6094a02ec00900c6026c07a84490112028c05989b100aa27942f5845b1db659ec02e408980320222088c09b1212002402389c12a12257207ac00901ea27dc0058111207617aa088c0f513ee002c4f280090136018c4d889f3263e270425483e511b212c4295811300c256ec06040f58032262c1b2800313f627cc301806301360024051811102a203d41a4866f00f2171434e41118136018c05189090012011c9c681810fba270207ac00313f627cc301866f2b6e1a7204dc01906ce262a031c01913160d9c004804700c650ec4ae4085801249ac02340638032262c0048047023e208410a89e500c600a4a2a8365124d018e00c806280bb0f4c197899e80ab00240428046803301544e789f3003227942be8009008e1294abd895c803353cc00c89f713e60154004839d013626c405980f5022224240518459022e002c02e813703be3b445c480ac822f249c00489e50bd6229a088c36101eb015404d80b313e60024023802904c603d492a94c713ca080ca5989ec813727cc4938009008e026c1b0802905f208bca0d409b8012011c00c89f7022e2794484809b13820384736811f0221045e4f980190b1227da07ac9270012011c04fd455005100664f98009008e027c4f2811701ea249c2f582cb00320a0c0958908822f027c4f2862d13e601544e789b10166484c2ff81430c0227b4b3f945e81eb27cc04f89e50afa01544e78009008e0d7c014836d1212054c9c384a50a3617cc397409f801203d408b809f02220d7c07a409f86da047c04f8820822f03d44f9805501663aac08b40f593e603d40148263228e257207ac92705960024023959d062a39bc143817b06c22422042c2030249015602a89fb01ea049c4e080850422002402383610686242207ac05501ea27ea095c3610421021604289e50012011cace9254824f000c057408580aa27ec04280f58006029e07a93c4810b164c0048047010a0d84053836d0bd50216004805513f6000c1ce876d0109015602a89f713e647444ae4117ac4227b202ac117042200241ce80551362049c00589db2076249c1b08909014604dc5a4818302a2208425495b50a55049e08b8211024e0d7c493412793ca00240238209024b4aa44ae411786ea0864004804706da1a1c4844085827a077c09b811681070f3c09e4081996e3344678945319b501fe20d80c080bb550c02e402d812604cc01680810f3100b60168085027100b603f802d01064e3c3d194b5024900b6004802d008102169bd87c081030204004835f024e00da040c7df02561f043ec812f010202140418145275217ec0a087cd00164b6c45d84fd26ea22aa0a2c081010a147445b41418102021404193810bf622c43e693750cf64754452412b825e04ac040808502821ff428c87f2828304bc040808502822304252851a82834dec097802d0102021428c887c825f04bc1af8028827304ac3c9412f825604bc00494cb0fc904be09781390282532c1b488388283000c3e04139a6f604ce01687ac825f00b4040808306be04bc1af802d026602040418139276e0da440f413986d22072099c35f010a020ca65813326ee21a2099c35f0266532c438802d10c204e4005937b12d504ce0428083275204ca09cc12b005a020404187eb276e1fb2099c02d06be0204041812f90da4edc440412d80063472095c009008e0d84a6587a6824b1f1c00587d2805b04941ad802c824f532c023402d80121e9c01680850106532c415893e805b0d943ef808101063e243e69387127e00b43ff4125801247ec41a835b299621ca08ec76d03be40ac08dc093026d046692a8046822f208479b41158b0e0b22089d36109910446023926b005104361f983f5006a2eb2085c2d107dd04261c0868a8207494c26641018bf2037c35582b50c8103fe15b867e81df1af4b2a40e991de244c0e2891c81c7038c07780e91b19038e6fd80e31da503b6418897c816f5a642d0408f811e29ac31685390cde1a64350869d06ea180c0a19403130d023e0f985390cde1a7430189e880cb124c060405980122dc202bc29d03d64fda024c0b7030e226a014c05912da00a4004804700922444a348970809300dc108805728062584013804912d6478c1b688f480b33e2402bc96f006e) (ReplayFast.packedGroup 6 0xd607f809d0a9a152c06f80fb0006518c2b78501018213f403a867900120c8c990931d00660f1caa380ab032e21148fc8b37049616a402d4003813a152c2a694630a020c5c00180ff1179000e00194630a022114127831728fe029c04e856f018213f403a867900124c848de931d296647e41248b37006a00cc1e395470156085c0cb82710076045a001d4630a022114127947f014e030427e8075016203cc001889f024243c483a8f15025a1c5c12481e9216104b60538453025a460a090c0a728c601d428080c1122e0ffc0968c14800703cca318501018251fc422824f0162029c04e852f00ea000c00c915b229a245c09083e9257e2c74a598b148243179c2ee89250c86184c95f8b1c81e7518c27e80750a020304a3f8845049e02c404e856f017e029c090814301e6245c2028f0708a204b48a540f3908a093ca3f80c11e1641bc8a880f3108a092462d90a11002067440141218822227c1fd8f1120e643bc22a871703d2092485540b1824202c420883fb1e2241cc14090ee8163050c05884051e160a048374121824204ac1ff90e920da0a04784412ba1e241d41408f1482433c3c876828120e102fe05f904320960ffc81c40bf817e40fc2029034817f10441fd9044814f518c28080c108be119c8de947f0645016e09e80c1002a51ac2de87d124e2179c02d409d80ea282cb11809d014e50c42d684670aea04ac2df40a7813a518c33c85010182029c1918f890c2d029e03a809d0d7e588c13888450cf247e405494630d5a0dc428080c109fa000c00c800928fe094412794b30b5215e405f8011008e029ca80895a814f4fec2f08984813b19e48fc94632c4619e43568501108a02743d294610fce0ccc18b863b0295027633c809d0aea0d84090409da8c6282c28080c100ea19e400480a70e320c8c30b8a7b0b96008c01f809d0149029ea3184fd001204f44228a0b0bfe588c33c86ad0a02030403a80030032054c8de8a7b028a118401a8033007e0e3c138816d014e052400a82510075054e42286790d5a0ccc0a5d25b0ae90526004813d022f1f443e48116828b121c39640bf9232356448b40b1a0d60a0478340ab800619e405680b106c205b203ac07528c502466f285111cc101d60488075049e2112053d46b017e16f493885e724262b948b040758a02029c3f383f100e9029e28080f08123024417094630122029c33c854b022615d41d4836d1135029e28080c1014e00bc18b83ef0645029e07f867901be0424b0d400d801a0302048c0030cf2024414c8145015615c4b1184fd014d02ae001854d01550516a318091053213f406480030cf2029e1af80a6828743ac20290e6828319e409b83ab06a2095c8cf91e08123518c280947f0182024419183f10fcd0246060947f064601d61af8136802b005404880751b6d005600a8dba827351ac2de80bf24e2179c46b41378cf2002439641198d760222088c485001d035e90f814b095a133205bc0d708c900de08c8028803300dc00c897e811f10cc060401986ce006201bc03700a501e62f080c0806f01e404789d112a2272c48d8019297a0d8401b408f80f2246c047820925522542047c9cb0112271c4a880a923a2273203cc36d003101761b08028809b082405b4019812600640268079138e1ef447e8009011e26d4413947911fa002400c8093009a1ef403c89c7011e209c02e804129fa4ef2047c4fd0992221c26784ad0fea192a03cc05d001201044a894b500f2273481d891a80f3002402e804112fe25440498019009a01e404740a387aa0302047c13113a1006600c80890152023c03c89c6811f25444e8808f2aee524a04dc137012d00664e68019011f01744bf4019938a028c004809b143a2cec0e2808f0032124c09c409b8146271447e8111013504e6275856c8223071409895ff1751028e4e288fd0222028c02e897f038a478c1b8837913a200644e694e3092615aa088c8fd00ba2eec5fa8bf908620d7c56240a380ba23f40498bfb1916351c6a881c50fd2026e00c84eb29d50176049805d2792026c27e89b509424f2427180532a1623f204dc0a3138a1a6411393c90136141404d853901820024a01833513920fa4318910c81374f2427f850107f2006434c82270012026c09e8335138a14e47b6406d8b6e01b2075c0eb022104de336857b1d5e318409ac4d7292504cea01808882634b8c016412f801224fc9378009127e50ec4ac412b8c7615d4241819308c5049e33c8088815f049c057937e824f19e402e40af8cf202ba092d1fb0111045e5608aad15e25424502401787ee0cca009c013002d044e5c786ac82031344674408b81160e62078c3230181004e00985b50b664292070c1bb04cd025eaa6949308fa0de417b83a107464aa48e980f1034202ca045c8d109d902067a1810080bf19145b0960f00be3e242d688b529b9017e02f960f1e8611148fa800b01160204254852b273e142c089408b8c7a184c8fa8361012e04d4098808b14ad025e9dc808180be002c7a191f52c1e0fbc04b8093010210cc12685ac812f513c8fa876c80bf513c004809701c20dba016c02d00bd02560168094822b00b450f4111805a4a4a059c02d293102ae2a5855a80d71cec03540798d3200641fc8079016602ac3f386790d3202cc00c869104a20c8a055c78d048a02aa07ac24b0d21)) (q (ReplayFast.packedGroup 6 0xd9c9e484e30012040c0bf837723d905fe0f9817e830305fc081800b026605e44db89bb03e6270a0bfd44f020626fc00583670012040c2de93cd13b105f6193831b01ea21247974179908a02220bbc8cd13e905d62509532819b02243c680cd221d05560aa89e300aa27aa0aac0e30b55054e0188543048504ee4818907121607cc47f410381120d9c9e484ff06c60cd4a0191f9108a195c32a83650206054c1dc835b0b4a133490284dd0fea04ea0a9c08923f2195c9e484ff05d6017c044836523f2195432b9403066a0d9c1b184cd0b4a1fd426e8242820702248fc8657066a500c1b393c909fe18fc8e183f50206023a087d06f20ea030483940f9a37a0fbc048803302a502460878155012205cc07980f91bd505ce8a985111fed024608e80fb012105560aa811d01f6399a0aace7f01e64562087c155175e048c08740938126033a0b8c90f041225520b6c35f06c203a20b4c16921e505ae4ea853913dd05a609190f882cf150429889dc82cb06140ef41138656044c97b935282c71a5c044416182a2497a0afc7cf2231057606c91e882b71284337865282b3139405180e30b39044e9a981130f9d054e0d79666821f3ff48c58511230503e673b85111cfd03460879666806b00d48f6400b80160222036c06d06f5002e1b380f90c7e0cd4004800b027a01467b78f6501f63daa005c15306ce00245c8805100160b9ca358047296a1f42028c3670012054c29d800328060ddc19a815901a216f403c805082b300241b3815301f214ea0aace87084237ba0a9c63f01110236a71954f011a03649a9414b9cb2046c89a41498a26038c4094145801203fa0a1c0c3099505064aa805512ad04fe28486f90d2104b6061809c81830fec0604125880a0302091c4130181047620f80c0823710340604105882e0302080c409018103ee20880c081eb0ffc06040f388320302077c3e90181038e2f380c081c3143c0b840198a520062067c52b003102fe0b38018816b154400c40b18a9e0062050c1690031024e0b18018811b00144464087800603ba041c005063901be0dd806e8103001454e406d8b26033a031c12d00c63b9c13d8ef080c7018c13f405fac3e1332020c05f00da01047e0406d8b66173a02fc1011f82134c8bc40418f06134c2da9176802f43847f6851121c5001600b8004805f0234060401d884a0b7c0604017a076049c322801704a2009200bc11706c23d0c322835b005e0bbc02f83092b1e028400e8087014a051c0118016805f0784084401d803a00963488088803b0d6c3b6805f061208c4322824b0cba1e5c177835b1e860c1ca69958f0cbe02fc17a836106660074b4680b0803b0ccc08b863d2b1e18b4353932107f213fc1fb9651003a00bc23085f901c215440978025008203a2012c3332ca21184004869901c6009455d86cb0ed2020403685ef064e02d419e408186ee17c47a24041801226bc289806d008210d2036c019050a233404940418412010202fc05f2b1e191404486910d660944199405f80da534c08b836100be1914177808301620204070835880db1afc322811706c2563c17686b30666091c1288691023604740ef800100da408a06fc061085502c635486ad071e17e2050c42d00fd024e5168a351a1a28ba041c0090152017c04980fb01be54240794073ac3e133428240259be236fc6f98dd7070a37d2002c025011219e4347958f000a045c2828773011219e4004860f084d0096044867910221a42002c125000a022433c8117004a1edc35e887f0655009604486790d22563c044867923ee0304002801901520094a71852f00b6138c81d84a5005201cc8f589de80e7002402391eb28aa248202dd463011100960448125262e563c33c91f70fce03040028117004a094418b824f28fe01ec010801f00460aec1078be700e6016a012c0892b1e19e48fb87e701520cca00ed58f0012551c3b940058012045c81d80890cf200948fb8005014207d400380b101e9001e00e8123027e578a002c089004a19e48fb80a1020a00240418141010e0014a168f7f0f6a001c2298f76828302c4044867901eb1ad457140b18112028408280ad0aa214a2012c0890cf21a3c044867920761ad407a802523c2227432182ab27d90096ac780890cf204e425480bf014204149cf86a701ea1ad478b80a90a560bc41b38173004a40ec05b87e7022e192405840bfa3fa0c7a058c0c104ae3adcb2a80b11002228c05f891f02820c940a185dd1241050e8418ee1247641420a0cac11e3e2b2a09cc1170a0903d6044811701e9041633c80090806041207ac3450a09028681d8139011219e435a80090c8a211407a83b128622b8c1b78245045602841004139811219e481d8302825b415476c827d20b904863c68088822f000c04440af891a0302040c38f015e020207fc09b008d024e049883681f7024c42e40f381261fea06fc09311590356aef8018818712a400c40aba7720062053c6510cc10276292801880eb45d400c405b816203a405f403f87a2030201dd18108e6030a01ac4e70181005606a92548007518c28080c100060c8ca31809d0a024c741e385a50cf201d4a31850109fa02740538003006a4c842a5931d0012551c8fc802f166e04dc0608015237a00fc12b8141105e0d8409c403580060274a31850101820c8c01a802f2639) (q (ReplayFast.packedGroup 6 0xd7c1b080a5007d00060008099017a44047218f6321ea408423d82ad007a03aa01fc01b2482036c0a68033004a06ec1fb81f901b218a4018823d029e4b549ec857f0132240a01bc01b001200dc920814d01b2081c01880250caa06ec11e82550b4a150a01bc36d0242058c00d965300c200240e38179029a00c492080db01b2108c11e8629013201641bb93cd0085006e00d805100ca00fc090816300c2080c0548179001200dc023813b062a04a4001403780ca080c0048361006d00fe090803f011e0144032821d015204341fa818304b500fe0b1801b0a0a0144054947f08ce00fa032c5ad00a3006c035812100ca02ec02889528177033405d8145251a068a066c0cd027e040c05d413f834a4aec4ec41038012011c34c85d90c0e04c489181a302ba04fa066c009008e025c0cb406b80d60194090801b020603344ad895703e6254a081c197034a07cc0d140cd80d6058c030812102aa019434c8379292643fc297854103660d2c03a406b80ca006c0358955017706a495d89d280d7058c03080650d32048400d806b028201540cb816b292501ae05d816300c20194090801b00d6275407780cc80d740ac0b180610d3204fc990806b0206443c87f822306c2089209fc539223d040e0b18061264203bc88740bb82c6018400d812103ba0fd405d816300c2494c04740bb804a195c266406582f20192055c0c90425019600d810313ba02ec07789e700aa03344fc80650155040e004804702c601840bc80bb1386279c0ba895e817705e409089ee80a302544a7402d80a2124440381ab008e00b44044051808e27e440480970349010e00480470d12068c4a9813113b100fe0b18061044202aa00dc13f045e058c0e381170036193c1fa8b7d02d2390a00dc163031600241158051022e17d411781c70aba00fc021801b0176391487a803d03be087c811880d0252040a021c0510456058c0c581c7001202ec7d1403f82c6062c004822b00a208bc0e380bb0456058c0c581c7022e15747d1947f21ea3be40ef8043043e440c811817b033a23ec01f853480a300240b1818b045604f40e38050845f00240b1818b045604f40e3811700a217d45c8837903fa011a115c361045504fe0b1818b038e04fa115c0ab022e06cc0b181c7004e43cc07d90fe80b306dc5f58d3700b204c469a415d82ba4f0a020c1b3008108a606d9666817307bc06d80828083034c05e8041216d02be05c80af00ca299a113c1bb047107b6242865f075507960f280a303d905ce242816d87ee12ac264414982e64562005c00b02d9044e0058112811b002c0a44089811a022209bc1370111089600582688447002c4d740a981520222056c0ad0111087e005932c80d7002c035421b8016329a043c00b010e022207bc0f701110126005804881d3002c07442198112002c1f642178016209404440838106022210ac6bd0111084e00582bc8423002c194420f80160e24044420d8016578a103c00b13f9081600582048403002c17941ff8fce02220fec00b0cc907ee005851283f3316c04441f78016226a0fac00b102507c6005838283df002c19541ed80161fe205ec00b0179009e005802683cf002c3fb41e580160e1a0f1d1d50111078600594c483bf002cae741dd80161c120edd5c10111076655b808883af553c04441d59a0e02220e9ca0b01110746a898088839b4ef404441cba5be02220e4d1e10111071e2808088837f1a3c04441bd8d1a02220ddc67b011106e60058c94836f002c4be41b380160e4a0d8c00b072106be00581da835b002c0ef41ab801625ea0d4c00b1305069e00588f6834b002c4c441a3801626020d0c00b130d067e005898c8337002c64f4197801626120cac00b1291063e0058912831713f40444185a5b60222071c04505021c6c92c86c10e620834071874c8307002c5014165800629c20afc00311f5044600584f4820b002c0b240ed813a03b48de913081db44fc07a91268157022400580ab235e21140b184ff0012011c076806b21f2009c1b081df027a40947b594c517220de433240ed811202ac082910b235e21140af816309fe446407680d5029a136c7d340ed8112002c0048047015621148d781df027a40947b580ed298a14e4a7b4105811202ac8d7884502be1a4432b867b2ca2027404480ab108a46bc0884101853e0982055c0ab222e04148858101223504160c181050c9e3922082c0ab222e0414883418381121a54055d107030602ac88d80f501e6442c724947f173206143ab806c830b4d1404441838156061409f85752642060a0c2c5050157002c044818b1ed613f40908185221602ac047815f28fe021c77e902502f606342668197015a14f20c6c0ef1205057e0b3815e831702240c1818b0f1a06120c5c0890012551c3c683f30305061604491bd09fa4c843f3832d2231060e885911b01ea441a095c12b0bd10606051959882ff561c0444003800605fc005897d136e4aec4a7417f8016022400189c312fa0e944db40038112000c0818bf300122de417b85f5062104ce044850115d5040e005808912fa040c0548053129e026c4dc41038012011c4df894f001604c44be40f9a37a0fbc01183c5237e03e404e400b81120cd40c0800b06ce014c08188ff2a12254a081c181026605e402984a10206257c4f782f702ed040e04481810266) (ReplayFast.packedGroup 6 0x195c0df80610022030c0f1865f075651fc263849f02fa05440b38516802f195c0df8061002e000486b4017805a191432b81bf00c251fc263853d002e007c64c8009021605f432d802b0b52003400e401f8956030c025845e803b195c0df84c70a7a32640308009021605f40f180af031a45c200bc657037e0184a3f84c70a7a326406b865b005616a401680110012078c06e80012612435c23386450c6205f4006801e8023195c0df84c700c2078c32d80050fc2005c008947f0056000401685a90baa008c29e801d1932032c0ea817d00f6003401c845f015e3f1482590b122e23c548788f830256460c083819d01ca088c11681008047196c32b8017002200042ea81bf00c200ac2d4802d28fe1f8400284c703c6001c1b080ad071e05f40068467003f02bc7e290b102560c9489f401d8cb6195c00b80010baa078c06193530105005e32b81bf00c2197c0ff80330755004632b81bf00c203c2003c017024e0024008800702321cb400e85872916008c2d4401980520054492401181ba036c0d881d6800f007400c8017000e0ccc00b8033026d001e00e80170012001c2d78019022e049c016947f00560c5c000801f21ae029c17e803f053200440748ed5201e407c1059004807f005c093801d0012000400c90d705fa0c5c00f80a7005651fc01680070b5e001408b8041011a03ec8068ed3203a400c01f90148083005c093800900320074000801f062e00aca3f802d000e16bc0028117014e0bf4046900920223ffc80c8ecd007f491414e81eb01c5007e32e830b1509007600c801703fe03c402d8005022e049c05c801d018602d40558072803b005c09380b9022e044c0e08088803305fc00b400f818646f40968485237a003a00bc119002e00742ae81ad03ba1ce4013800703660fd400c8531031201d200cd135228a03d48954017802e018400e855d00321f3c0a1811f010a00a200cc017003a06cc01380611801005e01f801d0aba005c3e78963018601cc01f8031002e03c4004860f2639005e01f8031003a15740d980190cb6197c06184ab004e005c0008a85046a007c0b391448033010402880270b5e00740d98049005a51fc015800100310126024802e80a300fc0188009003a15740d9872d0196009c0398016808300fc01880090082183c1f94041808200fa024c0490ac6052c8a24049a26244fc08d8e54808300742ae81b3004200b4039802b28fe000406480cb0102189c013808b003100fe00e855d037e195c0dd84cb09ee4b5403f802d0002587c06480cb12c602043148040803b009c01f80490316001c2b881730039012601f81b300a200240888049008d014603480070992030c0ee87cf02da034a01fc053008600fc024c9dd009219bc0b386a0809325ac0b080748087062c2bb403f8a5e463c4ee40378f9e41341468036807b00f43058958807b00f4305880e807b00fc01e860b0c0e17fc0cd8781031d00f6a5a860b007e06e401f86070c1600f201fc2f70cda2be42dc8c61026a194a01ec0a9033500de2988d0a800309240004031837a0002016c251000100ae1278000804709040004021884e03c2003c0010376061400381ad03b207dc2b780f9044e045c0f885af005603c41248251049e496c07e88650e4221641ac80270031001e1b680068033006400fc01f01f603d4898401fa24e04948924019a13a3c0c833820b21c9005e00c801701f6048c72d40179caa03cc89f4007830a06ec00381d90ade078c08b8f8906c206cc0168017004a061c013846100da00668938e4f023a44b200bc001005a001c08b83610366073c0c285850ade06ec0ec81e300123e242d7947f0492094412791bf08c2008400f802304ea2a1432d809d01c23e2c0368baf0292049400c872d08d2009c00b90971e02419407380b2805b0004003811706c206cc0c2856f037607640f18f89237a089c078816f28fe0924128824f237e174c2ea80230906196c025802d03ca03b406080fb226d00b608b81b3003200b409280ed21a641b4874827b03cd00b60d9801103ce44b200cc1b300c6079c8924007800e06147c481bb0a0a00b4018810524a60062018c219099900b60ee8111036a021c1999353026e46f40f6809280570124a3f8019806e03c2003c36d000e064c233400783ba00247c481bb000e00c401585430032021c084833304ae4fcc1b0820e803306140ee84e303861ce41b080d52a7a00f2003c009030a01840ee84e30386006432d858d06c21114003858f00ee00b439c803d2a7a0272016c65d0cb6086c7c48395042d0066000818509c606ec0e1819106c206241068019005a08540f7852f0ad259e200cc18509c6070c002861b007a00040dd85690c8a09142ea957f0a62006201ec205007d00b600484e30b5e00b4004803c805b00b42b6403f8746068a01ec1a3008e00f44ec813113b900f66018e6f158d00ce30e848503a5006e0e38061136d00060b1803d038e00040908005006605ac0198163007a006c0a792432cc2071c0008121000a43f481480bd06c2088a019c01b029a00c400081212482036411e80db00660fdc002862b013100f600081210152006c0049653248205340a980d905c6188a01bd1bd004b024400c400180360534019801f006249040cc80db018e03640a7924325aa07e401b8025037608f431483f70002)))) (q (q (ReplayFast.packedGroup 5 0x5e33b84a12b7227d2009c00d0012011c4fc895b13c6026c0d2401180120044000800b008e04a409e801328762552009c00b02520604acd8013035a53d4a1d859b032a254c0e28f448027076c0e88133036a06ba008c907001a242c0d38009008e04c4479400f807a1a7a006c00100b600340058009008e138c8f684a1172219dc007946b2b7204ba007c00105ee002c0948f8924de2334481400d86c200a40068009008e0db40c79255040608242d681a8801b000402d836100520024006804709c60db400783730cee4fec48c84a10002246492a8eaf097a080c2cc85ad123d003e17c890f2a6e4954ace8954801b00040048117137e27649e685bd034a256c004804706da0d8400c400b8002057a003c0010272016a000c001001a1332000c01300120004aae804f0042000400881cb0012004c06291bd07de4c7409680db01a1000600881cb0012004c08f8f89001e042c00e802d0002005c00980110376078c00381fb001652dc029401d8022072c0048013001e042c010400f8022072c065961f001d005e0178024801f00440e58009002606ec06281e3004246f4019931d0122003a008c0110086005c0168017023200aca3f801f07ea004c00380310446008c07790731e2243bc140801c8063005c08c802b28fe007c1fa8011006e00e4801901d20863b4c00080308073005c08c802b28fe007c1fa8011000e0ce40928ecf2002406c5e28045050218d4000900b04660a7c0f4805710c61dbc8e39013089a410442d9046806f005c08c802b28fe007c1fa8011208a407c8028ed50002403c077820a805f00aca3f8011005e400c80e90431da600c6806829f03d2038c433402f802203ec0929034804b00448259045018240fa011c07900aa07d405481fa803f046400b800d0196017a00bc007002e046400f8031004208d48de932107ea0c2404880db06c2599a00fc11900fd005e00b812d2ca2008200ec35f01d1005e0098011002e12140588489003a00bc0f0822301de00f48bf9173023a39d200ec0610859005e0068017019e594406f965101e1005e003835f0026003403e80a1017e0d2ca6b8559039201bc093800500b6005c0a380b704ae055c100401780c24c84008802f03ea088c0778079044245c2008c00706c20034264818b03590036003865703c600341b081ac801b004c00680c30cae078c00887cf037e0184256865f004246f41d582290049004e1b08006801b001c1b0801d0cae06fc03080170002435c06c80db002200b404086290186078c3e7865f075612ac00f84430076066432d802b0b5251fc00680af021e00dc85890f10026045200ec01701b6) (q (ReplayFast.packedGroup 4 0x277a008c011008e00040fe831105ee0652008c1a906c20db4023809f031d002e009857b008e004417b800b02b600340028047207652d4494400b80260044023800100164aa4104836d1231004e008800d000a003c4f381a9007a5532008c00f12aa0044000894e802316bc00980a307ae00444a64013801a40ec023804d121d00460068645005a0b92007c0a9001b0004004800d0022003c00989c3094200544af804705ee58840bb89ee80270004004800d0022003c0098019003a011c00f800b00422e4403880350caa0762010c00b05ee53ec8e88904803f0d84014802705f204c4487941b12b1007600c800f00120074000804706da04c45c8401d802208740e6836d09c647b400540138026006600689f9001e0024023895b06f227c4a0e8096802700340048011001e004ca798015808e257c000892913860054a84802906c2242a009c00f001a002402380130262243c4a993fb0862009c1b088f280270024023800f0026180c0988b0f12a5004e008962113d2275c01e8b0e801f0044006801306be067c0ca80272c4219c4007819680270024006819f008e0654000818f036e54240d381a111520172008c009008e004c0d48011031e082495481948027004c008c36d0021004e0098011001a002402e804724aa05c409880151251) (ReplayFast.packedGroup 3 0x440098015030a138c00380a3008e019c023800b012e243a009c00d00060d840028047013e24a2003c0070006000400680470022002c00e903b06c2006404b820924aa004a00cc0470016025c00c401d8022011c00580970039005601180070016005400f8011008e026c01040238016008c4ef8005022e1a6400589eb02b21a22011c00b13be002c4ab802301fe0042011c00b13dd000600089c2804300045f5401f800234a200ec00117d100660008ac2802b000469b401380022e9a001c0010026011c00a80030146566a00ac00d000a004c00880471216026c4794013920200040b280470252002c8f684e3030a))) (q (ReplayFast.packedGroup 2 0x4aec0054001801a001494680008023000c0078011038e00340048047000a004c4e9801784225562009c00d000a004c00a801712bd005604d80948027000c0068005038e277404d89528023003c005c0090021001e004800a800700240078007001a0014001801106c2191416289e724f200a2003c00d2076) (q (ReplayFast.packedGroup 1 0x6006800f0016005c0028007002a00040048047002606144f74017801e001400b4015801e002c00480470032005400040198032003c4aa4019801e) (ReplayFast.packedGroup 0 0x3000200140c28011003500160038003000a03dc006400593aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33650 : (runProg 6 (evenMask 217) (s33650,get4 s33650 0) p33650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h98 h104 h107 h110 h116 h117 h128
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4192,Z7404,(R u1 Z3 1)⟩,⟨Z859,Z4924,Z859,Z859⟩,⟨Z1822,(R (R Z5490 u91 91) u117 117),Z1822,Z1822⟩,⟨Z2826,Z6794,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4455 u117 117),Z7582,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R (R Z6876 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4745 u12 12) u76 76),(R Z7740 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z5273 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2285,Z5715,Z2285,Z2285⟩,⟨Z3445,(R Z7001 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4831 u12 12) u76 76),(R Z7834 u104 104),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1574,Z5396,Z1574,Z1574⟩,⟨(R u57 Z2516 57),(R Z5869 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3824,(R Z7164 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4264,(R Z7444 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z4946,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,Z5514,Z1838,Z1838⟩,⟨(R Z2872 u117 117),Z6817,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z291,Z4548,(R (R Z7610 u98 98) u116 116),Z291⟩,⟨(R u7 Z1137 7),(R Z5053 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5648 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6896 u104 104),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z446,(R (R Z4779 u12 12) u76 76),(R Z7767 u28 28),Z446⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨Z3506,Z7056,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4848 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5415,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6728,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7248 u28 28),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4322 u91 91),Z7468,(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z4978,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z5545,Z1902,Z1902⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6838,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4647,(R Z7643 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5211 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z5668 u117 117),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3327,(R Z6927 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z491,(R (R Z4796 u12 12) u76 76),(R Z7790 u104 104),Z491⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5341,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2413 43),Z5817,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3633,(R Z7077 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4866 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5438 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6750,Z2651,Z2651⟩,⟨(R (R Z4023 u12 12) u76 76),Z7277,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4371,(R Z7520 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,Z5006,Z1028,Z1028⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5586,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6857 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,Z4708,Z7699,Z334⟩,⟨(R u84 Z1220 84),Z5248,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u43 Z2215 43) u171 171),Z5695,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3386,(R Z6969 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z632,(R (R Z4813 u12 12) u76 76),(R (R Z7815 u98 98) u116 116),Z632⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5363,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2461,(R Z5848 u117 117),Z2461,Z2461⟩,⟨Z3694,Z7122,Z3694,Z3694⟩⟩,⟨⟨Z808,(R (R (R Z4890 u12 12) u76 76) u117 117),Z808,Z808⟩,⟨Z1736,(R Z5459 u91 91),Z1736,Z1736⟩,⟨Z2672,(R Z6769 u28 28),Z2672,Z2672⟩,⟨(R (R Z4048 u12 12) u76 76),(R Z7310 u28 28),(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4216,(R Z7415 u98 98),(R u1 Z7 1)⟩,⟨Z882,Z4930,Z882,Z882⟩,⟨Z1826,(R Z5494 u91 91),Z1826,Z1826⟩,⟨Z2832,Z6800,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5040,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5626,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6884,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u12 12) u76 76),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5288 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5736,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3469,(R (R Z7011 u98 98) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4835 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R u94 Z681 94)⟩,⟨Z1588,Z5401,Z1588,Z1588⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3868,(R Z7178 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4288,(R Z7450 u28 28),(R u65 Z27 65)⟩,⟨Z915,Z4951,Z915,Z915⟩,⟨(R (R Z1868 u98 98) u116 116),Z5520,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2876,(R Z6821 u98 98),Z2876,Z2876⟩⟩,⟨⟨Z296,(R Z4576 u117 117),Z7615,Z296⟩,⟨(R u7 Z1145 7),Z5195,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5653,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6900,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4783 u12 12) u76 76),(R Z7772 u98 98),Z459⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5317 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5774,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3522,Z7061,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4853 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1635 94),(R Z5423 u91 91),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6733,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7254 u28 28),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4332 u91 91),(R Z7477 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z4985,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u117 117),Z5566,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4664,Z7654,(R u71 Z321 71)⟩,⟨Z1196,(R Z5216 u91 91),Z1196,Z1196⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z5681,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3355,(R Z6936 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4800 u12 12) u76 76) u91 91),(R Z7796 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R u94 Z1475 94),Z5347,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2431,Z5826,Z2431,Z2431⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4878 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5443 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6755,Z2657,Z2657⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7288 u116 116),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4399,Z7538,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z5010,Z1041,Z1041⟩,⟨Z1977,Z5591,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z6861 u98 98) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4724,(R (R Z7707 u98 98) u104 104),(R u7 Z338 7)⟩,⟨Z1224,Z5253,Z1224,Z1224⟩,⟨(R u43 Z2245 43),Z5699,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3413,Z6976,Z3413,Z3413⟩⟩,⟨⟨Z644,(R (R Z4818 u12 12) u76 76),(R Z7821 u116 116),Z644⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5369 u117 117),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z5854,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3729,(R Z7131 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1773 43),(R Z5467 u91 91),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2680,Z6773,Z2680,Z2680⟩,⟨(R Z4064 u91 91),Z7334,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,(R Z7426 u98 98),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z4936,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,(R Z5498 u91 91),Z1830,Z1830⟩,⟨Z2850,Z6807,Z2850,Z2850⟩⟩,⟨⟨Z265,Z4494,(R Z7594 u28 28),Z265⟩,⟨(R u94 Z1110 94),Z5044,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2044,Z5637,Z2044,Z2044⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6888,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4770 u12 12) u76 76),(R Z7753 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5296,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z5740,Z2310,Z2310⟩,⟨Z3475,(R Z7020 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4839 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1600 u91 91),Z5405,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2556 u117 117),Z6718,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7189,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4300 u117 117),Z7458,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4958 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1876,Z5526,Z1876,Z1876⟩,⟨Z2885,Z6826,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z305 7),Z4627,(R (R Z7625 u104 104) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5201,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5658,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩,⟨⟨Z473,(R (R Z4787 u12 12) u76 76),(R Z7777 u104 104),Z473⟩,⟨Z1433,(R (R Z5323 u91 91) u117 117),Z1433,Z1433⟩,⟨(R u43 Z2402 43),Z5778,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3547,Z7067,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4857 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1643 94),(R (R Z5427 u91 91) u117 117),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2618,(R Z6740 u98 98),Z2618,Z2618⟩,⟨(R (R Z4002 u12 12) u76 76),Z7261,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4347 u91 91),(R Z7499 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),Z4994,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z5574,Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4676,Z7659,(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),Z5222,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2194 43),Z5685,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3373,Z6940,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R (R Z4805 u12 12) u76 76) u91 91),(R (R Z7801 u98 98) u116 116),Z599⟩,⟨Z1484,Z5353,Z1484,Z1484⟩,⟨Z2443,Z5835,Z2443,Z2443⟩,⟨Z3661,(R Z7090 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z794,(R (R Z4882 u12 12) u76 76),Z794,Z794⟩,⟨Z1723,(R Z5448 u91 91),Z1723,Z1723⟩,⟨(R Z2661 u116 116),(R Z6759 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),Z7295,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4411,(R Z7547 u104 104),(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),Z5015,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z5595,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4735 u12 12) u76 76),(R (R Z7725 u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1228,Z5258,Z1228,Z1228⟩,⟨Z2253,(R Z5703 u117 117),Z2253,Z2253⟩,⟨Z3420,Z6985,Z3420,Z3420⟩⟩,⟨⟨Z651,(R (R (R Z4822 u12 12) u76 76) u117 117),(R (R Z7825 u104 104) u116 116),Z651⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5858 u117 117),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3757,(R Z7143 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5471 u91 91),Z1814,Z1814⟩,⟨(R Z2691 u20 20),Z6780,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4084,Z7363,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R Z7436 u98 98),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z4941,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z5506 u91 91),Z1834,Z1834⟩,⟨Z2859,Z6812,Z2859,Z2859⟩⟩,⟨⟨Z270,Z4524,Z7598,Z270⟩,⟨(R Z1125 u118 118),Z5048,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2054,(R Z5643 u117 117),Z2054,Z2054⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),(R u65 Z428 65)⟩,⟨(R u94 Z1326 94),Z5301,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5746,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7043 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z705,(R (R Z4844 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1604 u91 91),Z5409,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2570,Z6722,Z2570,Z2570⟩,⟨(R (R Z3983 u12 12) u76 76),Z7231,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4311,(R (R Z7463 u98 98) u104 104),Z35⟩,⟨(R u84 Z947 84),(R (R Z4962 u91 91) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6832,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4636 u117 117),Z7631,(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z5207,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z5664,Z2145,Z2145⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4792 u12 12) u76 76),Z7781,(R Z487 u76 76)⟩,⟨Z1447,Z5330,Z1447,Z1447⟩,⟨(R u43 Z2407 43),(R Z5783 u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3609,Z7073,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4862 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z5433 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2626,Z6745,Z2626,Z2626⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7267 u98 98) u104 104),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4356 u91 91) u117 117),(R Z7510 u116 116),Z88⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4998 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5579,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z6853,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4692,(R Z7671 u116 116),(R u71 Z330 71)⟩,⟨Z1212,Z5241,Z1212,Z1212⟩,⟨(R u43 Z2204 43),Z5690,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3380,Z6952,Z3380,Z3380⟩⟩,⟨⟨Z620,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R (R Z7809 u98 98) u104 104),Z620⟩,⟨(R Z1499 u125 125),Z5358,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2452 u107 107),Z5841,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3689,(R Z7108 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z804,(R (R Z4886 u12 12) u76 76),Z804,Z804⟩,⟨Z1730,(R Z5452 u91 91),Z1730,Z1730⟩,⟨Z2667,Z6765,Z2667,Z2667⟩,⟨(R (R Z4043 u12 12) u76 76),Z7300,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4424,Z7571,(R u84 Z186 84)⟩,⟨Z1076,Z5019,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5604 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z6871,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4739 u12 12) u76 76),(R (R Z7736 u28 28) u104 104),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5264 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u12 12),Z5711,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R Z4826 u12 12) u76 76),Z7829,Z657⟩,⟨Z1560,Z5381,Z1560,Z1560⟩,⟨Z2507,Z5862,Z2507,Z2507⟩,⟨Z3800,(R Z7153 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4902 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5485 u91 91),Z1818,Z1818⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6786,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4104,(R (R Z7375 u98 98) u116 116),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u91 91),(R Z7406 u104 104),(R u1 Z4 1)⟩,⟨Z864,Z4925,Z864,Z864⟩,⟨Z1823,(R Z5491 u91 91),Z1823,Z1823⟩,⟨Z2827,Z6795,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4456 u117 117),(R Z7586 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5037,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z5614,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3079,Z6878,Z3079,Z3079⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4746 u12 12) u76 76),(R (R Z7741 u28 28) u98 98),(R Z386 u104 104)⟩,⟨(R u121 Z1270 121),Z5274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u107 107),Z5716,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3446,(R Z7007 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4832 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1577,Z5397,Z1577,Z1577⟩,⟨(R u57 Z2518 57),(R Z5871 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3825,(R (R Z7165 u104 104) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4265,(R Z7446 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z4947,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,⟨(R Z2873 u117 117),Z6818,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z293,Z4562,Z7612,Z293⟩,⟨(R u7 Z1139 7),Z5054,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5649 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6897,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z447,(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z7768 u28 28) u116 116),Z447⟩,⟨Z1355,(R Z5314 u91 91),Z1355,Z1355⟩,⟨Z2336,Z5771,Z2336,Z2336⟩,⟨Z3517,(R Z7058 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4849 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5418 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6730,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z3991 u12 12) u76 76) u91 91),(R Z7250 u28 28),(R (R (R Z3991 u12 12) u76 76) u91 91),(R (R (R Z3991 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4324 u91 91),(R Z7469 u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z4979,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z5548,Z1919,Z1919⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6839 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4648,(R (R Z7647 u28 28) u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5212 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5669,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R Z6930 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4797 u12 12) u76 76),Z7791,(R Z492 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5342,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2415,Z5818,Z2415,Z2415⟩,⟨Z3635,Z7079,Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z4867 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7284 u104 104),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4372,(R Z7522 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5007,Z1032,Z1032⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5587,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3018,(R (R Z6858 u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4712 u117 117),Z7702,(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5250,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2242,Z5696,Z2242,Z2242⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z635,(R (R Z4814 u12 12) u76 76),(R (R Z7817 u98 98) u116 116),Z635⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5366,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2463,Z5850,Z2463,Z2463⟩,⟨Z3696,(R Z7128 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4891 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1738,(R (R Z5460 u91 91) u117 117),Z1738,Z1738⟩,⟨Z2674,Z6770,Z2674,Z2674⟩,⟨Z4056,(R Z7322 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4224,Z7416,(R u1 Z9 1)⟩,⟨(R Z885 u20 20),Z4931,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,(R (R Z5495 u91 91) u117 117),Z1827,Z1827⟩,⟨Z2836,Z6803,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4489,(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨Z2038,Z5630,Z2038,Z2038⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6885,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4750 u12 12) u76 76),(R (R Z7749 u28 28) u104 104),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z5292,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5737,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3470,(R (R Z7014 u98 98) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z4836 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),Z683⟩,⟨Z1589,Z5402,Z1589,Z1589⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7179,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4291,(R (R Z7451 u28 28) u116 116),(R u65 Z28 65)⟩,⟨Z917,(R Z4954 u91 91),Z917,Z917⟩,⟨(R (R Z1869 u104 104) u116 116),Z5521,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2877 u117 117),Z6822,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z297,Z4579,(R Z7616 u116 116),Z297⟩,⟨(R u7 Z1146 7),Z5196,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5655,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6901,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z7773 u98 98),(R Z461 u12 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5320 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5775 u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3524,Z7062,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4854 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5424 u91 91),Z1637,Z1637⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6735,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7255 u28 28) u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u91 91),(R (R Z7481 u104 104) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z4990,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u117 117),Z5567,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R Z7655 u104 104),(R u71 Z322 71)⟩,⟨Z1197,(R Z5217 u91 91),Z1197,Z1197⟩,⟨(R (R Z2185 u110 110) u122 122),Z5682,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4801 u12 12) u76 76) u91 91),(R Z7797 u98 98),(R (R Z541 u76 76) u107 107)⟩,⟨(R u94 Z1476 94),(R Z5348 u117 117),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2435,Z5827,Z2435,Z2435⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩,⟨⟨Z782,(R (R (R Z4879 u12 12) u76 76) u117 117),Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5444 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6756 u98 98),Z2658,Z2658⟩,⟨(R (R Z4030 u12 12) u76 76),Z7289,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4404,(R Z7539 u98 98),Z141⟩,⟨Z1044,Z5011,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5592,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4728,(R (R Z7710 u98 98) u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z5254 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2247 43),Z5700,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3415,(R Z6980 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z646,(R (R Z4819 u12 12) u76 76),Z7822,Z646⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5374,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z5855,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3750,(R (R Z7132 u28 28) u104 104),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4895 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5468 u91 91),Z1788,Z1788⟩,⟨Z2683,(R Z6774 u104 104),Z2683,Z2683⟩,⟨Z4067,(R Z7343 u28 28),Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,Z7427,(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z4937 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R (R Z5499 u91 91) u117 117),Z1831,Z1831⟩,⟨Z2856,(R Z6808 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z267,Z4504,(R (R Z7595 u28 28) u116 116),Z267⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨(R (R Z3120 u122 122) u128 128),Z6889,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4771 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5298,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨Z3488,Z7023,Z3488,Z3488⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4841 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1601 u91 91),Z5406,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨(R (R Z3975 u12 12) u76 76),Z7208,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4304,(R Z7459 u116 116),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4959 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5527,Z1879,Z1879⟩,⟨Z2888,Z6828,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z306 7),Z4628,(R Z7626 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5202,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),(R Z5659 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨Z476,(R (R Z4788 u12 12) u76 76),Z7778,Z476⟩,⟨(R u84 Z1435 84),(R Z5324 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2403,(R Z5779 u117 117),Z2403,Z2403⟩,⟨Z3550,Z7068,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4858 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1644 94),(R Z5429 u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2619,Z6741,Z2619,Z2619⟩,⟨(R (R Z4004 u12 12) u76 76),Z7262,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4348 u91 91),Z7503,(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z4995,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z5575,Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6850,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4680 u117 117),(R (R Z7662 u98 98) u104 104),(R u71 Z327 71)⟩,⟨Z1206,Z5234,Z1206,Z1206⟩,⟨(R u43 Z2196 43),Z5687,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3375,(R Z6941 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R (R Z4806 u12 12) u76 76) u91 91),(R (R Z7803 u98 98) u104 104),Z609⟩,⟨Z1485,Z5355,Z1485,Z1485⟩,⟨(R Z2448 u107 107),Z5836,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3663,Z7092,Z3663,Z3663⟩⟩,⟨⟨Z798,(R (R Z4883 u12 12) u76 76),Z798,Z798⟩,⟨Z1724,(R Z5449 u91 91),Z1724,Z1724⟩,⟨(R Z2662 u116 116),Z6761,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4039 u12 12) u76 76),(R Z7297 u28 28),(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4415,(R Z7550 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1073 u117 117),Z5016,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),Z5596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6867 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R Z7733 u28 28) u98 98),(R u7 Z343 7)⟩,⟨Z1232,Z5261,Z1232,Z1232⟩,⟨Z2254,(R Z5704 u117 117),Z2254,Z2254⟩,⟨Z3422,(R Z6990 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R Z4823 u12 12) u76 76),(R Z7826 u104 104),Z652⟩,⟨Z1554,(R Z5378 u117 117),Z1554,Z1554⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5859 u117 117),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3794,(R Z7146 u98 98),Z3794,Z3794⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5472 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,Z6781,Z2735,Z2735⟩,⟨Z4091,Z7367,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,Z7437,(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z4942,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,(R Z5508 u91 91),Z1835,Z1835⟩,⟨Z2860,(R Z6813 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z271,Z4532,Z7602,Z271⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨Z2055,Z5645,Z2055,Z2055⟩,⟨Z3231,(R Z6893 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4776 u12 12) u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z430 65)⟩,⟨Z1328,Z5302,Z1328,Z1328⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5748 u117 117),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7053,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u91 91),Z5410,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨(R (R Z3984 u12 12) u76 76),Z7239,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4316 u91 91),(R Z7464 u98 98),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z4963 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z5531,Z1897,Z1897⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6833,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),Z4639,Z7634,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5208 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z5665,Z2151,Z2151⟩,⟨Z3323,(R Z6924 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4793 u12 12) u76 76),(R Z7787 u104 104),(R Z488 u76 76)⟩,⟨Z1461,Z5332,Z1461,Z1461⟩,⟨(R u43 Z2408 43),(R Z5784 u117 117),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3611,(R Z7074 u98 98),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4863 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5435 u91 91),Z1659,Z1659⟩,⟨Z2632,(R Z6746 u116 116),Z2632,Z2632⟩,⟨(R (R Z4018 u12 12) u76 76),(R (R Z7270 u98 98) u116 116),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4360 u91 91),Z7513,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5000,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5580,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z6854 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4696 u117 117),Z7672,(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z5243 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2207 43),Z5691,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩,⟨⟨Z621,(R (R (R Z4810 u12 12) u76 76) u91 91),(R (R (R Z7810 u98 98) u104 104) u116 116),Z621⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5359 u117 117),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2453 u107 107),Z5842,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3690,Z7112,Z3690,Z3690⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4887 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1732,(R Z5453 u91 91),Z1732,Z1732⟩,⟨Z2668,Z6766,Z2668,Z2668⟩,⟨(R (R Z4044 u12 12) u76 76),Z7301,(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4425,Z7577,(R Z189 u76 76)⟩,⟨Z1077,Z5020,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5609,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z6872 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4741 u12 12) u76 76),(R Z7737 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z5270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2279,Z5712,Z2279,Z2279⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z663,(R (R Z4827 u12 12) u76 76),(R Z7830 u116 116),Z663⟩,⟨Z1563,Z5390,Z1563,Z1563⟩,⟨(R u57 Z2509 57),(R Z5864 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3818,(R Z7156 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4903 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5486 u91 91),Z1819,Z1819⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6788 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4116,(R Z7378 u104 104),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R Z7409 u116 116),(R u1 Z5 1)⟩,⟨Z869,Z4926,Z869,Z869⟩,⟨Z1824,(R Z5492 u91 91),Z1824,Z1824⟩,⟨Z2829,Z6797,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5038 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z5615,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6879 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z7742 u28 28) u98 98),Z387⟩,⟨(R u121 Z1271 121),Z5275,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5732,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3447,Z7008,Z3447,Z3447⟩⟩,⟨⟨Z679,(R (R Z4833 u12 12) u76 76),Z7841,Z679⟩,⟨Z1579,Z5398,Z1579,Z1579⟩,⟨(R u57 Z2524 57),Z5872,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3854,Z7173,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4272,(R (R Z7448 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z909,(R Z4948 u117 117),Z909,Z909⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5516,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R Z2874 u117 117),(R Z6819 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z294,Z4567,(R Z7613 u104 104),Z294⟩,⟨(R u7 Z1141 7),Z5056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5650,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3254,Z6898,Z3254,Z3254⟩⟩,⟨⟨Z457,(R (R Z4781 u12 12) u76 76),(R Z7769 u98 98),Z457⟩,⟨Z1358,(R Z5315 u91 91),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z5772,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3519,Z7059,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4851 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5419 u91 91),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z6731,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z7251 u28 28),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4328 u91 91),(R Z7472 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),Z4981,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z5549,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z6841 u28 28),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4652,(R Z7652 u98 98),(R u71 Z319 71)⟩,⟨Z1182,(R Z5214 u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5670,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z4798 u12 12) u76 76),(R Z7794 u116 116),(R u43 Z509 43)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5345,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2425,Z5820,Z2425,Z2425⟩,⟨Z3637,(R Z7080 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z774,(R (R Z4876 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5441 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6752,Z2655,Z2655⟩,⟨(R (R Z4026 u12 12) u76 76),(R (R Z7285 u104 104) u116 116),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4376,(R Z7531 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,(R Z5008 u117 117),Z1034,Z1034⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5588,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R Z6859 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4716 u117 117),(R Z7703 u116 116),(R u7 Z336 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R u43 Z2243 43),Z5697,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨Z637,(R (R Z4815 u12 12) u76 76),(R Z7818 u104 104),Z637⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5367,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2472,Z5851,Z2472,Z2472⟩,⟨Z3726,(R (R Z7129 u28 28) u98 98),Z3726,Z3726⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4892 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,(R Z5462 u91 91),Z1765,Z1765⟩,⟨Z2677,(R Z6771 u98 98),Z2677,Z2677⟩,⟨Z4059,Z7323,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4226,(R Z7418 u104 104),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4932,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,(R Z5496 u91 91),Z1828,Z1828⟩,⟨Z2839,Z6805,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4491,(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1107 94),Z5042,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨Z3107,Z6886,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4768 u12 12) u76 76),(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨Z1288,Z5293,Z1288,Z1288⟩,⟨(R Z2294 u76 76),Z5738,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3471,Z7016,Z3471,Z3471⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4837 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),(R u94 Z686 94)⟩,⟨Z1594,Z5403,Z1594,Z1594⟩,⟨(R u121 Z2547 121),Z6716,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3914 u91 91),Z7181,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4296,(R Z7456 u104 104),(R u65 Z29 65)⟩,⟨Z932,(R Z4955 u91 91),Z932,Z932⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5522,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨Z298,Z4584,(R Z7621 u116 116),Z298⟩,⟨(R u7 Z1148 7),Z5197,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5656,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6907 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4785 u12 12) u76 76),(R (R Z7774 u98 98) u116 116),(R Z462 u12 12)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5321 u91 91),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2347 u125 125),Z5776,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,(R Z7063 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5425 u91 91),Z1638,Z1638⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z6738 u28 28),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7256 u28 28),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4344 u91 91),(R Z7486 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z4991,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,Z7657,(R u71 Z324 71)⟩,⟨Z1202,(R (R Z5218 u91 91) u117 117),Z1202,Z1202⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5683 u117 117),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3359,(R Z6938 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4802 u12 12) u76 76) u91 91),(R (R Z7798 u98 98) u104 104),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1479 94),Z5350,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2437,Z5831,Z2437,Z2437⟩,⟨Z3645,Z7088,Z3645,Z3645⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4880 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1706 u98 98),(R Z5446 u91 91),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩,⟨(R (R Z4031 u12 12) u76 76),Z7293,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4407 u117 117),(R (R Z7541 u98 98) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1046,Z5013,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z5593,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z6864 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4732,(R Z7713 u104 104),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),Z5255,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2248 43),Z5701,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3417,(R Z6982 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z647,(R (R Z4820 u12 12) u76 76),(R Z7823 u104 104),Z647⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5375,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z5856,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3754,(R Z7134 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4896 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5469 u91 91) u117 117),Z1797,Z1797⟩,⟨(R Z2688 u20 20),Z6776,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4071,Z7344,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4240 u117 117),(R Z7429 u104 104),(R u1 Z16 1)⟩,⟨Z897,Z4939,Z897,Z897⟩,⟨Z1832,(R Z5502 u91 91),Z1832,Z1832⟩,⟨Z2857,Z6809,Z2857,Z2857⟩⟩,⟨⟨Z268,Z4508,(R Z7596 u28 28),Z268⟩,⟨(R u94 Z1116 94),Z5046,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2052,(R Z5639 u117 117),Z2052,Z2052⟩,⟨(R (R Z3121 u116 116) u122 122),Z6890,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4772 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5299 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5742,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R (R Z7029 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4842 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1602 u91 91),Z5407,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2563,Z6720,Z2563,Z2563⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7217 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4307,(R Z7461 u98 98),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z4960 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R Z5528 u117 117),Z1885,Z1885⟩,⟨Z2897,(R Z6829 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z309 7),Z4632,Z7627,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5203,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5660,Z2136,Z2136⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨Z484,(R (R Z4789 u12 12) u76 76),Z7779,Z484⟩,⟨(R u84 Z1438 84),(R Z5326 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2404,Z5780,Z2404,Z2404⟩,⟨Z3551,Z7070,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4860 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1646 94),(R Z5431 u91 91),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2620,Z6742,Z2620,Z2620⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7263 u116 116),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4350 u91 91),Z7505,(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4996,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6851 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4684,(R (R Z7665 u98 98) u116 116),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z5235,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2198 43),Z5688,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3376,(R Z6944 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z615,(R (R (R Z4807 u12 12) u76 76) u91 91),(R (R Z7806 u98 98) u116 116),Z615⟩,⟨Z1487,Z5356,Z1487,Z1487⟩,⟨(R Z2449 u107 107),Z5838,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z799,(R (R Z4884 u12 12) u76 76),Z799,Z799⟩,⟨Z1726,(R (R Z5450 u91 91) u117 117),Z1726,Z1726⟩,⟨(R Z2663 u116 116),(R Z6762 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4040 u12 12) u76 76),Z7298,(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4416,(R (R Z7559 u104 104) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1074 u117 117),(R Z5017 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),Z5597,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4737 u12 12) u76 76),(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2256,Z5705,Z2256,Z2256⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R Z4824 u12 12) u76 76),Z7827,Z653⟩,⟨Z1557,Z5379,Z1557,Z1557⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5860,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3795,(R (R Z7147 u98 98) u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z5481 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2738,Z6784,Z2738,Z2738⟩,⟨Z4094,(R Z7370 u98 98),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4259,(R Z7439 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z4944,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z5509,Z1836,Z1836⟩,⟨Z2868,Z6814,Z2868,Z2868⟩⟩,⟨⟨Z288,Z4536,(R Z7603 u116 116),Z288⟩,⟨(R u7 Z1132 7),Z5050,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,Z5646,Z2056,Z2056⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6894,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u12 12) u76 76),(R Z7763 u28 28),(R u65 Z431 65)⟩,⟨(R u94 Z1331 94),(R Z5303 u117 117),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2321 u61 61) u173 173),Z5766,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4846 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5413 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6725,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3986 u12 12) u76 76),Z7241,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4320 u91 91),(R Z7465 u98 98),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R Z4965 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1898,Z5536,Z1898,Z1898⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6834 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4640,Z7636,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5209 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5666,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z6925,Z3325,Z3325⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4794 u12 12) u76 76),(R Z7788 u104 104),(R Z489 u76 76)⟩,⟨Z1464,Z5333,Z1464,Z1464⟩,⟨Z2411,(R Z5785 u117 117),Z2411,Z2411⟩,⟨Z3613,Z7075,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5436 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u179 179),Z6748,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7273 u104 104),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4364 u91 91),Z7515,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5001,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5582 u117 117),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4700,(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨Z1217,Z5246,Z1217,Z1217⟩,⟨(R (R u43 Z2210 43) u171 171),Z5693,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3384,(R Z6957 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z625,(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z7812 u98 98),Z625⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5360,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,(R Z5843 u117 117),Z2454,Z2454⟩,⟨Z3691,(R Z7113 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4888 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1734,(R Z5454 u91 91),Z1734,Z1734⟩,⟨Z2669,Z6767,Z2669,Z2669⟩,⟨(R (R Z4046 u12 12) u76 76),(R Z7302 u104 104),(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4439,(R Z7578 u28 28),Z194⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R Z6874 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4743 u12 12) u76 76),(R Z7738 u28 28),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),Z5271,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,(R Z5713 u117 117),Z2280,Z2280⟩,⟨Z3441,(R (R Z6996 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4828 u12 12) u76 76),Z7831,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1564,Z5391,Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z5866,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3821,(R Z7158 u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z854 65),Z4921,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5488 u91 91),Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6791 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4119,(R (R Z7390 u104 104) u116 116),Z4119,Z4119⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4204,(R Z7413 u28 28),(R u1 Z6 1)⟩,⟨Z873,Z4927,Z873,Z873⟩,⟨Z1825,(R Z5493 u91 91),Z1825,Z1825⟩,⟨Z2830,Z6799,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4468,(R (R Z7589 u28 28) u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5039,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),Z5616,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6881 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u12 12) u76 76),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5276,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5734 u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3449,(R Z7009 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z680,(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7842 u116 116),Z680⟩,⟨Z1583,(R Z5399 u117 117),Z1583,Z1583⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,Z7175,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4284,(R Z7449 u28 28),(R u65 Z26 65)⟩,⟨Z910,Z4949,Z910,Z910⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5519,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R Z2875 u117 117),Z6820,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z295,(R Z4574 u117 117),Z7614,Z295⟩,⟨(R u7 Z1143 7),(R Z5193 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z5652,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3257,(R Z6899 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z458,(R (R Z4782 u12 12) u76 76),(R (R Z7771 u98 98) u104 104),Z458⟩,⟨Z1360,(R Z5316 u91 91),Z1360,Z1360⟩,⟨(R (R Z2344 u110 110) u125 125),Z5773,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3521,(R Z7060 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4852 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5421 u91 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6732,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R (R Z3995 u12 12) u76 76),(R (R Z7252 u28 28) u104 104),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u91 91),Z7473,(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),Z4984,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),Z5550,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6842 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4656,Z7653,(R u71 Z320 71)⟩,⟨Z1184,(R Z5215 u91 91),Z1184,Z1184⟩,⟨Z2166,Z5680,Z2166,Z2166⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4799 u12 12) u76 76) u91 91),Z7795,(R Z514 u12 12)⟩,⟨(R u94 Z1474 94),Z5346,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2430,Z5821,Z2430,Z2430⟩,⟨Z3641,Z7081,Z3641,Z3641⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4877 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5442 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6753,Z2656,Z2656⟩,⟨(R (R Z4027 u12 12) u76 76),Z7287,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,(R Z7537 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z5009,Z1038,Z1038⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5590,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6860 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4720 u117 117),(R Z7705 u98 98),(R u7 Z337 7)⟩,⟨Z1223,Z5252,Z1223,Z1223⟩,⟨(R u43 Z2244 43),(R Z5698 u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3412,Z6975,Z3412,Z3412⟩⟩,⟨⟨Z641,(R (R Z4816 u12 12) u76 76),Z7820,Z641⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5368,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z5853 u117 117),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3727,(R Z7130 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z811,(R (R Z4893 u12 12) u76 76),Z811,Z811⟩,⟨Z1771,(R Z5466 u91 91),Z1771,Z1771⟩,⟨Z2678,Z6772,Z2678,Z2678⟩,⟨Z4060,(R Z7333 u28 28),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R Z7421 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z4933 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,(R Z5497 u91 91),Z1829,Z1829⟩,⟨Z2848,Z6806,Z2848,Z2848⟩⟩,⟨⟨Z247,Z4492,(R Z7593 u28 28),Z247⟩,⟨Z1108,(R Z5043 u117 117),Z1108,Z1108⟩,⟨Z2042,(R Z5634 u117 117),Z2042,Z2042⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6887,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R (R Z7752 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5294 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,(R Z5739 u117 117),Z2295,Z2295⟩,⟨Z3472,(R Z7017 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z4838 u12 12) u76 76),(R Z7852 u116 116),Z689⟩,⟨Z1595,(R Z5404 u117 117),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z6717,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3966,Z7185,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4298 u117 117),Z7457,(R u65 Z30 65)⟩,⟨Z935,(R Z4956 u91 91),Z935,Z935⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨Z2884,(R Z6824 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z304 7),Z4624,Z7622,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5198,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z5657,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6910,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4786 u12 12) u76 76),(R Z7775 u98 98),(R Z464 u12 12)⟩,⟨(R u84 Z1431 84),(R Z5322 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z5777,Z2401,Z2401⟩,⟨Z3546,(R Z7066 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4856 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5426 u91 91),Z1640,Z1640⟩,⟨Z2613,Z6739,Z2613,Z2613⟩,⟨(R (R Z4000 u12 12) u76 76),Z7258,(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4345 u91 91),(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z4992,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z5572,Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z6848 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4672,(R Z7658 u116 116),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5221 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5684,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3372,Z6939,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z7799 u98 98),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u94 Z1481 94),Z5352,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2441,(R Z5833 u117 117),Z2441,Z2441⟩,⟨Z3649,Z7089,Z3649,Z3649⟩⟩,⟨⟨Z788,(R (R Z4881 u12 12) u76 76),Z788,Z788⟩,⟨Z1718,(R Z5447 u91 91),Z1718,Z1718⟩,⟨(R Z2660 u116 116),Z6758,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7294,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4408 u117 117),(R (R Z7544 u98 98) u116 116),(R Z163 u12 12)⟩,⟨Z1070,Z5014,Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5594 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6865,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4734 u12 12) u76 76),(R Z7716 u116 116),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),Z5256,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2250 43),(R Z5702 u117 117),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3418,Z6983,Z3418,Z3418⟩⟩,⟨⟨Z649,(R (R Z4821 u12 12) u76 76),(R Z7824 u104 104),Z649⟩,⟨(R u94 Z1547 94),Z5376,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2487,(R Z5857 u117 117),Z2487,Z2487⟩,⟨Z3756,(R (R Z7135 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4897 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z5470 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2689 u20 20),(R Z6777 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4072,(R (R Z7360 u28 28) u116 116),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4244,Z7435,(R u1 Z17 1)⟩,⟨Z899,Z4940,Z899,Z899⟩,⟨Z1833,(R (R Z5504 u91 91) u117 117),Z1833,Z1833⟩,⟨Z2858,Z6811,Z2858,Z2858⟩⟩,⟨⟨Z269,Z4510,(R Z7597 u98 98),Z269⟩,⟨(R u94 Z1119 94),(R Z5047 u117 117),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2053,Z5642,Z2053,Z2053⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6891 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4773 u12 12) u76 76),(R (R Z7759 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R u94 Z1320 94),Z5300,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5743 u117 117),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3491,Z7037,Z3491,Z3491⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4843 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1603,(R Z5408 u117 117),Z1603,Z1603⟩,⟨Z2564,(R Z6721 u28 28),Z2564,Z2564⟩,⟨(R (R Z3982 u12 12) u76 76),Z7220,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R Z7462 u98 98),(R u65 Z34 65)⟩,⟨Z943,(R Z4961 u91 91),Z943,Z943⟩,⟨Z1893,Z5529,Z1893,Z1893⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6830,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4635 u117 117),(R Z7630 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R Z5204 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,Z5661,Z2140,Z2140⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z486,(R (R Z4791 u12 12) u76 76),(R Z7780 u116 116),Z486⟩,⟨(R (R Z1443 u76 76) u91 91),Z5328,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2405,Z5782,Z2405,Z2405⟩,⟨Z3606,(R Z7072 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4861 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z5432 u91 91),Z1649,Z1649⟩,⟨Z2623,(R Z6743 u104 104),Z2623,Z2623⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7265 u98 98),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4352 u91 91),Z7506,(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4997,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5578,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z6852,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4688,(R Z7668 u104 104),(R u71 Z329 71)⟩,⟨(R Z1208 u20 20),Z5237,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2202 43),(R Z5689 u117 117),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3378,Z6950,Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R (R Z4808 u12 12) u76 76) u91 91),(R (R Z7808 u98 98) u104 104),Z618⟩,⟨Z1490,Z5357,Z1490,Z1490⟩,⟨(R Z2450 u107 107),(R Z5839 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3670,Z7107,Z3670,Z3670⟩⟩,⟨⟨Z800,(R (R (R Z4885 u12 12) u76 76) u117 117),Z800,Z800⟩,⟨Z1729,(R Z5451 u91 91),Z1729,Z1729⟩,⟨(R Z2664 u116 116),Z6764,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7299 u98 98),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4420,(R Z7568 u28 28),(R u84 Z183 84)⟩,⟨(R Z1075 u117 117),Z5018,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1993 7),Z5602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6869 u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4738 u12 12) u76 76),(R Z7735 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5706,Z2259,Z2259⟩,⟨Z3427,(R (R Z6993 u28 28) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z4825 u12 12) u76 76),(R Z7828 u116 116),Z654⟩,⟨Z1558,Z5380,Z1558,Z1558⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5861,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3799,(R (R Z7150 u98 98) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4901 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5483 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6785 u98 98),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4100,(R (R Z7372 u98 98) u104 104),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4263,(R Z7442 u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z4945,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨Z2869,Z6815,Z2869,Z2869⟩⟩,⟨⟨Z289,Z4544,Z7604,Z289⟩,⟨(R u7 Z1135 7),(R Z5052 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5647 u117 117),Z2083,Z2083⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6895,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z440,(R (R Z4778 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),Z440⟩,⟨(R Z1338 u122 122),(R Z5308 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4847 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5414 u117 117),Z1614,Z1614⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6726 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7242,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4321 u91 91),(R (R Z7466 u98 98) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z4967,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z5537,Z1899,Z1899⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6836,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R Z7641 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5210 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5667,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4795 u12 12) u76 76) u117 117),(R (R Z7789 u104 104) u116 116),(R Z490 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5340,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2412 43),Z5787,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3632,Z7076,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4865 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5437 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u179 179),Z6749,(R Z2637 u179 179),(R Z2637 u179 179)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7276 u116 116),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4368 u91 91),Z7516,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z5584,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z6856 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4704,(R (R Z7692 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),Z5247,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z5694 u117 117),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R (R Z4812 u12 12) u76 76) u91 91),(R (R Z7813 u98 98) u116 116),Z629⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5361,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2459,Z5846,Z2459,Z2459⟩,⟨Z3692,(R Z7118 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4889 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1735,(R Z5458 u91 91),Z1735,Z1735⟩,⟨Z2671,Z6768,Z2671,Z2671⟩,⟨(R (R Z4047 u12 12) u76 76),(R Z7305 u116 116),(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,Z7579,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5032 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5611,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6875 u104 104),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4744 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5272,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2282,Z5714,Z2282,Z2282⟩,⟨Z3443,(R (R Z6999 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4830 u12 12) u76 76),(R Z7832 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1566,(R Z5393 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2515 57),Z5868,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,(R Z7161 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z856 65),(R Z4922 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5489 u91 91),Z1821,Z1821⟩,⟨Z2825,Z6793,Z2825,Z2825⟩,⟨Z4191,(R Z7403 u98 98),Z4191,Z4191⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33650 ok33650)
