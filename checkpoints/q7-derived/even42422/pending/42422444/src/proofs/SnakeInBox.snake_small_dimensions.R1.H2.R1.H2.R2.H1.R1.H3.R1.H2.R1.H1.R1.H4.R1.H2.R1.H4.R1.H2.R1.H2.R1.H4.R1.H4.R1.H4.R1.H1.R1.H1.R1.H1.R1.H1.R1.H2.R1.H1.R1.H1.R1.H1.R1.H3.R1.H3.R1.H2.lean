import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 1044953870872936470) (lf 90117)) (node (lf 11476967587) (lf 136349911810076) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077023240) (lf 123151745450056) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2023651) (lf 14497021960) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1105974) (lf 1071953475719790624) (lf 1269899)) (node (lf 103915728511141) (lf 136350985551916) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470535) (lf 134703462531080) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708850118846) (lf 7305604284502109274124) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14161207443) (lf 125351036895243) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 16644571321) (lf 139653278580836) (lf 16644571321) (lf 16644571321)) (node (lf 6913024067) (lf 1103509463866605616) (lf 6913024067) (lf 6913024067)) (node (lf 3490077) (lf 1071933684510867468) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 1144037459110920203) (lf 1044949475108126800) (lf 120407060603027)) (node (lf 141300197744825) (lf 139646433034294) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032777) (lf 882787994900283400) (lf 8121032777) (lf 8121032777)) (node (lf 3408201) (lf 909808494898135060) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597573) (lf 9060401163) (lf 7453250302382673575962) (lf 1597573)) (node (lf 1026915284114751620) (lf 1026906483658768412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027366541) (lf 1144037459110920264) (lf 14027366541) (lf 14027366541)) (node (lf 8523800631) (lf 909835981346619400) (lf 8523800631) (lf 8523800631))) (node (node (lf 647185) (lf 14630469643) (lf 118760543928352) (lf 647185)) (node (lf 7449468971) (lf 12482953274) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1044912086343483404) (lf 3260675) (lf 3260675))) (node (node (lf 702645114753925252) (lf 105562176553024) (lf 1044936280029069354) (lf 702645114753925252)) (node (lf 105015911276715) (lf 8412553061706957799468) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134568226422340206628) (lf 118760544362566) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162411) (lf 6272586620770541846548) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 94568200896536) (lf 972886384317087812) (lf 1279038238836817932)) (node (lf 6644359235) (lf 1026943867054456886) (lf 6644359235) (lf 6644359235)) (node (lf 893029) (lf 90162369658888) (lf 893029) (lf 893029)) (node (lf 3359063) (lf 101165136347158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 83571944112152) (lf 8560172040397571784730) (lf 4630585349)) (node (lf 1035923583015338118) (lf 85767678918684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1144039658134208596) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456441) (lf 666609712812425228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 837764092583575559) (lf 8560081973902582349860) (lf 1433759)) (node (lf 4362477613) (lf 688200) (lf 4362477613) (lf 4362477613)) (node (lf 1810651) (lf 12349038624) (lf 1810651) (lf 1810651)) (node (lf 3178765) (lf 8560054939110678544396) (lf 3178765) (lf 3178765))) (node (node (lf 87421443301523) (lf 139646433034251) (lf 7674728336952530599984) (lf 87421443301523)) (node (lf 1564735) (lf 1144008871808499756) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 792710503452475400) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506485) (lf 1044916484389994516) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 8486276976612030644248) (lf 1044953874094161990) (lf 4228128799)) (node (lf 11953940559313576148996) (lf 981886979388637242) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773452463) (lf 118758261948424) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375461) (lf 972868789043773462) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 864776894657298443) (lf 936838887815544864) (lf 581639)) (node (lf 26941055131661) (lf 8486484144393913319452) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 9371972930014716657754) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105589) (lf 6124994649384040972300) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 1116987274916986924) (lf 7305703377987562766374) (lf 14026940557)) (node (lf 3959873587) (lf 15033172054) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424395685918) (lf 1103512761596231716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 125353386082390) (lf 1071961177267748926) (lf 119309428007061)) (node (lf 140200551866543) (lf 1026922976333217846) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 855765297221763080) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408193) (lf 855785094202769428) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 981868287690981400) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177349128326) (lf 1026926274868215872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657384043480219696) (lf 909820588183601160) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3391859) (lf 7305793441184017317910) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548871) (lf 3359103) (lf 855768595756744730) (lf 548871)) (node (lf 12013854883) (lf 774704902646890524) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 119852807929928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 882809985133166600) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 12483387450) (lf 114361557975072) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 589878) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65427317907479) (lf 134704133701640) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249067257) (lf 693631314737446924) (lf 17249067257) (lf 17249067257))) (node (node (lf 1220629) (lf 139646432886795) (lf 891803991993270310) (lf 1220629)) (node (lf 1531963) (lf 837764092583657516) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 14497022075) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 6051207677487115059220) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 130856380727406) (lf 6862900449933387776138)) (node (lf 869299194305118384) (lf 126450682986550) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638249700) (lf 118757322309640) (lf 15638249700) (lf 15638249700)) (node (lf 3195211) (lf 118757188681748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 702645106632753163) (lf 7453277323980437848090) (lf 1597575)) (node (lf 30239724199971) (lf 7084387479601361141788) (lf 30239724199971) (lf 30239724199971)) (node (lf 114362766885004) (lf 119852807929940) (lf 114362766885004) (lf 114362766885004)) (node (lf 17114800375) (lf 1044943972181000200) (lf 17114800375) (lf 17114800375))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 1044949469739221024) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844703002650) (lf 891794098334777364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935))) (node (node (lf 85772108734596) (lf 105558888153099) (lf 7674737340853250474026) (lf 85772108734596)) (node (lf 855787295844221098) (lf 8043645201829859950636) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108474179749) (lf 1103509466014089296) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 7674539170375017906196) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 10201137176) (lf 8560199085085080240196) (lf 103914386186381)) (node (lf 14161584323) (lf 1144040757645852726) (lf 14161584323) (lf 14161584323)) (node (lf 8523735143) (lf 12348293128) (lf 8523735143) (lf 8523735143)) (node (lf 3359067) (lf 936831191234117654) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 1026904286984699928) (lf 972888580521803802) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1035913683047874588) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 1026940568519524438) (lf 14027448519) (lf 14027448519)) (node (lf 141303956054201) (lf 6493920523659648335884) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 94567060373548) (lf 936849888569327652) (lf 1187857)) (node (lf 106114751766673) (lf 15301640264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810589) (lf 134704133701664) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 7674638245168773726220) (lf 3293453) (lf 3293453))) (node (node (lf 86871620378758) (lf 119852807913483) (lf 7674755358550294872112) (lf 86871620378758)) (node (lf 69823350956087) (lf 8265123224305089069100) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108608643271) (lf 909804095508938760) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424567) (lf 972867689397911572) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 1008889885857595416) (lf 8560226109981379395658) (lf 6375596059)) (node (lf 1630279) (lf 1116994970223018042) (lf 1630279) (lf 1630279)) (node (lf 7449976881) (lf 101166210138120) (lf 7449976881) (lf 7449976881)) (node (lf 3506533) (lf 7305703369191469744150) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40133852209157) (lf 85767544340491) (lf 882796790993436704) (lf 40133852209157)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 7305586270103599759372) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 105557411676171) (lf 891813892429758502) (lf 1543675923)) (node (lf 20669939748) (lf 17046683734) (lf 20669939748) (lf 20669939748)) (node (lf 193520556818512) (lf 1103489671985922086) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408153) (lf 972886380558991372) (lf 3408153) (lf 3408153))) (node (node (lf 118759605084310) (lf 136347495612427) (lf 118760410644548) (lf 118759605084310)) (node (lf 1144019871287689374) (lf 105558888153142) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9076843046387410583718) (lf 936830091722391560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 118759605043220) (lf 3522881) (lf 3522881))) (node (node (lf 87046200935750735069642768) (lf 9371972893730832941080) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 981890277923536960) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 855780690384781320) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 882787996645490710) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 6272631660065350516762) (lf 286739)) (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 139646433149000) (lf 14698537163) (lf 14698537163)) (node (lf 2007269) (lf 118760006991880) (lf 2007269) (lf 2007269))) (node (node (lf 10537279629) (lf 589835) (lf 891817184522125344) (lf 10537279629)) (node (lf 846773498580074636) (lf 15033172022) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104419007622332438) (lf 134705744510984) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 765688905285763084) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704458261) (lf 102260219002891) (lf 8560226090190170095654) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 981879282806997036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 1103490773108179006) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 828744804740546580) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 6346382606463792283672) (lf 882809986878046270) (lf 8043618172539877081226)) (node (lf 1153027620231119024) (lf 123151745466422) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040878251) (lf 747682203089190920) (lf 16040878251) (lf 16040878251)) (node (lf 3178833) (lf 828747003898052630) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 774702701744422923) (lf 882806692369694746) (lf 1335443)) (node (lf 10847144907794593103878) (lf 9150422815860589019164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 136347495612500) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 118761215098888) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 15435874315) (lf 130856380121120) (lf 1433745)) (node (lf 11745452199) (lf 12885590080) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 1103489670912180246) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 7231871351402665394188) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 1026926274868150283) (lf 891813893100847152) (lf 47830836387863)) (node (lf 855786745484361882) (lf 981879282807144492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099004218327990436) (lf 127557845344360) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522861) (lf 792714901499150356) (lf 3522861) (lf 3522861))) (node (node (lf 990878240020267148) (lf 123155503644696) (lf 118760409907268) (lf 990878240020267148)) (node (lf 15235342531) (lf 8043645209526441345082) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291535) (lf 111055640723464) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539291) (lf 7305649325995941199894) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 8560226083593100328986) (lf 13221601413)) (node (lf 11611234467) (lf 1026906483659014172) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 1117015860944044118) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 7305577262904345001996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957261) (lf 94563771711499) (lf 7674737337554715590692) (lf 5435957261)) (node (lf 864788446912544912) (lf 704596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690001999) (lf 1103473179177041956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 136347495596043) (lf 1044953872617766960) (lf 13745439023113)) (node (lf 69823216672799) (lf 8412724198492798189612) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 1044912086343319560) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 7231871355800711905300) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 864774696976515096) (lf 1044949469739335760) (lf 10671579287)) (node (lf 56630151028807) (lf 1144016568389910586) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315726417) (lf 909818389160312840) (lf 7315726417) (lf 7315726417)) (node (lf 3285391) (lf 882806692101259286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 981870486713761803) (lf 891806189405683744) (lf 9740205138888510980100)) (node (lf 11068532859376786292748) (lf 105564659515436) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 82471626653704) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 675616916227932172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422740499) (lf 5637586955) (lf 101166210596902) (lf 3422740499)) (node (lf 30239992635415) (lf 136354072559706) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345441489) (lf 1103509463195516966) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195163) (lf 909804096851623948) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 936857586492899398) (lf 50031738740763)) (node (lf 1581121) (lf 1116998268757737526) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 1071938082556772360) (lf 7047274597) (lf 7047274597)) (node (lf 3195205) (lf 972885281584218132) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 105563585773596) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 9150566950839874437184) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 936845484885409800) (lf 811091) (lf 811091)) (node (lf 3473785) (lf 972886381230080022) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 1105931) (lf 7305658335394219212826) (lf 1106053)) (node (lf 125905692565667) (lf 85767544553500) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027415693) (lf 1117012562409111624) (lf 14027415693) (lf 14027415693)) (node (lf 8121147479) (lf 936856480001851400) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 688139) (lf 107758448312352) (lf 11610988677)) (node (lf 4228259887) (lf 17046683702) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 1103490769752735756) (lf 136354476007576) (lf 136354476007576)) (node (lf 3187075) (lf 891789696731185164) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217803) (lf 1044926379995152422) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 837764094328520748) (lf 105016045559979) (lf 105016045559979)) (node (lf 59930162520133) (lf 1103496271069052996) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211559) (lf 972859992816402452) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 972886383914434622) (lf 15944730714125)) (node (lf 5033730115) (lf 139646433148982) (lf 5033730115) (lf 5033730115)) (node (lf 15973761194) (lf 891797393312530440) (lf 15973761194) (lf 15973761194)) (node (lf 3391829) (lf 693636812295585814) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 83571943997464) (lf 101165405290522) (lf 1089541)) (node (lf 95668720124038) (lf 8043645193033766928412) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449747535) (lf 1117012562409111636) (lf 7449747535) (lf 7449747535)) (node (lf 25233924200) (lf 127557845188616) (lf 25233924200) (lf 25233924200))) (node (node (lf 1695883) (lf 16644137080) (lf 828759099465662500) (lf 1695883)) (node (lf 16040452263) (lf 125357211287616) (lf 16040452263) (lf 16040452263)) (node (lf 120960977551514) (lf 1103509462121775126) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227913) (lf 8560036924712169029644) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 119852807815179) (lf 1044936280431722544) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 981879282807242796) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 693631310173929480) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 891794094777696276) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651824268) (lf 139648178307096) (lf 972891882009526342) (lf 990895282651824268)) (node (lf 46734143692867) (lf 102260219117626) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911055) (lf 127550328406024) (lf 16040911055) (lf 16040911055)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 765702099425329184) (lf 1105927)) (node (lf 12550758563) (lf 1026906483659030556) (lf 12550758563) (lf 12550758563)) (node (lf 6510223433) (lf 8412724223781565628506) (lf 6510223433) (lf 6510223433)) (node (lf 1007707) (lf 666609716973174796) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 1008900880973791243) (lf 118758262423588) (lf 3288604689)) (node (lf 450611) (lf 15435874388) (lf 450611) (lf 450611)) (node (lf 69825364451407) (lf 1103496268921569316) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 7305766414088694906892) (lf 3195157) (lf 3195157))) (node (node (lf 1261025489527685128) (lf 119852807929867) (lf 936853188446388286) (lf 1261025489527685128)) (node (lf 106115691405471) (lf 102259413696566) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526567) (lf 738671705165299720) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162431) (lf 765693306822017044) (lf 3162431) (lf 3162431))) (node (node (lf 35736342749213) (lf 981868287690965016) (lf 1071984262045827166) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 9371972912422530613306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657385143260479568) (lf 1044926379994693640) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3441009) (lf 118759605059606) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 1116978478555529244) (lf 891809487940616224) (lf 221195)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647172) (lf 134701985955848) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358953199) (lf 6272586616372495335436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013707411) (lf 9328836662) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140752589652176) (lf 1103489672657010736) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375389) (lf 8560226075896518934540) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769747) (lf 1026943867054456843) (lf 1071965575314260038) (lf 87421711769747)) (node (lf 175926222913568) (lf 123151745351734) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 747680004065902600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 972886381095862292) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 119857237147676) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 9371981922920320254016) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 107764488110088) (lf 2023669) (lf 2023669)) (node (lf 3219847) (lf 972891878788300822) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 738675003700281370) (lf 155653)) (node (lf 12013838499) (lf 139648446742556) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 125351037141064) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 12348801032) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 442379) (lf 104465953177632) (lf 1400971)) (node (lf 97318390243469) (lf 139649520484396) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 108859906113544) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754603131070) (lf 7453178237092054122508) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12013756563) (lf 125353654517814) (lf 7453376409769309945894) (lf 12013756563)) (node (lf 16644513944) (lf 136354877866086) (lf 16644513944) (lf 16644513944)) (node (lf 6913024035) (lf 107764488560708) (lf 6913024035) (lf 6913024035)) (node (lf 3522845) (lf 8781695091172493295628) (lf 3522845) (lf 3522845))) (node (node (lf 120409073885339) (lf 1117018059967332363) (lf 1071971072872398928) (lf 120409073885339)) (node (lf 141300197744817) (lf 5772050486) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835916005) (lf 891795194289242120) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424585) (lf 972891878654083092) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138823) (lf 123154362793995) (lf 7674611231267590848538) (lf 1138823)) (node (lf 125355399856260) (lf 1035913683047727132) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832771213) (lf 1117018059967332424) (lf 14832771213) (lf 14832771213)) (node (lf 7986798679) (lf 936857579513495560) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 15033491552) (lf 1044943972181000224) (lf 385035)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 101165002874900) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293443) (lf 1071933684510359564) (lf 3293443) (lf 3293443))) (node (node (lf 85772108734610) (lf 105562176651328) (lf 7453340383171314171946) (lf 85772108734610)) (node (lf 105015911276699) (lf 8486340038001930223660) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134568226422339960868) (lf 1103509465343000646) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3195179) (lf 828747003763834900) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 10200989720) (lf 891820484667686980) (lf 1279039888305586188)) (node (lf 97322144410151951708749891) (lf 1035953265466703926) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 892973) (lf 91262015504392) (lf 892973) (lf 892973)) (node (lf 3408215) (lf 855766396733489174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 981868287690473483) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 1400875) (lf 981870486714122268) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1144040757645852756) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 6051198665889813790732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695903) (lf 837764092583575563) (lf 855785095276511268) (lf 1695903)) (node (lf 4362477585) (lf 704584) (lf 4362477585) (lf 4362477585)) (node (lf 14832853149) (lf 134703328296992) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 7231916387398939181068) (lf 3195149) (lf 3195149))) (node (node (lf 711652314142883974) (lf 9060401236) (lf 882802290296651824) (lf 711652314142883974)) (node (lf 35738356244535) (lf 981879282807259180) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 101164465094664) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 828752501322055700) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 83567715991576) (lf 1044943972181196870) (lf 6375612447)) (node (lf 15369543875) (lf 1008908577555513402) (lf 15369543875) (lf 15369543875)) (node (lf 1144045712428351662) (lf 1044925280483049480) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3391845) (lf 7305676347593705472022) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 85766739034123) (lf 1044925280483049504) (lf 1237127)) (node (lf 59926672416811) (lf 8412724189696705167388) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 8486529217773582450784) (lf 15101206735) (lf 15101206735)) (node (lf 2105565) (lf 6493929530858903093260) (lf 2105565) (lf 2105565))) (node (node (lf 14027202705) (lf 1144008871808172043) (lf 7674638259462424887334) (lf 14027202705)) (node (lf 12550824099) (lf 15301640278) (lf 12550824099) (lf 12550824099)) (node (lf 105785658223678075989245982) (lf 1103478676869480486) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277079) (lf 7674728317161321299980) (lf 3277079) (lf 3277079))) (node (node (lf 101165338640532) (lf 125351037157387) (lf 891820490707484740) (lf 101165338640532)) (node (lf 140200551866527) (lf 1035930175722176566) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 882786895388639240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 882806691967041556) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 1035911484024733720) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457193447558) (lf 1116998268757803072) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007735) (lf 936842186350477320) (lf 1007735) (lf 1007735)) (node (lf 3424627) (lf 7453367393773962166294) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 891797393312579610) (lf 155659)) (node (lf 15235080355) (lf 774704903452196892) (lf 15235080355) (lf 15235080355)) (node (lf 1695947) (lf 123151745466440) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 891817184522125320) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 12885426187) (lf 14497021984) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 688182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 114357464334344) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 8559982881516640485388) (lf 17249067233) (lf 17249067233))) (node (node (lf 5704425491) (lf 864793387331960843) (lf 8560181054193896308774) (lf 5704425491)) (node (lf 34638576050203) (lf 94562832269356) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 12349038686) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 6124994653782087483412) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 1144040758250029158) (lf 127555697705054) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 136347495596086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16644907238) (lf 82469680496648) (lf 16644907238) (lf 16644907238)) (node (lf 3244363) (lf 1044953870738718740) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 702645114081869848) (lf 7674638252865355120666) (lf 1204363)) (node (lf 56628540137507) (lf 837755297430192156) (lf 56628540137507) (lf 56628540137507)) (node (lf 120960239353996) (lf 123151745466452) (lf 120960239353996) (lf 120960239353996)) (node (lf 16712130791) (lf 936859778536783880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 15301640203) (lf 1071971067906097184) (lf 1187979)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 12765696389844702937114) (lf 936830094608564244) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 7674584201973245181964) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1044953872215113770) (lf 1237015)) (node (lf 855787295844221082) (lf 8412580083304722071596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099005867797004484) (lf 1103512764549021776) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391789) (lf 693635712783958036) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 10201235480) (lf 972891881875308612) (lf 121506572230797)) (node (lf 15235326147) (lf 1144050653250650166) (lf 15235326147) (lf 15235326147)) (node (lf 7449927727) (lf 104457765650440) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 118757322391574) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 1035911486239457304) (lf 8560199061995336056858) (lf 4630683653)) (node (lf 102816082665643) (lf 1116978477548503068) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 1035947767908483158) (lf 16040730831) (lf 16040730831)) (node (lf 136904835801273) (lf 828743704692031500) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 94563637493771) (lf 101166076379172) (lf 1140957193)) (node (lf 864788446912544912) (lf 15435874376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 16443441184) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 792710506539778060) (lf 3326221) (lf 3326221))) (node (node (lf 86871553228934) (lf 125351037141003) (lf 972891880533131312) (lf 86871553228934)) (node (lf 69823350956079) (lf 8412697176895033917484) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108608643239) (lf 936825693675814920) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522871) (lf 738671709057744916) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 1026904284635512856) (lf 118761215213648) (lf 4228112407)) (node (lf 47833655337027) (lf 1144016568389894202) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449944145) (lf 855775192826560520) (lf 7449944145) (lf 7449944145)) (node (lf 3359079) (lf 7674638250666331865110) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40133852274697) (lf 85771235786780) (lf 891803990382395424) (lf 40133852274697)) (node (lf 59926672416781) (lf 9371981903129110954012) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 134699569741832) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7453160222693544607756) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 105562444922934) (lf 909828290939273254) (lf 1812111379)) (node (lf 20669939732) (lf 123159932829786) (lf 20669939732) (lf 20669939732)) (node (lf 193520556818464) (lf 1103490771497566246) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490073) (lf 891789698342109196) (lf 3490073) (lf 3490073))) (node (node (lf 118759605084308) (lf 139647037456470) (lf 107764488323140) (lf 118759605084308)) (node (lf 9371810785588751483038) (lf 981890277923356726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266164902) (lf 118757188075528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 7305766418486741418004) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 94568469331996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259987013) (lf 1026926274868330560) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007715) (lf 882802288551657480) (lf 1007715) (lf 1007715)) (node (lf 3408249) (lf 8560172038198548529174) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 6493992588950267789338) (lf 548883)) (node (lf 1351717) (lf 837755296490635292) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1008926169741606984) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 104459913379848) (lf 2023543) (lf 2023543))) (node (node (lf 11611021453) (lf 1138760) (lf 1044939574134423584) (lf 11611021453)) (node (lf 1433647) (lf 15301640246) (lf 1433647) (lf 1433647)) (node (lf 136904298930329) (lf 1103463281961631756) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248821441) (lf 792710503452639244) (lf 17248821441) (lf 17248821441))) (node (node (lf 46731190509573) (lf 102263910203450) (lf 8781587019075087368230) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 1026915279751790636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859779) (lf 118760007491646) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 7231799298206673846292) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 702645108377616408) (lf 8560172060188781084734) (lf 1286173)) (node (lf 1153027620096901296) (lf 125351037157430) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040681643) (lf 792718200033984520) (lf 16040681643) (lf 16040681643)) (node (lf 3211601) (lf 7231817313704694988822) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 837753102634795032) (lf 891813891624452122) (lf 1597587)) (node (lf 10847144912193109417990) (lf 9371783744745506291740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 1008926169741606996) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 114355518177288) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695889) (lf 15436177510) (lf 1071984262045827104) (lf 1695889)) (node (lf 12819226795) (lf 12885606464) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 1103490770423824406) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7305658327697637818380) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 1035933476472012864) (lf 936849889374634032) (lf 47832447000599)) (node (lf 12953559227) (lf 1026915279751938092) (lf 12953559227) (lf 12953559227)) (node (lf 1099005867796758692) (lf 1103512766159634536) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178801) (lf 101165002129428) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651873428) (lf 125354526933016) (lf 1044953873959944260) (lf 990895282651873428)) (node (lf 14161633475) (lf 8412580091001303466042) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291503) (lf 114354578259976) (lf 69826438291503) (lf 69826438291503)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 8781587012478017601562) (lf 11074183301)) (node (lf 12550774955) (lf 1035913683047972892) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 1144039658134208598) (lf 1712209) (lf 1712209)) (node (lf 9187586568371679461560) (lf 7453151215494289850380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214731785) (lf 981879282806915083) (lf 972886382169604132) (lf 2214731785)) (node (lf 105564995960976) (lf 14630469716) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701911) (lf 1103478676735262756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 118759604977676) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 136348770959444) (lf 1071975470382039088) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805324288199) (lf 675621309442588680) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 7305658332095684329492) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 8781695128555888640080) (lf 12819095707)) (node (lf 56630687899719) (lf 8412697184591615311930) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726385) (lf 936839987327189000) (lf 7315726385) (lf 7315726385)) (node (lf 3309935) (lf 891813891356016662) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143287027277830) (lf 1008892087498440732) (lf 1044928579017981984) (lf 9740205143287027277830)) (node (lf 11068532857727317475340) (lf 11543314476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 16441933832) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 8559964867118130970636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570224147) (lf 9328820278) (lf 1044936279760633894) (lf 5570224147)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (node (lf 1153045214430691536) (lf 1103478677137915946) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244315) (lf 8560199054298754662412) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 118760544862278) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 5637734454) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 693636807732150280) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 882786897133862932) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 10469572636) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 8412724209487914467392) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 118759067353096) (lf 811059) (lf 811059)) (node (lf 3506553) (lf 891795195900248086) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 9060139019) (lf 7453232287984164061210) (lf 1138821)) (node (lf 125905692565637) (lf 85767678771228) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832722117) (lf 1144034160575987784) (lf 14832722117) (lf 14832722117)) (node (lf 8121147447) (lf 118760409694216) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611119757) (lf 1106006) (lf 1044942872669356064) (lf 11611119757)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (node (lf 16644776088) (lf 1103509461450686476) (lf 16644776088) (lf 16644776088)) (node (lf 3195139) (lf 909804095509102604) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657363) (lf 1035930177937129530) (lf 1071947978162028582) (lf 86321931657363)) (node (lf 105016045559963) (lf 837764094462738476) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 1103509465208782916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 675621314274443284) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 8412417942723020161048) (lf 936853182406590526) (lf 18143888187405)) (node (lf 6644342851) (lf 1008926169741606966) (lf 6644342851) (lf 6644342851)) (node (lf 15973564586) (lf 909811792090447880) (lf 15973564586) (lf 15973564586)) (node (lf 3424597) (lf 738672804677025814) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 83571944095768) (lf 7453340374375221149722) (lf 872488965)) (node (lf 1035923583015338118) (lf 8412580074508629049372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1144034160575987796) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 127550328913928) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302663) (lf 17046683659) (lf 7231916400593078714404) (lf 1302663)) (node (lf 16040583343) (lf 126456722931776) (lf 16040583343) (lf 16040583343)) (node (lf 990912328639266970) (lf 101165405528090) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 8781397853597086302220) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 123154362794056) (lf 7305766433879904206896) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 1026915279752036396) (lf 12953559197) (lf 12953559197)) (node (lf 57731273252903) (lf 76967961526280) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 936830091722489876) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 774702704428941336) (lf 8560226107782356140102) (lf 1302559)) (node (lf 55531042054213) (lf 1026922976333332538) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 792723697592205320) (lf 16040911023) (lf 16040911023)) (node (lf 3440993) (lf 7231871356900223533078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 85765531074567) (lf 792723697592205344) (lf 73735)) (node (lf 6862972516324592599178) (lf 1035913683047989276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 8486511200076538052698) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007675) (lf 8559955859918876213260) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 1044953871812460580) (lf 5436088337)) (node (lf 483379) (lf 16643981396) (lf 483379) (lf 483379)) (node (lf 69825364418639) (lf 134704671260708) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 7453340366678639755276) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 119856096297046) (lf 118760007991358) (lf 101715094462613)) (node (lf 140200686117051) (lf 102260219002934) (lf 140200686117051) (lf 140200686117051)) (node (lf 127008828350631) (lf 747678904554258440) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 7231916391796985692180) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 1026904284635758616) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 9371981919621785370682) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1657385143260479536) (lf 792726996127137800) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3457393) (lf 101165136855062) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 1116978477548142603) (lf 936845484885409824) (lf 352267)) (node (lf 103915460059301) (lf 123156845821996) (lf 103915460059301) (lf 103915460059301)) (node (lf 186922681647124) (lf 16443179016) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358887615) (lf 6493947545257412608012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161191059) (lf 119852807667723) (lf 7674728331454972461094) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 139653010145376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589619408) (lf 1103490772168654896) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391773) (lf 8781587004781436207116) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 1035951068658057312) (lf 118760813297738) (lf 102815008792731)) (node (lf 106115691421881) (lf 125351037042742) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032805) (lf 765694402843820040) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 891794096388620308) (lf 3260743) (lf 3260743))) (node (node (lf 3422871587) (lf 123155772080156) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 9372062987713613070400) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 108863999754248) (lf 2007267) (lf 2007267)) (node (lf 3375485) (lf 936831192174034966) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 765696601867157530) (lf 286725)) (node (lf 15235063971) (lf 774704901438930972) (lf 15235063971) (lf 15235063971)) (node (lf 1486230763019452426) (lf 126450682986568) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023603) (lf 127555697704968) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 1138742) (lf 107764488110112) (lf 1663115)) (node (lf 103915728511117) (lf 12482723894) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 134703730999304) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754603065534) (lf 7674539165976971395084) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14161240211) (lf 126452897726518) (lf 7674737338654227218470) (lf 14161240211)) (node (lf 136352328261784) (lf 139653412798566) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504023779) (lf 108864000188486) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 1117018061242564708) (lf 14497022046) (lf 102815008776339)) (node (lf 106115557171377) (lf 119852807913526) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093924) (lf 909809593067159560) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457353) (lf 936830092662407188) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 136348502523915) (lf 765696605356900378) (lf 1204359)) (node (lf 125355869642884) (lf 1116978477548355612) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832672909) (lf 1117019159478976584) (lf 14832672909) (lf 14832672909)) (node (lf 7986798647) (lf 118760543928328) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 15033171979) (lf 936859778536783904) (lf 385055)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1103489670777962516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 105558753935371) (lf 855777393997496362) (lf 83572884127876)) (node (lf 105015911211163) (lf 9371783753541599313964) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425541) (lf 1103509465611436106) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 7010456383720266088468) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 102264782405656) (lf 8560181070686570725444) (lf 86322065875085)) (node (lf 13356277955) (lf 1117018059967332406) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 93461307195400) (lf 7315693613) (lf 7315693613)) (node (lf 3424599) (lf 882787994900365334) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 981868290979348504) (lf 7674737332057157451802) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1008892084880998428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1144050653250650196) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185305) (lf 6124985642184786214924) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695919) (lf 864785690750451723) (lf 882806693040783396) (lf 1695919)) (node (lf 11215908654132681342992) (lf 14630469704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843421) (lf 134703462531104) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 5772050443) (lf 7674737344151785357360) (lf 711652314142883974)) (node (lf 35738356244527) (lf 1026915279752052780) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 882782497342062600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 83568521297944) (lf 1071965570348073030) (lf 2080595991)) (node (lf 15369543813) (lf 1026922976333430842) (lf 15369543813) (lf 15369543813)) (node (lf 7449976937) (lf 765703198936973320) (lf 7449976937) (lf 7449976937)) (node (lf 3424613) (lf 828759098526138390) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 85771235688476) (lf 792724797103849504) (lf 1368199)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 9371972933313251541088) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 7010438364923710062604) (lf 2105533) (lf 2105533))) (node (node (lf 114361021636748) (lf 102258474139659) (lf 855785095410728998) (lf 114361021636748)) (node (lf 12550824083) (lf 15435874390) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7453376395475658784780) (lf 3293463) (lf 3293463))) (node (node (lf 118757524684948) (lf 126452897726550) (lf 909834889216999492) (lf 118757524684948)) (node (lf 864796144299262110) (lf 1116994970222805046) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394278) (lf 891794094777597960) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 891813891221798932) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293649) (lf 1143997876692238360) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663250566) (lf 1026926274868314176) (lf 126457663250566) (lf 126457663250566)) (node (lf 974947) (lf 118758664650760) (lf 974947) (lf 974947)) (node (lf 3506547) (lf 7674728322658879438870) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 909811792090497050) (lf 286731)) (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 1663171) (lf 125351037157448) (lf 1663171) (lf 1663171)) (node (lf 1108019663920054450) (lf 909831583300042760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9887652990688889487364) (lf 12886040640) (lf 12348801056) (lf 9887652990688889487364)) (node (lf 846773498580123788) (lf 704566) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672326) (lf 16443441160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067201) (lf 8781343810401557757964) (lf 17249067201) (lf 17249067201))) (node (node (lf 1946361877) (lf 102263641669690) (lf 972891879862042662) (lf 1946361877)) (node (lf 32439015923739) (lf 94563637575724) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892579) (lf 134705745166440) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 6272568606372032331796) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539944263818) (lf 1144050653854679160) (lf 1071984267011932264) (lf 8043618172539944263818)) (node (lf 1153027620231151800) (lf 139646433132598) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16644907236) (lf 1044917583901540360) (lf 16644907236) (lf 16644907236)) (node (lf 3260747) (lf 1044916484390502420) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 10201653272) (lf 792718203121172506) (lf 1335435)) (node (lf 56628540203047) (lf 8043618171436002656284) (lf 56628540203047) (lf 56628540203047)) (node (lf 120959836651660) (lf 125351037157460) (lf 120959836651660) (lf 120959836651660)) (node (lf 17114783975) (lf 111056983244808) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187975) (lf 15301959780) (lf 14496284704) (lf 1187975)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (node (lf 12765696388194831515674) (lf 1103509461987557396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 6272640659568023879692) (lf 3482023) (lf 3482023))) (node (node (lf 30238247673875) (lf 1008911876090232843) (lf 855785096081817648) (lf 30238247673875)) (node (lf 855787295844155546) (lf 94563637723180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1099005867797004452) (lf 14496522334) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440941) (lf 8559982885914686996500) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 10201251864) (lf 936856480941473860) (lf 103914386137229)) (node (lf 13624729795) (lf 864793388674187322) (lf 13624729795) (lf 13624729795)) (node (lf 8523735119) (lf 107756703186952) (lf 8523735119) (lf 8523735119)) (node (lf 3440987) (lf 82469680578582) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 972891879056736282) (lf 10000375941)) (node (lf 11745468587) (lf 85767679016988) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 1026943867054456918) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360920) (lf 7010429357724455305228) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731789) (lf 94567328809004) (lf 1044936279626416164) (lf 2214731789)) (node (lf 105564995961004) (lf 16643981384) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690034767) (lf 134705744511008) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 126452897726548) (lf 8560226095687728234544) (lf 1253401)) (node (lf 69823216705591) (lf 8486484153190006341676) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 118756651139080) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 8560027921910960783380) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 1035911484024471576) (lf 1044953874765250640) (lf 6375596055)) (node (lf 56629748359235) (lf 1026922976333447226) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449944113) (lf 882796790993436680) (lf 7449944113) (lf 7449944113)) (node (lf 3424615) (lf 972874286601994262) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9739988966106397196292) (lf 85770967367708) (lf 936839987327189024) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 11543167020) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 134700106678280) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 7674521151578461880332) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5570207763) (lf 9060286518) (lf 936849888703545382) (lf 5570207763)) (node (lf 169328146415636) (lf 125358956118106) (lf 169328146415636) (lf 169328146415636)) (node (lf 193520556703776) (lf 1103496269055787046) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522841) (lf 8560181039900245147660) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 139646433148939) (lf 1044942878038360132) (lf 1269787)) (node (lf 1144019871287591070) (lf 1026926274868150326) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870067985174806694) (lf 81370168852488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359043) (lf 7305793440084505690132) (lf 3359043) (lf 3359043))) (node (node (lf 87046201075363972785569808) (lf 10469425180) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 40136939708425) (lf 1144019866924793920) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 891809487940616200) (lf 1007699) (lf 1007699)) (node (lf 3424633) (lf 7453376400973216923670) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 83571943604235) (lf 7305649328194964455450) (lf 548899)) (node (lf 6778363941) (lf 864776894657511452) (lf 6778363941) (lf 6778363941)) (node (lf 14027415749) (lf 1026940568519524424) (lf 14027415749) (lf 14027415749)) (node (lf 8523817079) (lf 891820483057057800) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 688135) (lf 891820483057057824) (lf 95118293049477)) (node (lf 3288719403) (lf 15435874358) (lf 3288719403) (lf 3288719403)) (node (lf 16644833497) (lf 666609718919331852) (lf 16644833497) (lf 16644833497)) (node (lf 1157564758855778496) (lf 101164465258508) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5704491029) (lf 102260353220619) (lf 118758396641318) (lf 5704491029)) (node (lf 11585104749883086422042) (lf 1035922479140749356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859747) (lf 1103509464806129726) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 7305586274501646270484) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 7084252369413516525592) (lf 7453376422963449479230) (lf 18143888236565)) (node (lf 1597507) (lf 126450683002934) (lf 1597507) (lf 1597507)) (node (lf 15235375275) (lf 101165404733448) (lf 15235375275) (lf 15235375275)) (node (lf 3244369) (lf 7305604289999667413014) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 837753097467133963) (lf 909828290133966874) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 864776895194464284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1026940568519524436) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 1044949469739221000) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302667) (lf 16644104312) (lf 828753601907441700) (lf 1302667)) (node (lf 16040452267) (lf 119859653066816) (lf 16040452267) (lf 16040452267)) (node (lf 120960977617098) (lf 134704671146006) (lf 120960977617098) (lf 120960977617098)) (node (lf 3178761) (lf 7453232280287582666764) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 1116998269764829248) (lf 118759605272624) (lf 47832446984211)) (node (lf 12685107373) (lf 1035922479140896812) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 666609712007053320) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 855765297221861396) (lf 3244337) (lf 3244337))) (node (node (lf 990895282651873420) (lf 126454038577176) (lf 1044942872669569092) (lf 990895282651873420)) (node (lf 15235375299) (lf 8486367067296275890234) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538181550126) (lf 14495776776) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342687) (lf 972867689532129302) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 774704906874748956) (lf 1071941381092261914) (lf 13221666949)) (node (lf 11745452195) (lf 1144000075715477532) (lf 11745452195) (lf 11745452195)) (node (lf 5436465225) (lf 1144040757645852758) (lf 5436465225) (lf 5436465225)) (node (lf 9445854496202495295672) (lf 7674512144379207122956) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 936838888755429412) (lf 3288473609)) (node (lf 105564995944592) (lf 15033172052) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701903) (lf 792723702625468452) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 101164465766412) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 139646433132555) (lf 882809992917844030) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 9372062976718496792620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805324288167) (lf 693635708220506120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 7674593213570546450452) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 83568521445400) (lf 127557845188702) (lf 12819095703)) (node (lf 56630687883331) (lf 9150566947541339553850) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315529777) (lf 118758396182536) (lf 7315529777) (lf 7315529777)) (node (lf 3375473) (lf 909828289865531414) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 1008892084880637963) (lf 101166881308704) (lf 1138699)) (node (lf 11068532859376786243596) (lf 11543412780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 134701180551176) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 8781325796003048243212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 9060401206) (lf 1071957877524906022) (lf 10134659219)) (node (lf 65424633159703) (lf 125359358771296) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709823844560) (lf 1103509463463952426) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277083) (lf 8781559983183671934988) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 108863999950918) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 5771952182) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032807) (lf 82465519747080) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 7453376399873705295892) (lf 3162439) (lf 3162439))) (node (node (lf 3422855203) (lf 10469670940) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874309) (lf 8486529200181396406336) (lf 57729796874309) (lf 57729796874309)) (node (lf 679987) (lf 1044931877552914440) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 8560181045397803286550) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 102263641554955) (lf 6494019610548032061466) (lf 1204357)) (node (lf 94569074278532) (lf 981870486713974812) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624713357) (lf 1026943867054456904) (lf 13624713357) (lf 13624713357)) (node (lf 8523800679) (lf 107758448312328) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 704523) (lf 909835981346619424) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 12482838586) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007576) (lf 1071933685383413772) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227907) (lf 936825693675978764) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657349) (lf 1116994970222805003) (lf 7305703380186586021930) (lf 86321931657349)) (node (lf 103916399648923) (lf 8043618180232095678508) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930162274341) (lf 1103496271203270726) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260711) (lf 8559964871516177481748) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 8486204919017992585240) (lf 1044953873557291070) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1026940568519524406) (lf 5033746499) (lf 5033746499)) (node (lf 15168258218) (lf 936833390257324040) (lf 15168258218) (lf 15168258218)) (node (lf 3490133) (lf 747680004065984534) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 83568521052171) (lf 7305793443383040573466) (lf 1409359877)) (node (lf 126455045701766) (lf 9371810766343270563868) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299993) (lf 5534689831825006821388) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1433735) (lf 94561624227851) (lf 7305703376888051138596) (lf 1433735)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 120410617757850) (lf 1103490770692259866) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 7305676342096147333132) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 123151745351691) (lf 7453340386469849055280) (lf 84023517546408279848181766)) (node (lf 12684992669) (lf 1035922479140995116) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 747674506507681800) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424565) (lf 118757188173844) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 8043555118842196099096) (lf 8781587036667273412678) (lf 2214846491)) (node (lf 46734143692805) (lf 1035930175722291258) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114718415) (lf 101166075904008) (lf 17114718415) (lf 17114718415)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 85765531074571) (lf 855774093314916384) (lf 188423)) (node (lf 1417261) (lf 8265123215508996046876) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8486529214475047567450) (lf 5436416017) (lf 5436416017)) (node (lf 1007725) (lf 8781316788803793485836) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 828755801064947750) (lf 5436219409)) (node (lf 417827) (lf 17046683732) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 1103509463061299236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 7674701295563557027852) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507029) (lf 123154362794070) (lf 104465953439806) (lf 119307280507029)) (node (lf 140200686117039) (lf 102260353220662) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726941351) (lf 792714901499052040) (lf 135805726941351) (lf 135805726941351)) (node (lf 3350935) (lf 7305703368091958116372) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 1035911484024717336) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 9372062984415078187066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657385143260282928) (lf 101166478606344) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3482023) (lf 1044936278686892054) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 11543085063) (lf 118759067353120) (lf 614411)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 12349038600) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388927) (lf 828747003226963980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 123154362794038) (lf 972885282792177702) (lf 10403111059)) (node (lf 136902151184537) (lf 126459138850916) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 1103496269726875696) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 118756651810828) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 1117015861950873696) (lf 118761215950928) (lf 120407194837147)) (node (lf 106115691421873) (lf 126450682888246) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258185) (lf 792716001010696200) (lf 7047258185) (lf 7047258185)) (node (lf 3293511) (lf 8560181044298291658772) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 125354795368476) (lf 6644097059) (lf 6644097059)) (node (lf 12101532530700077023300) (lf 5772050504) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007251) (lf 111063023042568) (lf 2007251) (lf 2007251)) (node (lf 3391869) (lf 8560226081394077073430) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 101165404782618) (lf 548869)) (node (lf 11476983971) (lf 7084324429206577840156) (lf 11476983971) (lf 11476983971)) (node (lf 1486237360290619402) (lf 136347495596104) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1859795) (lf 130854232637448) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 12482723851) (lf 108863999754272) (lf 1155085)) (node (lf 103915460010125) (lf 12885426230) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 111058929401864) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 972862191302819852) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7748434236364146507923) (lf 136348502523958) (lf 972886382303821862) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 139654620758136) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876195) (lf 114361558327376) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 675621310113693716) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 1144039658134208523) (lf 127557845844072) (lf 120409073868947)) (node (lf 141300197695665) (lf 125351037141046) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093924) (lf 936831191234035720) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 8560226080294565445652) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 702645113813434392) (lf 7305703371390492999706) (lf 1335431)) (node (lf 1368103) (lf 1144000075715231772) (lf 1368103) (lf 1368103)) (node (lf 120960239354052) (lf 1144040757645852744) (lf 120960239354052) (lf 120960239354052)) (node (lf 7986667575) (lf 108857959956488) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 15033524320) (lf 118761215098912) (lf 647215)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844703002698) (lf 1103490770289606676) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326211) (lf 6493992581253686394892) (lf 3326211) (lf 3326211))) (node (node (lf 85771907383428) (lf 105562176667712) (lf 7453376411968333201450) (lf 85771907383428)) (node (lf 102816351084699) (lf 864785691287486508) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425509) (lf 118761215451216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260715) (lf 7305604288900155785236) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 105563317338136) (lf 7674755369545411149892) (lf 103914386186389)) (node (lf 13624713411) (lf 1144039658134208566) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 96760244731912) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 891795194289324054) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 1008889888475185176) (lf 972886381498515482) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1026906483658915868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 1008926169741606998) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 6272559594774731063308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574581133446) (lf 94563637493767) (lf 891813892295540772) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 15033172040) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304989) (lf 108859906113568) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 7453277316283856453644) (lf 3260685) (lf 3260685))) (node (node (lf 83573018345606) (lf 9328836692) (lf 972886382974910512) (lf 83573018345606)) (node (lf 69823350956091) (lf 1035922479141011500) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777123) (lf 891789696731021320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408183) (lf 7674584206371291693076) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 83568655515672) (lf 936859779476357194) (lf 4228112411)) (node (lf 125357547602052) (lf 1035930175722389562) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976913) (lf 792724797103849480) (lf 7449976913) (lf 7449976913)) (node (lf 3457381) (lf 7231916392896497319958) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 85770967351324) (lf 101166210138144) (lf 1630343)) (node (lf 59926403964965) (lf 8486529180390187106332) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329751184) (lf 9371981940512506298464) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007261) (lf 7231799293808627335180) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 102263909990454) (lf 882806693175001126) (lf 1204243)) (node (lf 102266595197074) (lf 16643981398) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332689952801) (lf 101166210834470) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 7674737324360576057356) (lf 3326231) (lf 3326231))) (node (node (lf 972878684850667668) (lf 136348502523990) (lf 936856486981271620) (lf 972878684850667668)) (node (lf 1144019871287689390) (lf 105558753935414) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 8781695141208057757862) (lf 909808493555515400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506497) (lf 936849887495585812) (lf 3506497) (lf 3506497))) (node (node (lf 87045020344130017658339344) (lf 8412697165899917639704) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1144019866924777536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 1044928579017981960) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 972885281718435862) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 1044919782924877850) (lf 548875)) (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 1794251) (lf 136347495612488) (lf 1794251) (lf 1794251)) (node (lf 2040053) (lf 936853181466918920) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 1105992) (lf 127555697704992) (lf 95118293082253)) (node (lf 846771849111306380) (lf 14630469686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672278) (lf 16442441736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 747674506507845644) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190542357) (lf 102259413696523) (lf 936839988267057190) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 94563771793452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 127555697860712) (lf 15504007363) (lf 15504007363)) (node (lf 3178789) (lf 6493929535256949604372) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 7305793463174249873470) (lf 8043618171440365453450)) (node (lf 1153027620231151792) (lf 119852807929910) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040878283) (lf 84664543035400) (lf 16040878283) (lf 16040878283)) (node (lf 3342667) (lf 693636808134836246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 10200743947) (lf 855785094605422618) (lf 1597579)) (node (lf 10846928735012479320070) (lf 8412553052910864777244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120960239304844) (lf 126450683002964) (lf 120960239304844) (lf 120960239304844)) (node (lf 139654621749478) (lf 1044946171204288520) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1302673) (lf 15436144742) (lf 127557845188640) (lf 1302673)) (node (lf 16040468655) (lf 12885491776) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825607806998102042) (lf 101165137092630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 1026926274868150279) (lf 882806693846089776) (lf 30238650343447)) (node (lf 846779546229620890) (lf 94563771940908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003056068993060733092) (lf 134705745428584) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 765693303332274196) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 119856968712216) (lf 8560226106682844512324) (lf 846763051944411276)) (node (lf 14161600707) (lf 864793388808405050) (lf 14161600707) (lf 14161600707)) (node (lf 8523735087) (lf 108856349032456) (lf 8523735087) (lf 8523735087)) (node (lf 3490139) (lf 1044917583901622294) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 936833391197290522) (lf 11074117765)) (node (lf 102815948431523) (lf 981870486714220572) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1035951066443415638) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360888) (lf 7231790286609372577804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473613) (lf 94567060389932) (lf 1071957877390688292) (lf 3288473613)) (node (lf 97318457409680) (lf 17046683720) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701915) (lf 127551604064288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 891813890684928012) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 136348502523988) (lf 118759067729968) (lf 18143619768341)) (node (lf 69823216672815) (lf 9150566939844758159404) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 76972122275848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 1143997876691976216) (lf 1071975472529522768) (lf 6375858207)) (node (lf 47834058006599) (lf 1116994970223034426) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449747505) (lf 891803990382395400) (lf 7449747505) (lf 7449747505)) (node (lf 3457383) (lf 855785094336987158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558219) (lf 1044926379994693664) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 102266124582956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 134700240912392) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 972859992279531532) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 9060384822) (lf 118759605190694) (lf 1812127763)) (node (lf 20669825044) (lf 126458467762266) (lf 20669825044) (lf 20669825044)) (node (lf 123709890961617) (lf 118758396878886) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 8781541968785162420236) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 1008926172358901850) (lf 909835988728627270) (lf 50031738724379)) (node (lf 1144019321196232862) (lf 1035933474257109046) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908841) (lf 1044916484389896200) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7674728321559367811092) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 8412697187890150195264) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007667) (lf 909823886718533640) (lf 1007667) (lf 1007667)) (node (lf 3449251) (lf 7674737329858134196246) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966892555) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 85766739247132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832771275) (lf 1035947767908483144) (lf 14832771275) (lf 14832771275)) (node (lf 8121147495) (lf 909834881834975240) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 1106004) (lf 936856480001851424) (lf 10537246853)) (node (lf 3288719399) (lf 16643981366) (lf 3288719399) (lf 3288719399)) (node (lf 15034163352) (lf 747674512212148236) (lf 15034163352) (lf 15034163352)) (node (lf 3162371) (lf 855760899175350284) (lf 3162371) (lf 3162371))) (node (node (lf 5704425477) (lf 981886979388424203) (lf 1044953871946678310) (lf 5704425477)) (node (lf 94905178124557991190806554) (lf 1116987273641377836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7674521155976508391444) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 702645109585575960) (lf 7674737351848366751806) (lf 18143888236557)) (node (lf 4765294659) (lf 136347495612470) (lf 4765294659) (lf 4765294659)) (node (lf 15973761226) (lf 882790193923571720) (lf 15973761226) (lf 15973761226)) (node (lf 3375445) (lf 7674539171474529533974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 864774695634010123) (lf 936849887898239002) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 864776895999770652) (lf 127005338427555) (lf 127005338427555)) (node (lf 6376005711) (lf 1035947767908483156) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 14496284680) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 16643981323) (lf 7305658340891777351716) (lf 1433739)) (node (lf 12819226791) (lf 123158187999296) (lf 12819226791) (lf 12819226791)) (node (lf 120960977617050) (lf 118757323137046) (lf 120960977617050) (lf 120960977617050)) (node (lf 3211529) (lf 747674510265991180) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 1144019866924613643) (lf 101166881685552) (lf 47832447049751)) (node (lf 12685107357) (lf 94563772039212) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616135) (lf 675616911396012040) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 882786895388737556) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 136349643374616) (lf 8781695121958818873412) (lf 8117414155484147122316)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 6308495368) (lf 17114718439) (lf 17114718439)) (node (lf 3375457) (lf 8560027923010472411158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 747687700647411744) (lf 13221798021)) (node (lf 12550791339) (lf 981870486714236956) (lf 12550791339) (lf 12550791339)) (node (lf 6510223439) (lf 1144050653250650198) (lf 6510223439) (lf 6510223439)) (node (lf 1040507) (lf 972858892767887372) (lf 1040507) (lf 1040507))) (node (node (lf 5435957257) (lf 1008900883591462956) (lf 8560226089090658467876) (lf 5435957257)) (node (lf 1466419) (lf 15301640276) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 1103490771363348516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 1044936278015803404) (lf 3326223) (lf 3326223))) (node (node (lf 1261025489527685140) (lf 119855827861590) (lf 891817192172601406) (lf 1261025489527685140)) (node (lf 106115691405487) (lf 864793387331960886) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108608413863) (lf 81366008102920) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 972868788909555732) (lf 3522875) (lf 3522875))) (node (node (lf 104464276209814) (lf 1026904284635660312) (lf 1071984269159415912) (lf 104464276209814)) (node (lf 98530627489893313900199942) (lf 9371927876426256826426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047094321) (lf 91265773649928) (lf 7047094321) (lf 7047094321)) (node (lf 3408241) (lf 936849887629803542) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 1026906483658555403) (lf 882802288551657504) (lf 106507)) (node (lf 97318390292645) (lf 11543429164) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860928987282) (lf 134701314785288) (lf 119860928987282) (lf 119860928987282)) (node (lf 14093884496544902398014) (lf 6051225687487578062860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 5771804683) (lf 7305766428382346068006) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 126458870415456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589652184) (lf 101166881923120) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326235) (lf 936825694615896076) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 1044943977549987910) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 119852807815222) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274569) (lf 738672804676943880) (lf 7047274569) (lf 7047274569)) (node (lf 3211591) (lf 7674737328758622568468) (lf 3211591) (lf 3211591))) (node (node (lf 6644080675) (lf 10469687324) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 9371972915721065496640) (lf 44535120437257) (lf 44535120437257)) (node (lf 13651140118577370775602) (lf 104465953177608) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3187075) (lf 7674755344256643710998) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 105562176487435) (lf 7305676349792728727578) (lf 1335429)) (node (lf 125355869642914) (lf 1008892084880850972) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832771269) (lf 1035951066443415624) (lf 14832771269) (lf 14832771269)) (node (lf 8523800663) (lf 1044942872669356040) (lf 8523800663) (lf 8523800663))) (node (node (lf 385041) (lf 14630838362) (lf 936857579513495584) (lf 385041)) (node (lf 4228243499) (lf 12482936890) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007576) (lf 1103478675661520916) (lf 136354476007576) (lf 136354476007576)) (node (lf 3252619) (lf 76972122439692) (lf 3252619) (lf 3252619))) (node (node (lf 702645114753925252) (lf 1144016568389681163) (lf 855785095679164458) (lf 702645114753925252)) (node (lf 103916399583387) (lf 8264979109117012951084) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134568226422340206660) (lf 134704671539270) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309863) (lf 6125012668180596998164) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 9371648634557661675544) (lf 7674737355146901635140) (lf 1279039888305635340)) (node (lf 5570617411) (lf 1035947767908483126) (lf 5570617411) (lf 5570617411)) (node (lf 130857051963562) (lf 1044919782924828680) (lf 130857051963562) (lf 130857051963562)) (node (lf 3539285) (lf 792716001010778134) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 83572212531224) (lf 7674728324857902694426) (lf 2483101701)) (node (lf 126455515504774) (lf 85767544700956) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731147) (lf 1035953265466703956) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456473) (lf 5682263784414951669772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695879) (lf 94567328563244) (lf 7674638258362913259556) (lf 1695879)) (node (lf 4362477615) (lf 139650862661696) (lf 4362477615) (lf 4362477615)) (node (lf 15101305051) (lf 1103509462390210586) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 139647037456456) (lf 8560145030894435418160) (lf 84023517546408279781031942)) (node (lf 864795044787617948) (lf 1116987273641623596) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029808136231) (lf 765688905285599240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 81370168950804) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 8412490000317058220056) (lf 118760544124998) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 102260353433658) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718383) (lf 909817289648668680) (lf 17114718383) (lf 17114718383)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 837755296490422283) (lf 891802890870751264) (lf 319495)) (node (lf 26941055131685) (lf 8412697168098940895260) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223377) (lf 9150612001129799385178) (lf 6510223377) (lf 6510223377)) (node (lf 25502367852) (lf 675616912067182604) (lf 25502367852) (lf 25502367852))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 828759099599880230) (lf 11879456909)) (node (lf 417811) (lf 14630469718) (lf 417811) (lf 417811)) (node (lf 105785658228184424664121374) (lf 1044925281758674980) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 855760901323079692) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 123151745466379) (lf 1044939579503476798) (lf 119309428007063)) (node (lf 140200686117023) (lf 981886979388424246) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143297191) (lf 101165002031112) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375425) (lf 7674638249566820237332) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293661) (lf 1143997876692221976) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263053914246) (lf 105558754000960) (lf 113263053914246) (lf 113263053914246)) (node (lf 1657385142991847472) (lf 882798990016725000) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 3359091) (lf 855766398881218582) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 11543085067) (lf 1044931877552914464) (lf 1155211)) (node (lf 103915460059277) (lf 126455380754476) (lf 103915460059277) (lf 103915460059277)) (node (lf 186922681532436) (lf 134703328296968) (lf 186922681532436) (lf 186922681532436)) (node (lf 140754603131118) (lf 7010456379322219577356) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12013723795) (lf 123151745204235) (lf 882796792738512934) (lf 12013723795)) (node (lf 12886417560) (lf 136354743648356) (lf 12886417560) (lf 12886417560)) (node (lf 6913040483) (lf 118759067967536) (lf 6913040483) (lf 6913040483)) (node (lf 3473693) (lf 1044953870201847820) (lf 3473693) (lf 3473693))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 114361558089808) (lf 102814874558611)) (node (lf 106115691389105) (lf 136347495497782) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738633) (lf 101165136265224) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 7674755343157132083220) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 126454307012636) (lf 11208532131) (lf 11208532131)) (node (lf 12101532526851584983048) (lf 119852807913544) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2007219) (lf 114361557975048) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 118757322899478) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6635c8724a697035421d934aa6af10cc02d839d07e20f629aac0d5088214ec9a546d181521b4435c80708daf1b5c054535384ba0b3a9a8c05b02a604ea9a7c0af01820b3a9a6c6b90f294d2e1f9869f80b61a7a9a4c0c1017608e298ac15326294d1e36680a8844b089411847e18ffe1f842fb5345868e2a129a1c161023d4cf602d933ca6831ae439a533f81a601ce02d8072a67b00fc03652cf82a6034c14b871ea58f016c02083f900dd4aae1b882d28e3f016c96387b30e3e08bc008800525554b1e02d86bd0dca4b3a119d2c704654abe05492af03d54cee12e82caa67303bc0e2807b06160bcc0b99323266f1b8437952b3802e02a4959869a8e531ecc3945335818a119a3b9c7e70ee54cce100828c828703d40a1414780c6051a3bfc75d0efd4cc61bf82d2a65f03d409246a98d5202a2996c04f04fa4cae100821c8d9f1b3c054532981be0b2a993d2eb03cd4c9635c86c4a64703bc09c424586160912990c46f099612a298fc4cb18c94bf603292fca63b0ab41b5531181824c4298dc07b04894c661a38374a62f20343a7c7ff0e9d4c5602d80d3037e079c09c93138dc21c22393c7d10e4d4c4605782d2a60f037c98343df80ce11241d283dea61f014c09246c98e521ecc364530d85560b4a985c615099e1d2a96dc07f01be0a0c96d53098fda1d8a983c283059d4c1615582388c6b18d4981c65f0fd61ffc3fe53018c960c0a97fc06301ea051a357c6af0f394bf6155929aa5f7185431a52f9901a1eae3ff87aa8fdb1fbc3f646d58daa02a293fc7a70f7e20423ccc7ff0f3148de16d82ea8e431c8491b82c48e9b0dd493f874c8cef187c2698676a5ef0b6c174528d85c20d3418848099016202494652f585b60c443a6880b0fd218d2979c44b018d4bc60e9836e8287018c0ea8142a5cb0b6c97252ef8fee1c82976c1f90a7e08d238dc7e70e354bae38486b98fce1ae296ec05f25b94ba60a981e6a5cf017405492c9027d4b96174926b06214b8e405874ca5c30ba496fd28b0c694b7601e806c8d871fe436151f78bee197c8fb87dea54b1acc33b47c18bee4a943e052db809e0272969c07b00be07e4969824725b31c64391c7f90e454b1e963871aa587017c9694717837a065c054808b0d531b343fb86c08d4b1dfc05486a90dad1a6638b871f0d321a9435a877d25851de636880a88d3f02a436686d10d321a7c35a877925874b0c03852d78fce1de296ac71f0f661df2969c1f904614b461ce848707b94b3e036800302714b360428447018d4b2e96480a8a58b4b1405446e18fce1b82964c6e1258f1f9c36852c58da648ac09c47378d4a1cda961c00707b11b763fb86dca583017401f80d302a64afe036929d81524a7435a52bd856e4aee0328238a5731f4437a52a7a54e1c5a95bc1c502714ad63fb87168de31fe437847758fee1dd2959c7f90d9d1e3637a87d10f194ac638281e8a55f4a74382418d81020632956c36f055a0e4a371c6e30fa21c72955c13900da4aa636e92a78fee1ad236cc7f90db14a9640587dea5471a9438f42258e3e02a435286d4843f087c00f8224832302040c852a183f208ba0c8c0fd03214a7e16280a90e664a763fb86cca53707fc11c47db8bb61ab635687daa53347ac319529780ce0e941f15295804200d410e52498cea1ace40486b30ff71fec32f51ed810206421b4c61523d90d9e1b480c106cd1d2e22c858124911ac6358874aa4d749ac3a642098412082c30652938676494a357c6af0fe54a460ee84eaa51f05bc0ce528d8c2a49ba92fd25f0e994a2e3f5873b8ffe1cea355c7ed0d564a263b18374a50f11ac23d52858c460f4c24652838f7a1abc3b38376a4e349c42755281840a00da93fc6b30ebd49f6275846b0f7649ee3cd847aa4f3188433b527783c60dda93ac75f0e8b202c3a2527389d249c63cc87ff0f7149be32b86768e7b1cf41bb86ab0ec549b6404926b90161ce2934c2eb2447197c911873ca4cf04cc17c47e38fc617da932c6fd0f371fbc3cd52638c521a02375c6af0dd549863cb87a990161ea292fc80b0fd14976355874905f1496e24692598f2e1e8640587a0a4af1bf492ac7ef0e79494e2648091036949463138133091d47fe2fd91fea49f0cec336524d8566096a925c4c1081e109a924c633248f13a43f687ef0f754916344864ea48718841a482f6a48311ac23c523f84060804197523d840209ec12d523b86b60caa91cce3107de389232ac68f0ca948de3fb8732a46b0cd419747598fee1d62919c68d24630ce4336522f80ce0f7a916c77b24571f4437152298a92154c3065227817202fc01b52258cbe1f14911c7ef1001081610182050c194886033844d07bd487e07d8476a43b18ac329521b8066049a90cc4c5085d485e3078654a42b183c3148650a42718a43168584a4230abc2e1520f88920f8603383a507c148362248466a41711241ef52098cbe0dd43fe87ff0ec1481e2fe92058992480e19e866ca40317f48ffc33b23fb132433651fb894e47e632f87a923ef202c3fd51f5840e096a3e1c7ff0f8509be13791f38cbe1cbc3ee8802a3e3131433651ef8abe09028f6c6350cea47ae3f491e9901620228f3c6190c6d4796082818aa3c7186c31b51e18b460b042f051df8cb60b841a1830e8483081c1588240a3bb1964265846f094d476e16085a304dd) (ReplayFast.packedGroup 6 0x502607182d2a80f10dc3c3540580c607540635403807601b2a00c5290b194e5e02993970fa54ffe1c2866ca7fb00ec1fb93f2a7f749d41ba52b18dba4ac29fcc5070a554fde15782caa7eb0abc16753f380de4fc635b86c301154fbe15682d2a7db0d64063471383e6091c3898216a7d7170c9f4c50d0b394f9e07a814aa71307540319388a7cb00cc91753e383d24f8604593df8d861c1a9eec3ab078d4f6e283859ca7b31b6c36253d78a1a15a29ead2eb03d14d7e01d80cb26bd4f4e16d830ea7a302c40578364a79f3b9429d8ef2a79b00d411153cb8e0a079c9e4c2e90e761d841ba46a1827648ac35053c7850e19b29e2c64b278714d42c553c185c20c4497187faa77f0e9491753bb8f0e1b5c35a877f27754ef61c0866ca77701c400383d6a773183c33653b7890e04fa9dac78725614ece15d85c2a763064c09353af8bf6167299bc13b266e05d29d3d3a706c94eb6013821ca7570c241b253a98d7201c21f0c45107c14db606a829504be4db29d3c2bb0cfd4e9622880c6a74716843df53a189920cec0d9539f8f2211829cec1e92737139424a539983aa05229cbc031024d4e5607781bd0d821b1c377870b02e6079c184837106c94e4e35c8072a7231ae4036538f8a524e0e1d283c6a6fb1ca4123536d83e600fc1239363a6b201b29afc0890d92091a390c07b04be07cc390535d8cbe4d563b4837687570eac1d4860ca6a3097404e534b83921e1a95bc06d25524ada90ac2bb0cf60db2392c68924291c4e3898724a68f1acc33952f58ffa4bb63de84e8a5cb03d40a252d582a64ada969c64b0b154b4696a83d8815303740544721852a1c8290dc02124351aa603b86a8844b017c112423380be08ca952c65725494b3e30d92f48e2f033438b52c180fa4d2a946c29726a91a9621d86a48d33018434c5279837e4b02122c07b0489202e06b9362900f01f49b6480585464d7a401c06125d9200621e92d08fff06fc9c147f980ce4df23fbc1bf26a11fbe0df92ce8fcf01dc9ae47e5853a4b4a3f1c65b25c91f7632d928c8fa7014c10e43698cae0da23e8c65724f101c602d807080db016c036406f80b601ba257c659095d12ae32c84aa894f1964253417380f205ca117c05f045d023603b808c848f01ec123417580f205d20bbc07902ed0f6603083d8811301dc044440580fa10121ebc06107ad0f7603083dc87b701841ed423580be08d2118c05f046104fe02e813e8277017409d413d80ba04f209cc05d0271101e03e8406811701dc045424980f60922204c07d081119ce32b8672861f196c18744ad8cb212b2254c65909510c5e32d8316862b196c18a43138cb60c4a188c65b062119d632b86748f9f1fbc3f147cd8fde1f323d2c7ef0f491e0e3f787828e931fbc3a447c58fde1f123dfc7ff0fc91cae3ff872a8df71ffc37d469d8fce1a72389c7e70e251b6e3f386da8f0f1fdc9a346978fee1a5a3b5c7f70f0d1da63b587688eaf1dac3ab47438ed61d0a398c76b0e611c0e3b587028ddb1dac37647bd8f7e1ef23d7c7bf0f5d1e9e3df87a68f3b1efc3ce47018f7e1c023e5c7dd0f9d1e163ee87848f8f1f743e346a790161a9a1d1c80b07451ed640587ca8ebb1d743da47b38f661f4a38ac7b30e291c2e3e8870a8d371fe434d47718ff21dc2388c7f90e21197e403865e8ffb201432f47e58ffa197a3efc8030cbd1db6400865e8bef1f942fb46a78fbe17da1d1c76d0745005e35380168d471a8c00b46a18d42005a34ec69d002d1a6e34d80168d2f1a5c00b532381a6016c99152a180be4a8295bc0ef00ba4ada989c1bd26254dbe224936ea60b019498253218cb24c8233bc6570ced4936041924ca48b183c92246558c1e195290ec60f243948f6041923ca417019c905452d8c2214b28f7c06523dd08f6032823c8477019411d425b8106096a8fac08323e91936307864c8297018c0a5409d80fe02720a2c063028914ae308852a8a671844299452f8c2214ba298c6110a61193e307864e8ca7183c32946518c1e19428f2c08123c9062e040818a831302040c4418f8102063a1f1c06707c50f9603383e4a71b056c0a15221875a4882120c06504814e2e345866ca7130aec97947218e42091a9c3c15b25fd4c9e0a692fea6474c9c036531380f203ac0ca8172a5bb144c01b472f8fba1cba0d8c0d525b905260318148835f06c433581ae8d9b0a6406c83730589071e0e386cd2626079a366c1c700be0bcc99140a98152139c36687f70e0a0b040f543e780ce0f9a393c64b09391bd639386f48eb71ecc3ad43918cc619ac1c54389872219941c4478f8eba1e3a377c7f70ddd4e1603b80cf04d20114044423980ca00c411c538381d2053c09c538181be0b4a94dc06525354dfe0ff82b9257502a606e843701511b4e36980a8a673017c99c537d81c61124063537b8062009c0a546a98d520232514ca13069228a29bcc2af05a54dde156836ea6eb031c06f81b8a6e71dd435a46a580b601f43529356a6e31bc43bb536f80ca155c1f2536d873a1022119c23301514a8614e92a0a6d7038c9b447898ff21e229b4c0830552031a9b3c05b01521b343fb86b500e2001411252c981524b2409d536580ca0aac063536387ee11829afc1c700f24d7a9b0c0c5059d1c7e179871ea6bf03bc17992e6847f019411f535d807602329adc0b305a5)) (q (ReplayFast.packedGroup 6 0xc344448f21117e3cbca205497878e10b2a20c2e10c36233442c811505d640463a187f50c6d3cbe45f861b0676233446ac6370fd61e6403f8081036a06bc2618109107e2352790c885067201fc041828f0426186c4ad86369e3f01fc041828c9e0b148473bc7c70e7d251e16c810d05d5239e16c82ea861b0c34444486b8676548a186c86b11ce02dc12e80ab059e0c32489d4970cbd0c3641588b9005a0974042801b01060c344a38f051ced0c360428083061a4f6c4898f0d0fd6478c4424f0d8e760ba2782d3db04413a4691192f691cf214ca9388e692b71fac39d92f6928f01fc040826504be39ea489c215115923ce04280810971239e0418f2111ce065c0cc8f2e91cf3c8403f80831c8e0654748486b817202dc05a802301025102415c2fd202220aa422d013107f11b423d482b85fa20ac42288e711e60b6c17587410f3a4a1c47c482b9056043408a883e905720ac088886a908b211401582fd0036047ca9c8083010220fc48982e105d61ce43a289470c4e04cc78282f8908b214c444802b05fa006c08f80b7005a4aeca9c9545108a0b84041808105d61ce4aa48f0502660bcc4ad816f1e3d3c16786830b1e095526170874525c60c440b7895b2a8f189c933484585c2020442282eb02de1ce47828f1f25c60bcc1885545810a020426084bb08d20b84aa055438e821e7423d554188f654fe17590138e861e7a808c07f0056006c0408125035d39de03f8083010239dc8088261202554f603f8083051d54ee00d802d043954e605a802b029554de2a3860caa6b1f7c35685d8aa670ce403f801b010600b4919952fa85e0a3a3edc7db0fbd54563ef87c70a3d3c8603f8083010239e4802819b1e4150e621d9438a4bb006c01682228bbb1f7c35685dc9e4b196c3df4e979d2e3c9279ac61b2a5d3a5ea8a8f3503323a5a804d25d101d3c967929008aa5b54b417c5531873a5332a97c2f90c6e54b635887f49207021404185a5120554ae233842aaa530b6c93455278056006c0935525899e12a2481d3db1205548e03f8081098e06d2a90c6af08f5547e3e7880ea4f749ec3b6551da92611e2a8dc66b0725546631987eb0f861efc2f58520aa2f1fd43194f259e4a066c73f5515832a065c726551385565422a88c5e50be21232a87c73b0f7e09b4177550d841a083c306550b80f60a5436a550983fe08eaa83c05f03e21a5aa82c43f073a14fc1ee550381de4b22a80c07d087a1e1aa7fc2a3039e1de2a7ec0cf01b234eaa7dc1d329f30c940c454f78c3a19d2a7ad16907ee45f2a79c45107c953c615482cea9df0aa413b94ed8402096aa57c5a1295d202640487e8a9d711b425454e9a9a6031c040832ea9cf4c0c8f154e585824822a71c5db29c31ab43f85423a8460f5aa6fd2f9095150d621a83f1286a0f6aa6ec4a508111b260fc80890d924c6a0b9c1c501de05caa6dc7690f61536613081b1264a0222a6bc7bd0ff9535606b933ca9a7020c15980c6a9a303a40778e3ea99f040c8f654cd8d361ada964c05d25914d669ac931aa9970984a64c1f92635531e02b852904455316345867ea9870b2419c80930519530614a81f304be091aa5fc1d1297b03f40a55499889a5262965c1bf259604f2a5dc1d3064a0acc1b254b9864a4932a5bc4e90f721eec3cc87ed08fe11ec1f585e70c650b561a0824306510b3616a80b1059952d692a8762a9670d348f191eb24dd52c6264809b037152be27f8520a95311aca5454ad89d652ae3de8810a95319dc23d879b101d529e24994a5898e13da094c0f70311048e094801d0245528e1db8478a94316843fd549f86820e32a4ec2b306d948f615a923ca9370bf43285499875a0f9aa4bc7030341525616c874305d1524e3ce87fca923133c275548f8f321f0c28f85f108f112be26b84aea91b11aca45c79908f152261a38312a90f0b641a482f8a90b1d4492a9236a907094c91a5471a8e211eaa40c5070b2d51fe260840f096951de2619476a8fb1c043fe547b8f32134ca3cc7b909d151de0c184b6a8eb142c01b54738b9619ca255c4cf095551c63ce946f8fe618daa36c07900fa5124236927b0f5951ae30a8636a8d30acc1b554678fd618daa32c50b0a1200daa31c47b021206e2a30c3350cd9517e984837684e30b04138545d822a0682a2dd2e30df151661298598a8af05840d954558cbe178c31b54538ff60b6c9718314a8a3094c194544f85b60c52a26d3030c6d067e03c807703be067aa25c7ed0c6d0c5e170834d062d512623684aca5e30acc19292f08efb017c3be92d72546511e3bc800d0461511603e843f0f0d510e00e821ca8831324949833b018e50fe03f81b4a87b130425d53df83ce4f7c044543b80a6088aa1cc39d07e650de1ec9435a6e601c2916c05d090e2004916813ea8671b743605431833602221a9c29906e60d4aa17c611044550b62868596a8570a641b986d50eb60d4aa14c0cf008e1aa2a13c4c70371509602083ed07b2508e9b9806ea843074407e818889f713ec33184f4a83f02249ef81e8a83b0dcc0e09322a6db072c17981388fc74db414e81f903621ad495a92ef2542092417987e2a83706240c681050969506605782cea82f038c1675415807e01c296ec51525b9504e1d883af0c194a9e9538230a8230ab41bf9408a81f11241f3540d88da129aa05c4cb03d1) (q (ReplayFast.packedGroup 6 0x56160318ff902a6429aa5bc52928753e1ea5b958508b202fc05680671f0e574c23391b8aba722a4adb4f8787e652dcac28459115202fc05695b708ce47322b5c4671f0d159e2b586010acd52de22c80bf015a019ca5b84671eed52de22c88a9296d329601480190c220f1c65255d19fa2054c84255cf9fb2054c845558588b25612ae6d1712b970fb48b354b7916a52dc44b55c9804a00640d38126ab1b14a4ac655c78076571604593d9a7221b12805c19b27b13a06740900b03323a62740c19b032a3a02ae1c06700c63e9c0a88f38ab83185433955bf881e165aadec28505954b2e17982a3259556ee04d842eab7322a424a55b782c21272a81c1c52a0556d605d8025031655b48f655b388da11e43cb87a925c612a40ca931303ce0d141874f0d9e1a1faaad8c2f3258935566c78d571a6a065c6aa4d8fab6234ec0cc8d8eab63066c0ca8d38ab5f08542d28522a7b3022c9ec8118ab3b01dc03e8d43083a37f2a57cfa11bf550960338dfb07de38129e4c015000a50da922c06700c636341f78d82a3b3019c6dc83ef1b5d471622c88a2a38718a4922514f866e567288dc46b250944261e98f649243019c49083f107ee3db2490c0671aca0fa46b1412f80c62482096c12f025a4aca7d0c3f107ee458a799c1532141384e22c8846915322a44518459111d08b699e86b5045a1e1a4c5c2d9279126261698dec92f70e5ca12493ba95e39dc17448a9915224ea4b2d409229d24fe17893c8927702fc05684672395248648d89211abe018c499c14f1afd24860318da91237246c0a981551e21246e79981511f4104fe11a86e3027d24360128019024924160a881531e7d23be0318d8b05e6384a476c8ed2232442429b911a91db23b48e18539238923b629d853f23b122a6454864b2b0922a64768643115123b648d88ef11da2412477c8ef123602ec05e95b1121a0db48ae8933124218941e98964924324fc1a48920926724cc1a4898a9237019c032862b27ad243647795b10d222624309862b127645744b2890d07a6262c1a695ad12352436477915d0d2224fc1a695ad12192596032896b12ba259427487b723d219cc29f8537223124ee1a0893b12f60f4c4b595af12b925ee4c595af12f524ee49f95af127556c60339174ab5f184cad555ad86660e32ad5d2ed24dd56a62d48672a5db4bb440855a786e25652ad2c3490fa2568e1ba95a18ed2204aacfc33d2961567626181830365566e39d82eaab33054c0aa8f168f7749543dd5597915e0f1a425c3d31135212642588af1091565605e80ad05a5564e13b82ca9077556c41d5591898619b2ac3d013246d23f603380631fa637ec0a990869073212c41c83d3108123d60318fd71bfe054c84448efab0e18a432588a891db23b447e88f52b1623ba457c06700ca563a454c06700ca228c44d888f112e11ac27487b90f761e643d29241250a0eec45788a92b1f14142b45587817e18a4056806700520064922846722e2563c1e3958711360f4c447558f9bfe019c8b8916707da223aac6c019004e088aac5c46b250a562627487a10f6d561e2c188aeab0b45fcac1c0bf015a119a92cc46b2a5e4964928552f82224a1a3bdc6692a5d001e35d877b07e20f5c003806eab03164c2ca856286a707041a9557f852e089234cc69904610846303860b042155f619a832aaaf7130c0dc557983e255de1528230a75311849d487948ee71dcc3c5557588a20f9aab9c5b90a1a158aab8c29b019e1de2104c209257555be04e956d866e47f2ab5c4a502ed55a603d80791bc60c946ce5567838a03bc09f556580ba073436a5563876a1832055c0ad01560e9c02a8036aac30a7411a555f8202052a094c1a502514cde0e280ef032a053c99b49db88ca13e24cdc9db1336044452849db821a04544ed555d80c6059241dc827022a20eaaadc10d0222219aaacc065047600b40635557866619b2aaac62d0cfd554e30b8632aaa31a4c918554f8bce17a4aa0554d898e13e2a47c3bb291d48f628393db247a165aaa5c40f08594fa619e809b05194a9e1a4837692a7021404193e89173372487383ed21d10c36186882b0672021403f808327b61674456828d051e166c27e85a1057a084c2d385db0a421f143ec430d861a15bc95389531312552c45c4953a54e254caa5c5751165254e4a988b8a54f4a9c31588b9010a020caa552a7810a020c953954b8af64f6c45652a7861a15bc4c488b89e4718ac4c4c6910c9d25d6953807091133f1486f82f3225920ae415888892a702e405b808501061804315862910b123e60879286905720ac470c4c511f120ae4158f2311c22214170865b12a625d42d180850106167427e850d23ee18944c4552786821a024bac085010211a4236943d12e910a6a938428aa931324aa2c33b27731a449dc553989fe47daa95c4592a69549e05c80ab08cd548e01692ba9e473c8ca4bc0b90156021403f952a9e470c343358691016e02ac791544185ce1832797d4d709d53c8e1678392920747a433a48f9810a020c9ed807f005e006ca4b45f78bee1e7423c48cd899210aa42cc5c30b3d20ae415865b10b222fe30d86370fd6168c3df485992061efc3f586370c3223e2415c30d117e2334415885900fe00ac00d8081024e0454790cf331e46065c72548d5897e23ca415c61b06762352186c82b1172) (ReplayFast.packedGroup 6 0x3c540a980d3039a139405d841508423dd4728807d087a00ec1168f2709ea506c0c993e289eb019c6b280d300c63c540328f53017a02b402c830906660cd418d82d11ed63d74179942a845b054c0698d60827b464409680bf015a019c27a813d084208b47b28ecf113e119a47ac74305dd227e0338dfb019613c447e90870cda57246b09032845b04f420a84f5232204b43c58063045a357c6bf8dfd090e560c278866d2b92365425c84a512ad08b611683f3027a105427a9191025a1e2c031958309e223d433684872b923f547c884b9094a227a47ac3b7121a124c4a189671ace18e2116c78b00c63c442438163025e210209ec78b00ca018c02c896f088231f46ff8fd721da0fcc0e684872302563486488f5211200fc069806d0d6a1dd436e813d0fee002c009822d07b931f63c5896f0882006427a812d00ca018c01283f107de50946af8dc918fa35fcace81cd090e36a406d84e71ada13e4322868b024a01640a692cb12ce57d44b54d6d80c648e46bf496f8f16019c7b29171210e139c0338dfb11fa425c84344f5a3221e2c0338663098a107c260841b2b6a35b427a917122de40cc252896f09ce421a6b6c66323221304ada841b083e13146ff8dfd1b2a12944b784e71b5113d600c84c9083e00941f881271ecd04b66b684f5083e04b40338d6b1ef20fb47b8412d825a13d26e0c1df09d935b63c5806709f635b48dc90a11147139c4514d6d89f6018c9ec83f12bde3fe227ac78b00ca018c01395cf1cde579c27a91b108823b546f98e311b12375406e829707d2121c70d8821296e55946e092a303e208bc1798e1127b213ceafe84f289eb3ccc0338d6d1e36018c01391b9228e3fc41fb8437052e4684a5b90d309ea4284273882324f13cce032806307e244347fc914b2b0a57ea737d5cf0f16018c02c80272be657dcac18f3307da0fcc7ab8fc11e323f347f3900101aa52dc7da8fab007e10840e183d11cdd3f063c595ef1e653d5e03280631eae3f0487e91172bda121caf84f3380ce0194883806700c63fc4ae78067228e57cc0338f33052e57cc06a878b039a560c38f9198ac0318ccaffd28b05d54666033919909ee57f605e80bb0d261a2c1b655fb888201640e68487104257e606a82970f0e4b2435a800300d957de033878b00c645ccaf78fd8abeb0bd41b455f38f16019c71280632bde3622af8c453004e4644a5b84210522233c336856f0c8e1a4c3458967124e25ac8f094e125f557b633284f6abcf019c6b58f7907e23e0aae7d5cf2bce57b41c2c3852b2957be243889aabcf199405f80ad09ee119aae7c78b2bce3804033917300c63f6424381692b9e2102af6c0671ee738048b983f122f93b5676a8f72abcf579c1c39594abd746841fc91c0abcf02fc05680670cda464464684f708ce579aaf4c3ed07e646caaf3d5df07e20fb48d555df9a3a0fdc68b53d980c636d47188d8909ce48e6243895ca363019c7124f7380ce48e471c4ed587e20fcc8e6478b9ee613143c54965804a006419e811e8f171e2c7b98ed52bbe259427b511583f20892291c5a5042a0bbc73b8522a1b30a7496147d385021f4a856c0250032049a7ffc2c112693bf613493d90fcd25963498efd12ca019caca914692cb1a4c05e83f112ca472a77ec06500c6016401380d52bce0fc41f683f3222a46c48e58fff23aa52dc86c90ad084200fc0df83d11df9579e03391730d1e1a4c18055e590124beaaf1cd992bc30cd40c44de79bce098446755df9daa38da1e8c29703e209a4354808d07a21b1438d8230abbb0e14a0455d78a0e14b2ae3c6290c9937160328297052a3712a88d2df11cd4ec649382c1119d464601480190c220f1a76aced50f163e347015143817a02b41674f87aa22150a76ac78b1daa0fb403391429dab3dcc3c58f871da9425e00c80d300ce018c01283f107f63f4c8bb81bf2b1a431c99e86bb0e164ec40f45011a02248da846d09507e2425a76aced5121a058484651439f1a45d276ac067004a006476a91751f1305840924ed59f020fc41f98f8909de13c476a50d5a32250448a14ed59daa45ac7c6c16112193b56069802900320f1c3088421121a19b40b095c92072358476a4f8981a6018c0128019235a45fc7fd91d102c206fcac6812121aa064c7c2d3d526793e060128019029a04927bdc33d11ad3dce7c388a29e9717a41754f3f8fd61cec4734f2b85e6465a78dc06700ca441a6b6d1b907f647026b3c7eb0f3211fa3c5c0671ef635b41f98f8d1f0e228c6b683ed07e21e2a482c15310591e2e65280631f123e1478d8f7309e23cfc48280d3082a359c7c08f2b08760e74ada84a108121e2cac686b9267a3d2a6b3c0d3084239646b0c1972b8d0e8603b807d1a6a10746b3439f80ca356c05e80ad05460a5c6b093311ab90bd629f82a50ef24b5c1ee801307420e7c97382f505e218cc35387e89f0f02fc05684e508b23e1caeb95db88ce35a2aebc4e52bad57661f58e18abaf575c45484591f0e02fc0568467093a38c2aebc4591f0e02fc05695d708ce37faaebc1611f0e02fc056845908ce38c22a0c5050a5904b601280190992049a079c58d0b16141429840f1852e016436786d52afe1a6c95185410a7a03c4079822f0d4e04b43f486331099574e19d83069f0f3e1c2b784592ba6491c31c55d585461c7aae9c8a91169)))) (q (q (ReplayFast.packedGroup 6 0x9406d81e9032606546cc818b0942389c21b84dc8db7066c36d47d3815a006413e809c8f0b01ec0fc869a8e0f010c36dc0cd011504f6033813d1c49122608c86db0de504f6033801100c6360c09e814f1b5d04f62448067027a388c09684e51bf600446d780db0802019c640849b0d1e47c2244c12d09121314383448980ce04b46d780631b06124c7138489025a1a2c3498067027a388c64180bd015a26242ea85cf289a1efc49a898d101a0dcc33a47078022019c6fd812d09ca36bc09e8e2301b61004640866c8803019c0318d83037e03a40328dcf017a02ec20081e90e121c1c37086f126da382c1bd836506120c6c9898d988803019c0cd8d47017602b403380250032064c0ca95e3013907860cd93e2827b04b403380631b0600446d7814f027a46c40f0849300ce38a42c088b483c3019c7148dfb03c2213432185770afa21220f0c0670b0238a209ec067025a38942b7806708a637ec20087850fe218e4033864b09e213140318d8300ca373c640890705e6382ca088ded0cda02f405d837b06ca3ffc19a88dc825b02fc056846700ce36bc71188a300ce56e47124011817e02b40f08467027a0044033812d1bf637e41f48dfe825b004409e812d05e91c9e0338dad1b660fa46d742f580ce0bd470a8e2307ea38a217ac8051c3e0fa471a412d85ea04b40b081e10e4d1e2e1f48dd28d97352c1f48d4487a337ac1f48df083c304f409681e107a23e346ab43d183c204f46d441e187a2139409e8011025a1e2c03381c303c231ec6af8dfb1bf211041f483971bfe13bc3e986cb1a8613d40d690ac8d971b2c02c802500ee033402386d705460a746fb8ddd0116064c0cb94fb1b291f4e0338dfb00c635fc2438441017e02f43bf875d07ba138429a853f0cde170c70341e1827a04b403381e11f1a359227ac4f10cd907860968011027a0784012801909de131c9a182f483c31e2c0968011027a13d43e9866d09e2233c24381e0919f018c6c083e91b0d20161f795d883c3004409e812d0fa61e2c1e884f50cda13c417a868b0d26192422081c312d6259c2c081e124310bd64908d6883c3195c4938821017a02b402c81611082076c0f0886d05ea56ec0d2836905a24ec44028d928fa7009400c8f8918d913d603187d309ea354c6c68161215a192cae947d387d63e346b144f5890e02f401384f5119e24146b78d5102c242b43e98965066e37d412d8de6920b19ac3348019004e192c10e95510601233e00c8027050e087227ac48709ea35bc6e1853302c22594467821512c10f4609e812d00ca37247c68d5a827b04b40338065027a0f448748f8d1ea50f461e88041027a04b43c58067120a25bc2728c7d0386255c7b290ad00c6019c7e980d303261c5a4abc0d309e213bc272806700c63e346538f150cda329465587170326255a655cca7070e0dec7ae88331ed5255e03380ad0032027472880631e2a054c4ab80d3067e1c5c38f81971ed60c6c7934ca580ce018c78a815312ae329c06980bd0176554419a871f06ca3daa63ec0671e723e34843496fab0624161e883f7027a04b403391711f1a3dda419c2f30fdd1c5e0a9856ba7aa01b227ac64b01e51176134808c87a3019c008813d22c604b47b6816100c63f84482909487431414295413d827a0fb4008806307423c4c0a98f3687433e0409e422d852e1c5a09ec3f307e20fb43c58011025a02fc0568067027a08b4ae6846700ca439c6818487039a110402c8841210a124c06988212bf6259c17a863929c2177a116c78b025a00441f683f107e604f403283a102c232947a8822d098a2434afd8f5a87431e2c096801107da0fc41f9813d073f121c420422dab063dba09ec0bf015a018c01280191fa232c47f28f131fd6192c0b0884d08ce18e426284f10fd61cec08f923710660cdc3364011827a04b401280191f120042078c063038607346ba40a980ca374c06d8da2802304b409e878b01520e7c00895ef098a11048c880bd00c63c5c21084f11c7a3c1c33681c301e2577478740f180c6354c065803b07e63c740328f0b00b20064013829707a21aa427a8f0880230e7c054878b00c6004424395831e2d00461cf878b0152110409e9191025a019403183a107e6117432595831e2e3d5465581cd045a3954212841d1efe0e744868f5f00fa0a5c06a83f300b257e43bc814d00d24b5c07883dd002208ac973422da322560c2b58f5f045a2436aca8387870e4ffa116c0631e2e02ec01284c90982062c79d822d1e5115ae065803b00ca3d5402c8019004e0a5c1e886a91e8e13d612e85290441117605f80ad0ad50e8605f80ad2bb50e7e3c580a9088204f403183f107de354c6b7848709ea0e7c2738d56873f0e842948d5908ba01946ad81f1073e018c6a981cd00b21b5c3ae84e1044a19bc05f80bd0a6a16a42e18d7089eb02a41f8813d07de35bc096864b0b1902a609e878b00ce13d44868f7708b2019c6b283fb1efa3ce403380631e2a35940a98957039a035c02c80a91ca210747ba95010d6a563499e8f448153019c0318f151aca054c4ab81cd086e035c02c807700761b4c354870b015207acad38f5c92af01940338f53052e0a8c7ae8f6b12870dfcaca490d827a3e3409648fd8d5e18e244fc5a9069253da27ac13d025a1e2cac18f8d09de019c8c884f10cda3ce40338d6500c6) (ReplayFast.packedGroup 6 0x427c210909483b30194033906b2b86331c03181d920be09f4416907102ca4f1496141d984ba07c410b81c78b42197a08cc06700c63e9c07481092b86019483581b10d6a1b749b690910d6e1c4436c86c301aa00f402c8119038e427c0ec90950772022c3c28e9920e24cb482f950700fa106484e41d980ce10840458e98838f0194033906b01aa02f405680290032009c22983f707f64234851958d078e417c28b81f10116085c74c825d04be109404e907104b652e419b81b2827b0044096803d00ce019403180d302aa04f40ec81c70ad606fc7de8fef1f920fdc1fd845903623f847fa86b70d761c4438581ed00c6019c0328fbd00520064ac683c71f62145c0f882c1042d15ae096801102aa019c03280630ad644147f7914503620a5c8dc881904c915ae096801102aa034c01e84590ad5071e0ec812d01a6004401e806700c61b2422c81c7124e3f4a0e3c011025a07640e387e32b4e1f4a3f1c06700c632cc264890c8fa7055401e871f837e4c8a364c1d9027a04b4008806700ca018c8b891051fde03a4aca837106fe3cac98a41c7857a076409e812d00220554069810900ce01940318059104e205c0b181650d921c7c8828fef208a1f4c0b983090fc60dc41bf81c7232d1f8e03180671fde01948828155007a02f405d87e304ca0a8c49a47e380c6019c7f78065220a034c05e80bb015a4cf486882cb050653bc12e8ee72252022499c9395232d1f4e0df80e902aa034c37986ef0d721b8499e936d0ffe0b649e5471f825a00440aa882707ee0fec427849310ce21b443c846b0c3218cca4587ea8d93205c096801102aa034c05d8059004a062c364871f0fa6213c2728873038610dc9da471f80ce0194675871e8fa702ec012818b0546250c0338d110e3f130448646c9804a02ec0c48309102e019c03291050d920a8c14e919729f644a2364c06300ce3fbc032910502aa034c01e8019004e099499e90d1043a097414182771dce1b248944265837e03a40aa80d300b21ad435d86dd0f0e1c2c3fb81e909ca1344adc41d9827a04b4008815501a602ec056806700ca018c01280190326066c0ca81d9220a3fbc7739045037e02740c4825d0612099496d827921a244a499e81f1053a4d62132c02501760624184806300ce3fbc0329105228a25bc0d8871f0d6a465c97794fb299244a20ecc0110336064c096815501a6019c056806500c6016400c83f712c209946598fd31f7a39a47f0809d084a107412e890d1fda3f244b7807d086606c435a86bd0f0e1cdc0ec82c484cb00940c980bb002204b41fb83fb12c206240c5819b04ca019c056806500321f8c78d8ceb21d23acc87c910b09820274486841d21c2440c03e843310461f4c19290b721ee0a6493c482380ce01942608ceb0c962434a0082888fc706fc00880bb0326009409683f712c2062c0ca819b02aa034c03388231d9e3264260890d1d8a25bc38f8ed929f61f8c75e483b898210aa411c0bb004a062c132813d025a00440848063104625ac0b1883a92d713044b59191121925ae03395df1219208e4c4896f017600940c584c1037e0fdc0aa80d300ce1074aef91a30cda139c21b871f12d6463cafe8822931325bc05d8025037e06240aa80d300ce262422a896a931301ec03e9127064a1c7c8ca496f80ce009414b82a3053a44eca7d911c92d706fc0aa80d3007a016495f49658d6a01b24b0c19502aa034c033806500c6016465e8e81203240cc7ca903d037e109420e9043121a01f4219902712af06c414b929c84cb04f4332866b09f20992493c1bf0e2d21ce413849310ce21b443c846b10ab186424687a728dd099609e826510a9213e22c887284cb09940968011238a0554069803d017a02ec033806500c644147f79045037e0654991884f256e0dc419b82f312690996033890504ca471477348d7817a02ec18d836490ab04f4096801102aa0424033806322e2058c70942658022066c48288d7025a00f405d8067004a248422c892703120cd418f885504ca44a2493c06500ce441405e80ad004e0cdc19e833b04b644a449382cb228924d61b29196924f066c0aa80d3007a5362490c1bf01a61c5a46bc01100ce018c7e98fef1cd2116446b4905817602b401280190352578404e48d7817a019c0318027033621cc19b833d04b6235c7e1826584c20994482413d80ce018c09e81bf03863fca09ec0bf015a04f42334907a64a06c2482c66b0cd2019c42484dd217904f6096801102aa034c01e813d27221c22451c4ef09e9212600c93ac89bb02f40568401870e0b2a09ec4e5025a00440aa80d3017a02ec0568067004a07a40f5819303360dc409e8e810312100419a831b1db20dcc1658ec4880302ec0c9802500ce0044096813d1d02062c25f819b00ce326433684f11dd104f60ca8193017600942628421083204f4200818b0832131426e85fd09691376262810900c613d40b2883a8803019c65e84f5208d04f60568193003202740ca815501a600f405d806700ca018c02c802504fe0a1c19a81892086405480f903d20323e541cc933d01d21e1435b412d80ce004405e80ad190237ec09e8e251b5e04b426e8e2309de100406680d91a8e37b427a83872b79100627784e500ce018c6c1814f1902100427a44dd89ca019c0318d83037e03a40a7813b0dc21c24373875d0176)) (q (ReplayFast.packedGroup 6 0x1e2c6e644a383ea128c130c1f5017e02b423384ef09e2124c13044a399220fac63f4261817a02ec0568025070e19b4168833d050a0cd40c48d8f10f221b424385811c7507d605f80bd015a192ca0484670b1a0b3c27781378c225542052c4f3025e053408c8011017e02b41f6813703ea02942108cc304c241dc251890c84c30194210906901d21372052c1f5026e04641f983ed002200f40a68065014a41bc8348e8f2b1a032c82b87d31dfa4192052c1f5026e04641f684f3025e02fc05e80ad014a0984661940908ce13bc1c34261a322107c48640a583ea04640088717014a032c06a8e92814b053407480a503621ad436e86d91d3e06c435b86c3007a098404640a587e600f407480591d2641fc052958d20b5098612e80e903621ad436e936d0d6e1b0c1f9803d00b2009401380a5011609840c98199102e56348079093297241ca40bd05d20b253ec801471783ea04641f68011029a03a483b84dd83621ad436e86d9213107d609b84f3017e02b40fa84a389de119a0fac13702320fcc1f68011029a13cc09780bf015a01640fa887308ce06fc069803d029a03a405e84e509e209940fb81e109461b649b68edf28223b2a251c0d3017a02b4370922b0e121aec0f5933d06e20b4c766958d1d4d07de0df80e903ee1b8438481e903d6066c1b894091d85099627281bf01a602f40568019084207dc370922b0e121aec0f481eb267a064c1b8809d05a633e49e390ba83ef1b649b690d483eb06fc069813702320fcc1f68011007a053427980e900ca560c278849303ea07dc36c842121fd07de27280d3015a019400c86e10e1207a40c9809d0842440467493c701e507d627281bf002203a408c806503ea3ac487f819b25621b620fac4e5037e0044074811900ca016420a826509ba56340f08c971d6a3adc752843b073a121c36c89670dbe1b9c31c87890d361dfc3f5840903ee07d440084a30c2e1f8226ec0e91d72446436d94330db1099603b807d1d6904de08c8011007a13cc097814d026e205c42380d304ca137403683f100ca03a435a86dd0db2443a26ec0d307da0fc4413805910e613744338717121a4502433d33d10cd1c5e02c887307da0fc4413803d01d21ad436e87f7079610744869149217e01f4a8344dd80b221cc1f683f1104e0fcc38b914d05061372439c1bf01a603a40d882970d6a1ae436e92b50fee0f4c1e794468e2f06fc06983ed07e2209c07480592b1a24348a081b1052e1ad435c88190ef21b741e787f684cb0fb41f883f30e2e0994771958d1df109961f983f107da019413291112b1a43ea132c21301a600f4132806c8e2f034c1f983f1007a03a4032805910e61c5c88880a521ad21ce06983f11d564cf435a86dd0db23bda433c90d217d09960cd8077037e034c02c86b50d76099436e870b052e0a8c3ff893f03cd029603b80a4908f0fb41f8882707e600f4074806700ca0164846906d2152211c74e80770196563483080a583e2029499e83cb2999211e423958d20c1211e032906d007a01640f8841d121a429483d807d073a53340d840a583e201dc065933d0d6a1b7495a950702760f340528230902f004408c812f026e0fcc1f883ed007a0534074806700ca016440b908d20da42a4212958d1d3a418420d807701964cf40f895312149205e08c84f3002203a440b86d92b71205e069803d24561aec03647178c96125209bc4c509ca0fb41f883f3029a205c09b9595007a02b40328029003241ec8a6914121c6034c0df83c72b1a145c85f933d03e21c5c35b819303361c447649351042d04de0a68136904f464468c413786e200f44408897113604dc08a93231992243483d4817829a03a406a803d00da1ad436e86d907e2019488786d907e24db427c95fd233513ce00881092aba13cc0088151105913ce00881190212018c40b816509e60f3c42044f3902e0044084806302ca20546da80651baa04bc08c882705e6384443380110212018c0b28e3108b2211c26284f290cf06fc0328dd501d250446f9829701b24b242438e36904f20540df80651baa03a405e80ad00b21ffc36f8827258a036c06680d91c6235346f984211c360e5c02587851bca09e4167482780ca375414b82a31be6250c708482386f213b43de8766902f00440a78db4825f0044084812f0022018c0848163105904e6021807701d206fc36d80cd0d8a1b04370869d0f0e08a409c47e38e2a085a3e9d191017e02f4056940908ce0b3c20f95508db30734364c487027515ae134808883b30b041bc413d827a0fdc1fc91ba827b467c1fd91a4825b0fe468b4119825a0044033813d210e046483c81d900ce33144868423084a15aa0ecc067007a3a6406581d90d921b1404546c980ce3a6406581092b8600f49c8456ba12a0fdc84f41d980ce3a6406580631f4e019483581092b8600f40c98e8103b242440e595d483b3009405d8189061202f4056806706fe53ec838933b00ca019c83581f9053a032c9b1931a823300440338063027a3e9c074806520d6042409695c3017600940d882970d6a4bbc36e936d212204640c981d91d323a04a7d818920e20c24a6541d9802204b409e8067210e04640c980631f4e03a408495c300ca41ac0d886b50dba4db435e87370d6e1c4495a829701aa00f40568019013a097416283770ed2076485183fb07f2) (q (ReplayFast.packedGroup 6 0x1946d181bf029a03a4012811302764b2437082991b8a1c246e581e903260654a7d8d90822701942438dd6802f004408c812f09e6029405080f302720e0405084f304c2004408c812f014a03cc09c84c5092613941f78435029a03a426e83d30796121c2458485002e044c0fe807d1c5907f606d81bf086a03a402c82f5258a1e2417885d52afe07f42028c8723ed044e0088119025e13cc05280a101e604e406d81bf086a46440a680e900b2044c03e82f50f164b143c481eb03d20bcc204819506ea536c2544113921a37ba00bc119002203a4279814d025e029405080f3027210d41f78261092600a400c84dd090a122c1e580db037e0f1c26284e523220edc02c80a305460a5c15286cb0dce1c343ff81e90452005c08988968d9704641e5845308560fbc21a878f0d96253c37285a311ba10149ed82791bdd1b962ed948d0fad1b2e31987eb0fe21fd43cc86ad0ed2176c2d1837508f22324aa8892289bb036c0df84e500b220844b3813b0dc24b2c9648709052e07ac251c6ab0c710e0621a80e900b236c48ec807d073a56346d0804903e2005c3c7840484c3004408c812f09e6029405080f3027211644ae84872b7105ce951823082730534032805902e609846e981391b6509860b99191076e0534130838087a3535c2764381808601dc074806500b20e046d18dc71ba206fc06686db08760e7480586c50d821b1c370869d0dde1dac3c3870b0db20b7420482952b650e0604380590272369c6d894fd052e10ec1ce838100b204e4021808700ee03a401292c505ea0bcc36187851b56022c6d2819329f6363a09cc04300ee03a40df80cd02721b6a0b9c14d01d201940b984211a9234ec69e807d0876128c1e88d40894746441304173a32236cc6a5842502e624346f84173884a06fc715843b00fa01946e99191029a03a402c80d9052e13d43c592c5090e0bcc70795b909ca57f40f481eb032a0dc433688d71b3903ce0509191025e106c48680f282731b1436186e105ea04ec05383cb027103ce40c80a1083a10540528119002203cc6d98da71a7610d48ec80dd02e60e060e68db682e7010c0328da3052e016435482692b1a3682079c0a1083a1054052814d002203a408c806501e6352c69e8d41086a0f42079c1bf014a053400880e90232019402c80430336033438381e10d86116417a8dd3052e37c2050c0a509e6004408c84a301e605ccac1814d0702137407484e50d960e5c02581bf08321b94050844103c2353a372c06500b21b946e381391a811b960df80e900ca03640f08d3d07a30f446a746cb837e01946e68deb1c3a0a5c06c848708824b2226ec0e900ca368c6d382971b6e0734220848725921064a7e4173823213cc05280f30702128c097814d002203a4032805902e6137421d839d0d9637346d68deb1c120a5c0df80d92b611b2e074806500b2012c3658da31b4e36ac14b81cb26da0bcc96286df29fa1a6c3c281f11b4a4cb46d046cb809603a40328059037e1b2c6f48dc726da0bcc15186df258a1a6c3c280cd03e2376c6a0932d1b751b2e0df83eb01d2019402c80d90d9637646e5864b06e60a643c5939b03d51b2e06c81bf01d2016414b92c509ea121c47744dd80ca01646d88dd11bde38340df80d9052e0dcc3c581eb09ca560a0b9c11909e6029407983810946053400880e9017a019402c802709ba36c46e88e171bde06fc1cb804b01b20a5c17a86f10d861a6c3c281f11bc236fc36594b904b6366c184819502e51b2e12e827d2862352226ec12f017a02ec26e837b0d960d943348665015a006419a956e8d9719ac21644f5837e036496444dd823213cc05280f30702128c0a68011087603a403295831146323c6398c7718f20f460e6848701b20a5c964438187020d4c03e80bf015a106464283cf9146119a1c0c35300fa01dc05f80ad18d6352420b84f508cd0d4e03c807700f602f405d8025004e0d4c69c8d3f063e096c19e818886a701e403e89050832366a17ac6df079e1b3a079c119014a137425183d1052e13cc097872701b20bd432581bf029a00440748059102e1b2c394835307d211640f5878b00f6377c99680f286a7137414b872701b206fc0a680e9017600941c0936d05e61b94370875b0e120d4c0f38309032606540c48d9c87033864025839705ea192c39381bf09ba20140a680e900b2383c3e983810b1a162c282881f03ce1e2c7078c8b00f22094ab4881b259e207240fcc89017602b401280190326065404e85311b3a4f1c260818a8fa706fc0748059103e1e2c0f388270fa6378c3c286ce8e53029408c8729086a1f4a394c0a5094604641e884f3025e1c9c1b98371102e1b2c26e829701b206fc0a68011017602b402c80250032211c1f484591c12219c0f48193032a02746cb825d031253ec1848ddf03f24c6c394950a90cf06fc07480590f1601ec03c8ddf2976365a423c72706e6137414b80d905ea192c0df814d01d2016470c8e0f072e012c40c878b0d9e1e146f1939d104f00940c9819529f6367240bc119014a137425183d1052e1c9c06c81bf029a0044074805900ee066c3c581e908b238641cb81390fa71104719478b8e121c143708787079f0f3c09d44a3814a13cc097814d02320044251872705ea06fc32591432b2a03cc12e837105061b2c021819b0e2f03349ef44dd80ca) (ReplayFast.packedGroup 6 0x182c197472780f201eca27470d856a031a383d25705d51bae32b865912ed1b9e30283288dcb085413946af8d5e479a365c72d24aa1cc417485ef0cbd1a6e1ad86808d330aac11f464380620074111456b83fe08f2279c5a10a3d13c606a83cc89bb4aa4037449d82aa00f4a0e448b82924f9c0b5440184be1b321e6d3c90d310e7e0fc9560870b1a2c341438180a6049a1a9c0e309f509962be8264863f0fc409e431b8aea2b2a17acc03022a291a178cac904cb160457f422d84020882114c511006d07de30a92990ce507d61b7836d06660cba0f6c54f2ae9078608284b323d906c60e994bc82b3154411f412f8a2610342cb411993d608544fe411383aa0db2078c253051102ee2d48675101e1d243e682f70be61512054c33b01131a341c6405984f200a6028809c80330b648fb40178a7e55da008c0630032005c0088029021205947d58155105900a60318d888033018c00b8119003200a46ba80bf015a119c1f880631f5100a600c8063002e04bc08c801100ca00a401e83ed07e20fcc0aa80bb01120164ac18fbf1cda243436d89071f95016605d806300ca016433184c12b6a02a420f84171f763fac7338f931fc607d403b843b045a3f1a054c06500c602a47df8ffd1cda3e5c20d958d00ee1b6c0758ff702263eca044c089084a108c0544089817e02b423383ed0176055406983f100c6019402c80a91f7e10744868ff71f9601f421d829703621ad43c381c31ff500a6008801700c6022469b819b0052006408480bf015a028442784671b0d028626481b88113005c0318c7118de006409781192b0602a46c3842507de491422c864b121a25f46be86390fd617543df40298032005c08c80bf015a00a41db83ed08ce233a014c12f0032018c00b8119002202246ba8d810052361c21084151a6e3614021843b073a1b6c360876b080900a600b806300ca35e40978119002210d492280db2b1a35dc02481f1070a35f414b80a1005234da050c4590022066c1348f7b109d0226335866900c6042401e83f107e6560c0548ffd2b1a3ecc7d4959901a64cf435a86b70d8602244868fca81134ad403180651f7e07c414b8231079a022473689051f2e01e407595068113066c2b54019802e04bc08c8011003202241f680a1114602ee03191911961028605e80bb00c602840ac81bd0382070c7cc80f11fbd056603180bd01763eb40e481cf1f1e3e8c078c31b06f60d92050c3f307da00f4031806500b202847d28f9d1f5e3eb421081f50882397c7cf807701960a5c36787870d861ad4036958d1f3604342b540a187e60fb4032806300b2034c0aa80a101e23fa47dd8feb1cce11040fa89051f8e3e4c14b81b100f24a72078c06300ca016421084151ce639847388e6b03ea110403e89571cc502860aa80d3007a13940f040898032018c00b8119002231bc6ba8d8b01e2228c0508353011234da050c44100c610844828d81083235cc1cb8d8501d6065425284090f1a05d2044c063002e00646378119025e228c6c580f1088235d427784e50022010c066819b01123634050825d067a556ca0f40a1802e018c0328d79023214ec2208c6f025e02f405688491aee02942008d7c8113018c0328d7900b207d46be82970d9e1b0c2b580891aee097442440298052018c02c89051ae610740758d851aea0e740de92b2805302f4031802700f601dc03c8d7b1a6e35cc13f831f04b5006600b81f700c6361c922811901520064ac68d768033018c00b81f71b0e04bc08c80a923221314922864b002200640508d7d01ba0fbc21a80651af2016402481f1105a22d440c889b052e0f4c1e586192afe08c431987190fd21fcc34d87a10dd603b40ac81c3091d006692284c5232213940318029003235d41e3958d0a2e35dc0f6890d1af907b603180651af207c40a682970452018c0328d7903e2012406d80ad00321b04382870f0db6085c69b825d058202740c981ec84534ad4425823083ef046400b80a900c60044084803d07e20fcc7fe8fa92b32034cac68fb3267a1ad435b876b0d861b6c736841d1fee10ec09cc39d080902a603188cf07da0fc47f24017823204e41f683f10152005c17a91ac802f005c008813902a204642798229002e004409c8151102a04641f983ed015213cc074812f017a019402c84e509e213bc17880d305ea43fc439826503ed0bd6008813902a2046400b839e85e3019402c909920d2426c0e68441090e07d4afc9076827302a400b84f3002204bc08c8139029e126c3258db907d636b2114c229093904e6054801709e604bc08c8139109a192c42084871c3a0fac71d4139802e13cc318849a815313cc09780a9027107f623684788273005c279812f023200440fe813902a200a400c83c705e222bc321849a85e301946dc82f10a76368a178c111129909863cc87b909d908a61cf88a883fb00440a78139802e13cc09781190052006409c86432b2e20e209cc017093613ca079c67323d618da054c64b002e126a052c1f12afd02861c38306802f13cc008812f02320294050919101e604e400b80870152198c26284c12b6a13246c7884e82271b041ce95068153004408c84f3025e029407980a10272005c04384530855005e08c8011025e13cc05280a101e604e421a84532322019400b80a91ba234f422c807d084a044c4868dc68227))))) (q (q (q (ReplayFast.packedGroup 6 0x1a127bec101028d3dde1608f769ef718b43404f778bba48242d383410f153dd61608ab09b97372c8ee47d9a8961f642ec4f7185822ad2253cd39094d3dbe16087da8bbb0b042ee4f6b8f5212a27afd47b24813d7693981fc9eb7193417e84969eaf134c6374f558682350a7a9c46f099649427a8c32f293a0caa7a5c2c10bb53d1e1608cfe9e8b00c401a84769b4704446d14e7194f60b0455b4cb19ce2538465845458fe21f2c2a24f3f8b4e19fa79dc111107d3cde16c92688edf1a5c3b783c09e67084c2974f2ba48e18da794d1f929d53c6e2f3951c9e2f3ac43a182e90bde17a4a264f1588da5492789c5a30c693c3630d8617171102ee31080ba9e170b6430d82f6804702040118ee69e13473485784e723a93c1e76783289dfb134c92c4df18c2a37c277cd321099634e2774c44f1b413b9e195832d01063b3a771c08101060cb276ac4e722953b3e17182e5006d3b3630d861916d11f4e3e98e9c9d8b0d6c1c64ec388b24782758c7f528a93aae2168ea781c2119a752c2c106e93a7e2c8860c9d3b1a341ad86829d33132c69c91dc8ca7160c3294e8f89a64bb4ae04e73ab4619d246ec10911b939c62d485750bb115a62b485651cdf11449174e6d8c2255b2734cceb0692568a733c16d095931ae635872c85db550c1764e63842a37b66f695189cc3160446b4dd58cb2375272fc76106f138b62d385da9c3304240b681b29c27134c9484e1184d20bba6e5c7a50f5936863448da0916b0ccc45a868d1b95383e160821513153836026809c9c1707740ce4d49899e3522704c3490ced381e10a8a7a9beb08545404c5189ae133c6284df3842a29e26f8c6170c323152383c6090651068616c810d0e0e06826f7d2210acd37b62f48c869bd703640524de9869248226f3d2551b211aae35586329bcb491c97d4de38692262a6f0c46f1861377e33584c703160cba6eec21514e1354e6a986329bb7044423d4dd18e8637426ecc3bb08f1375e16b82d49bab11b4a8e4dd389ae31326e8c5e905d1373e0888c8e9af3077c6bc4dcd890e39626e5c35b0dcd371ea9f847e9b8b134c3394dbf88d6550a6ddc2d90c4a1a9a299c5330a5a0f14a3a49958f7a1e9c3ce861f08d6134c4ca4db788d636c6aa188e69b4b36943fe4dab8222265a6b0cd6123c5362619b81831b1136963ce952e9b4754fca9746ed82661e7c37681569b4318a433f45738c2e15ca6cdc5a719d5364e10a8d9185b20ba2394c4c3066e1ca21d9c3b32ac523d647a865e9b1f0ccc9dc42cb81c60b2a6c5c1830369362625b85fd0cd9361ea4a865e9b0b11a423e4d83822a323a6c0c1df26b935fe1a4935c9af70af41444c8faa9e323a6bcc349190935de24a90ee84c3098423f4d7584260ba26b9c475030e12da3e9c6050fa515ce2b986329ae31d043a1879d0cbe17b423e4d6d89a649f26b4c4d31e5d359e9aa88128dcf1b9c3414c3b970a0d2461d4d658602058a6b1d2250a41358616c8f0c9ab702641464d59a4ca4a1a6a9c7eb0f5647726a8c44708cd15e62bc8afc9a9f4a2c31c4d4d8ce6171c2744d4b81860db26a4c4d31891351e19c93b89a8b0d0c4914d438d1222a26a0c349124534fe30c944c9a7b0acc69dc1d306d534e63d594789a6f05b4a274c7d8b4231f268cc03300420492674cce90c71345e01891ec9a2304441754d038c1e1a3c3364cf98212567a675c621069219d2674c4c90fd61e64a314cc98f5e331e4088672998b1a3433f4cc38cb654a265ec34725f6497c9e947c98f3a1f22659d23725164bea1dac3b5074e14aa483c57518de241c4074cb18aea554a655d26d0ce9329e1db852a994b16a42ba8368992f074407e818a991f18dc645c7eb0e761e644404c879e1a18e2642c73d11cd22d61ad88b4990715ec2ed4c7d8af6219a63dc7bf0eda1fac92a8f4b0c6531b62c1850518d931de27f85710b4254521d0c583074131cea49847c98e3192c6d44c6f8c3a56a2636c62b0ac531ae92a82ee989f133c2698c28933f0454088899e92df04544b7499588f212341f484e8931b11b4a24926108f1262626b8c4e92fb0454088899492df077c47394b506f124fe235893e92d753d470049678042088a4b0c5f90cd924ee235893a8917122c0b448b58d1a22d24aed44f24d64bda404c8090c6d255e08a9286929f0eec920494da45e15b24a1c11503be0984943493f822a24ee30c9470926b3cfc8f1492785b20454aff91e29247517c8f1490d878a086c29849078fda4bea482c5a929ed23be92a88e691bb084c17748d78cae1efc3f592fa919f045423f88c9a0260bba45ac5930d0922a63148682913703dc0934897a62e19d2440c47b0bea0baa43cc65b28a521ce08a891290db195c30a944c90cf4c0c31c484f89a607da1e8c1df07a121362b8893a9097035c9d448498c4252ca423c15f028d001e06b8006908301dcab8483980be53fa416c0d72869209e0e6922c8d4b035c352431f88a60c7a22ec04508b920161f98804904b57a4af54821839255aa40fc4c12a9512be23784ae903b03449fe4245853e091240dc43b100d200e150880290030184400473189861cc202cc0df00b11b6e02186da902f1324add481586921f423ffc05d0ffd1f9e06587e68fa70ccc91d478d8d12571a3c5c68924c51e1615891f48eb714fc1e64731830612e2394c183096e) (ReplayFast.packedGroup 6 0x4502807c19b0332403a8a0caff0ae22c0a6facdf515fd17868a085e0a68b15ec2ba8afca687548c06353419c02054c7ec5339829a0512991c33b03694c5ea86825aa62b074c192941a831712840c55303aa1a4932975d34105894b46318858ca59f00ec03752cb8b4616845994f0f8c322dd26bec2e1062135767878d7d1ab939e603d80791cf11c867248e430e42391a80cc03500664062962c197008a022a961d0e905e6455a95bc33d1ffd4ac628285830a594a7610382b125750f663be83d9001f003c00a8224a5330abc9ad9210a523111421c84e885f7017402f82fa8b5b12fc25b44d58b5a1354339528b857208fa93fc1112b3549f62d08deca4db547c9375263882612d2930c057074d49663dc880d28e613a2928c7bf0ec2491e7aa8376a48b018c77380fd006d48ee2529016a47314fc29c917689e30a5c27850098c4240243e846d180b61b42916c03d01d60654069817521c201ba912c43b073a0f5a90cc0eb037a05d2107c25b041e165a8fcc1cd276d3c3e0aa81531e1d47d628385988f031e643c051d99b7e48da8e2c3410d0546c606a8070868b0d141ba51af8a1a51628d2c61f201219da8d1c60328ed467e2cc8243289d466e8b0853f22ad466622181f11cbd465e207943ca32b05bc9905191822a239a8c7c8b50969460e16d8310a29b11ac24640f38b4e03ca8a4c0d303ce4bac037514587da46ba8a1c74f061d4506a708632a27705440a78db8a273196c16d86a6a25354843195127890e000a88ec2e106860bda88cc33528a14446a2c82530e0d38460a78e109d8b1a347624ffb81363fea7f5c4c31fd5443e349954c81e30cd4078445d819e1172886c68f294d22a634488a89fe7130c7f94bd78cae2f5a885c05d258942460e0942a9f0b034c7c24e5f8a7e4b4400b4e11837e42423fbc3f7008201ba003c71d0d7601b400282308007054c00383f124561fdc0098003284509ae708865d04d6543c72f4e118f7e1db43b092551c220de2883c2c9058e031a882c68b097e13e27c7d52f05b63e3a454c6290cfe0aec45445c18c5a17043405103822a48da880c61928cd43fea2f8632a1fb11b4087847b24ca4a3a87dc35f06ba031a762c3331d8943e626787d0a1ef0204a1f507180fe02142164825904a386c8388e38900f10f42528806a1c7180c302810680470cdc05a80b706da008a856c0af215935f60aa814f1af9438637886b6a1af0ceca1350d5a8d2074c0da50d38a16086429650d1837206d407b930ea0ef41dc5fd50c3806e05fc7734cab89a64bd2499c34719564bda48dc91b1b5224cc6af50a585b6429285fc25f06e92f5e32c865b17ad42f633890c2a1770204041832ea16f19940dc4d179a2e096a856d1ed03690e9e04283a6a14b0d1c1884ff383023fca84ec2a9055e166282ec5070a5a417483ec0570a553b5676a907c9f1b18241018f8ca133074407e8144a12f074c8f650938062510a1d3c3a7006d4246074813a8e7b1cf4174508d8c42521a83cc4872a0541de5ee8343175541ce1a38376a0e30fac712506fa2b646143389188a0db05f425b4bb78c2a54b4a354b6596ca2eda835c03d00dd41a654c8aad06862afa447c88f268a2a1a832c1010c19418656e81fd15e5417e05880af06d5415e82b917ea0bb141c2ce932b0a59416e6f8944c911f0d241a68a9a802300444474f898c2a3e22079c61501e5313e02f95f8976f2edc1a68b709857313c6155059868e49bc98b8312a0af460c3389158a08f11e40fe846b188d411654784cf152140f68478e051fba457c89c883321e5409e04d88cc912f0d1c44b8312a03f0d1c1a48b5c986737dc7b08155210530ae61584d71865406617383aaa02b01540924b67975a0d345b34b6586920d1c5b25013971a2f2c8ef8be6a017130c0be84baa0071d244074fff898e340a7fec0f901f618327fdc4c908593fe626184b49fef256c97d4fa59f4a33aa7fac34712093fce23a84b69fdf0d0c4c548af915e141c129859d010a166419e809b099224349f4840d051e0abc10c82d3015a00dc0bf81b49fdb19f430648af8c223fc412985070b3a16642278fed1fde1814042833d0136132448693e9081a0a3c9198ecf242222bc2948467085d0d5e1ab93ec9fe3131caa84fef867a0ca4736838327d13fb619e808f05920a327f5c18309753fa605880af06d93f9e2358ade9fcb0ab41b64fe38c3218d27f0c34906e93f7e10a8a749ed73dac3fd4fd58c3e3f1c3394fd18c3e135c23794df0ce53f36347849329351ace1a486b312093f2e19b836302f60caa7e4c49305fd37862368de08a1f119423180c68453143c1144fc7a4fe123a404c61510113f0e30c861b171d0c160a683049f830b6431087ce9f7f1cac3b04f178b4a085478b4fbd8ed61b02782d01308f9240e782878c8fab240c3ea4fbb86823ed630f846f09ae537c9374fb3812e0282688c2d91a213ec610a8a829bcf08546f34fad85b2189c3e74faba95a49ba7d4c7bf0ec207627d3c61f0c422c3a7d2d26d1b2131ae10a8c6b04e53e8e16091e11c5b1d941ba47d7858253943df83410fae38b43c54f9d8e761ba27cdc15b03653e6603393a49e0b0ba42b78f049f2f044479b4f95899613aa7c9d41307cd3e3e088953e9f1b14ac02b821c9f1318dc8f586748ecb1ab43b24f818b4e36827bfc2b50d1a)) (q (ReplayFast.packedGroup 6 0x74caa594d1027550e672d94391c91502e72b814d2816396cab8d3011c95542e1f28e50a81755ac0a680c128163914a8f950b1c7955ae221843f1ca255a69108e52a8170a940dd8e4101a6502c1f983f907f6394472783df1ca9547e0a98e40a927030495d929d03fe391c721807b0542524c69a5439815e03042a893f505a60904a8f420ba872082c72e8d3501a639340dd805b25fa390c01f928b253a01b42af8e470d723944a9295678882396296ad2d51c7d50e61058e5d0182392469a8e4d06e60a64069929b1c8600fc975825f1c8e47bc1208e510a6a164ca1c8e52aac74a7403d8e46aac309dc167420b8b4e4d2410582070b31524e72094931cb1552eab0855f2a95558601a95752a97373472845598542397414a8e490ab2552aa90d5210a6a4a2aaaec1d50295548604f955d1c924bf4a908e42aabb0a54aadd29d1c8d554e0a6950ba57600c40a354df88660e6420252798b26391a3d9c5cb1ca916d629a82b11c8e0aac72482b91cba0174149950b0f6616d43388e58827f002c006813e905b08d4371956685170a2c12f8a728ab334d42af8e510aa2396c064803f07e601c435a92ef0ab25304724455981c639542ac8435087239442af8e5c8ab339040718e55019202bc01f853500f6324caa98e51105a49e41508e5d0ab21574a6f8dcd1c79537e0a5906581fe419293cc05b24f2537c3c3555381c6395401f85571cb60feca7f85350d6a4ad40f98e450abe155c72e85cb1cb507ce0f9829d0461552e0718e552aa634d40718e551c82552c72280b12aba3944aad823aaabb390469a80e31caa03246e68002aab700d405983e6aaa710cc21a8e5329323942aa5c07b053a49e421b8e58aa8705340a9953f828a38f2a9bc4872a1d004e009801502761b8c1185531a4163952a96c2770599549e0e082990f0d549603d829f0ef14dae14b829d1c924dac72352aba55607aaa66c1cd03925332a91c5cf1c91548601f9438aa3f0ce4147551986fe392aa87c14b1c7954362e78e5caa0f173c72a55038bae3922a7fc0d700e153f60e08e40a9ef4a6c72154f5a4423942a75c0b30566564a88ac07b2229539672394bb1c7d53860df94df837a5336a668e3ca9b7173472d40dd81ba0a943adc3f10eb5502e29c940b12eb00040068974a9b30524725815f1cad535e72081bd299b52fc71f54cba90a460aa64c54d2a6d52f619e808f03713c867908e1b07e246aa790c3e907da38c20ccc1991e412f6e1a38a9e96df2dbc5ed8343175152de5d38bf706862f6283bd07716da0d345d9507786920d1c5b04b6396de0d241a38b6296cb2d9483b54b3a3c62e9a974c0d325d1294e19a8a5293bf267c4ef4991932204340888a0a932326ec08a8990a0db130c83654ad8992109aa53c0e92215527602a8126a8170a949b34175838a48ac95c870b0276502c0ba4ca18c1e0c1c650549b935604544c754958482544c1475493888a49e2a45c60f060234329eac05127a948d600983d69f9319347e4864e94a748d40e98328933b26740888a52a90f3e3410f4bed97da521c0f181dd13e1521e55b81db13f52fb64d889a703be263a5f3cb8d17960d0c5f34bd197a22e641a18bec9bbb377455c547b981a0bd494354798676048a70fc3f107d2387aa3ac01f006a0f1a997c055265d51ce08a9268a8e30b043a6525fa3c6497c8ef48ada86222b2a37c4c727154a9e9538814a8cf132c97a50f78cc6199487b5463a9264a1a9f5c6050c12158a4c2c5a1286226127e7c5a329c93ce684181531f9d04f62b783f302793a5e1a48e96817302e405b808501064fac2cd4e819d023ce2a2fc2131b0d50fea18943ea8ab02dc05a882b06c9514e1a692a4a8a31bdc3c7840890b302e405b808501062162a25c19703d1511e041808126e1510e0418081066a0cb29b8c33306592006400937110414e96316850d274950fe4a988b30ae222b2a1ec03500660b9a9d6c505275950d623984b4a8670cd413c82ad065e074c0634187866a061c1278f06830f00dc0c38ee6a863020c04293da99071684641541f9922507c694542b85761662992c44f27651f9e99287e6a7db0fc41fb93ec938b271408a8992a84b102c2cb5423822a27b29f6d3ed1a45507e1f88d228ef717fc334802d0106006c03f90bb0ef620aaa0ec0d701aa33f20fdc1f103f60ba2a00c61b25be36429e6c057279a0f1a703ce0715e94ffe2f982e8a7fb1844307858ca6e74dcc9124e638b4a398a3e0c7c10a3d4fb668d805727a94f8e0f893df852e08c29ecc0d70fed4f5e08a8a4aa1ff186c87f53d58c224e0a9e5c11513f54dd6333866926e94f262868598a78b14342db85989af70d0c8ef8375048635ea9dbc3432763196c90453ada53a15b29d4c3750b4e549a9d2c5b70ac54e7632c876ca73716dc6d05395881e1cc29c8c62d0b6e15929b1c0d501b203746d94027806a00b4013801f066e3c1a975d2eb2679496e26795c09f8f187c7e3926e8ee70e64202877307813a56235925a976b0d34170830e83332ed40cc8e9497f303dc07d84b6976b066c74a4b6f97f22ed41a68b6e8eb7110c3ad53598382036c36b535588920f923a6d1df06861d329a8c68d21f61a0a953d5a1254d3ce679c8e50a00f4f5c2e14f399e72065c7934e959d2a065473e41998332401a796cf411cb6065c7965141a68a) (q (ReplayFast.packedGroup 6 0x7140538007192619bc33d84e309c21294729824906120d941bd8e410cda139c20b8e548de3002c72894d11c7a005472e8e49002e20040838e4505e6393472c848725aa0714053807900ba209c36b875d0d9e1bc407388210cde138c252882d8b26394a410c00706de164c1848820904f002cab38e5083eb0dbc76781f4900339240838e4529a238f469a87ef1c810c2e1b98e40802f4b5400a8e5d020e3914a688e3d0016394415d82b51c9a391c1799567061500560838e4529a238f40e2800b1ca2029c29f8443002a005c72492d5104e0bcc9828e4c802f00540058e51020e3914a688e3d05520ab47238e4d03f20bcc4168e58802b002c72881071c8a14fca688e3d01ce00940158007002a0324a4992d50472031c72a8e4905e6111c7268e4b1cb2394c1bf93ab100100560058e510886041c722853f29a238f40e2807900ba029c36a86d725461dfc41380171a6a005400283dd02664afa848d3571ca5209e0058e510886534471e81c5014e01e40838e450a7e08ca11cc00b1ca2534471e80e7004a00ac00380c92926031c72a84471cb2209c7294107820e00c411e4107820e396c2a8854b04710c2ea688e3d00f2017418590911c8108e694e8598820f5344005816d0ade041c15c8238820f438c9f585630c0e041a005d4d11c7a53dc0058e45006600aca688e3d22160bcc72680a7260214d4aa59305000e392ca988e4906fe1fe472a9493222a391ca5d8e3f00f208940f88e4329d648baa98c0331cde397401985cf2a614c1615682b31c92391c96a911480174c04018855f0aae4c14005554b806610c491753e59c9a534c723530180660f8a885d3e51cb2534471e8431039a112472a949301ce029c2268e5300fa395c885814d08a2397472585cb2602396aa7bc1bf1c811b8e371839ea9b30aac11c54d1800e5362a0bd4171c7d514672985352931505e0de8e40a8230f6469a540ba822392a2b0c0250056001c0649493018e112c72a455b8ab6158430640a7852600c495d80a690432084729536b87e234d2053ce591c8a0a7472382a51cba164c72982a31c9a4dac1928e3f0612029c07384a510421bdc3c78406a6db4efc728536b9c8a0a5c724800700560a4c9b582a31c9a0094063829d1c8e00c492682c906c94dae72282a31c9a0a4c003936b06de0a9472e844f1ca61144728839d1cb20a7472382a31c9a029c0738309064a38fc252945110414dae15285bd1cb94d9e1528e5d000e112c9b54e9f8cfa3a7a99cc67f0c02165a979d3391c794b1e01a83e2905b0a94243853f10594aa621c82a70ef11fdea7e8e4c8d930aa436446ef855e4bca26ec2a1048d082e34c8e448017392472d85cd1cb9001e69a800b000e39549548e5101860fdc377400b800e395400584331ca64aa4a7a400b9a6a39040038e552926082c72287f700f200040058e3f03a2074c71e8e4d02a613749b647f79c82001c72a9493282e082c72281bb192a1fdc72d93671cb20a8c14b84e71c9a4b1c03986bb0e1607ac2e892088fef4aa472887f71cba153c969ce4b25a6395a3fbc0071caa524c9548e510416391402f81bb0186502c15287790d721fdc377549381b63902a0bc5352552394406183e4a553082c72292a91c7a075472682a3000e395472080db1a6a0fc421a83cd0a7e39749548e3d041639140ea80c3018214d429d85c31cb6350c2c552a99b9a4aa29a4c1531a694aa60038e551c8210d406d80031a69091622093491ca1001e69a820b1c8a017c0dd82451cb6001c72681d3258e390471f8e5901a601e49548e512692392ca0883df1c92393c14b8041257d4d26222843d1cba0eb472952a9800e39340e98e3f00f239040698e5903aa38f4a6892c7041639140dd80c10882121c36c8c4f20f248ac724829d0d76391c99e86c91c85001e1228e5b041639140dd80c3015e030415192a91c7a074471f8e591c8201e40699417000e3924a4994f70e0a4d22a7bc20b1c8a017c0dd95010f0e394c22284411cba39441d6c3ad03d9524e1b89408800f505c72080d30376030c0578373000e4d260f584e508cd001ea0b92a91c7a390406981d11c7e01e472c820b1c8a0a8c02f81bb0e0a1c2c3c38007088214d49a48e50a82f091472d814d2ae2395a954c20b1c8a030c05780c1192639044198e49108f392caee83cf1cad1b2613b9416848b09141ecc0d31c8109169a9820b1c8a06ec1228e510a760fcc1ec82a31c9a4b1c36492a900e509161058e4526a606ec9108e5300fa0914a058e571cba4b1c72694931c7a39bc01988471c95524e15182f3046614d4a7952c783aa39040a98e3c848b48847298e5926a6030c12292c70ddf4efc727424580fa082c722805f0376030c05786b50d761ae436e86ef2a021c2c41c829d052e39340ea81d3048a390471e8e3f08ce534425284e502ee1d340f554398a1a164c2b253539cb21104728843d2ad14d2621e94991ca54b5606c8e408d9306ec0ea81d31c7a53443648e588803035499e424583aa074c72092d51c79082e69a820b0182554c9a4820b1c82034c0e88e3f03aa393405780c100da1ad435e92ef0e6e4aec94e81ef03fe391c7218401048a4d4c7245349818200fca7b420b9c8238f469a80d302a6524c72e934903fe081c7218e47007e01b435a86bd0dba1cdcaa58e4d04161004a1c554b8376) (ReplayFast.packedGroup 6 0x10c422684511c8639647298e5d03e201f4abc82a525460e1c1124281827e3954a498e49017e019c10580bd1cb634d402d80071c8e01ec14e90d90e364a8c1558281018e10c436a8e59070f535cab28e3c8503021414088b28557391c03d94931a6a016c15782ad1cba39343fb92a8850315242a7859e83e70c14724413f9c92001c05e8e5b017e11241558e45070e019c9b48e4703f2119c09f800f1cba082c166825d03e61c6439184dc83e70b340f98e430502392c681830085570aac2ab9558870f02fc2248386817f02fc1cf83d9070f04fc1c343db827e554423343d98d7e0e7c7288d3507b2394c20a8e4f07da394405e839f07b2394c20a8e4f072e003c2b08e5c87b334d41ec83da8ac3110c72f919903f2390c3648e4687b701f405e839f001e39741528e51088634d402d940b05a60b34154825d0fee391c36a81f926f90e7e05f8e510416001c72a83db1ca60e7c723808326d24d94722856100c638f469a94f70d4a0a8c36b439f9ca2082c69a8e5507b6394c2da86e31c8a0a741cf86a529ae38f2371c0bf000e019415593428b6b0f6c7298e511caa16d435fd30d1c8916d61058d3526ae1ddc39181f9053a1a949bc8e5d0fee1374156933a87b7394472a84351a6a524c05f805b0016001c04293651c8a0f6c2b08e4705a64de41568e5d1c9a1fdca92871b10060bcca874561800e56549b443db817e001c04293651c8a394410586bf1cba0abc06380631c7a49e41cfc4351a6a524c02d8e4b06fe39343fb82f32a4a1c6c1cf40bf9ca203141ed82d30862082c05e8d350ac2391472080d3017e395435f8e5d089e16d472c8e5325ae01f441c86d7aa32393235fc2a50d7d02fe69a8e4101a610c405f805b0016001c007844726ce397472c8e53038601f43bc92d72a6e541235fcd3529261d6a2dacd35001e113c8488e548ac34d84335929d25fa0a3a1c3cc93070d0f6e0628c9305a60e1e1c38e4a84ef0fc4a7f420b8416391429a827726f2397429f8e5129320f6c72a920f089204fc21643db817a396c13b93791cba082c722853f1ca214d4a4c8e531a6a0f6c94b8e4e87b710fc02083f70ee6145c2c442778416391429a80bd1cb609dc9fa82cf1cba0aa429f8e510b1252649ed4277817a082c72282c70ac2395412e85351cb634d42c585890a2e0f6c728853f07e239742da8e4304ee54646a19211089e4f6a2dac1f1007e53fc10b87150d790f6e05e8e5b0a6a1624003949907b616d42288e5c8b6b169ca4043db80ce0f6c06345618a6a001c0078e5d0a7e394422487f907b700bc1f3420b8a6a1a6205ec0bd0a6a082c05e943f000e14e429d8e5d1ca20abc7cc40bd9c960f6c2b080bd2661158669a80651c8a018c1ec8e3d0016001c72681cb09c657521edc5611cba50fc00383db1c8a1afc9b480c71c8e5044156807b21b2393438d956b107239621edc5611cba50fc69a800726ca16d472892fd1c860f641ed45b5855650fc00385b487b734d41f9803f0862002c00380710d6a1dd472c953707b51afe152943f1a6a001c062843128220f3472885b58ff21eca1e6c3f307991586a1f8d35000e005c1578e55018e113c72984511ca24d5c3bf86bf07f6524c69a800b000e01cc271d5431c8113863ca8460860b0aa4ab041f59ca2391414b8061292610c400580070b9e39742278e531cb201f41ce936b03e9091672e844f1ca639649b5839d00fa0184a4984310016001c1038e47052a07d6a66877925ae54dc1eb41598a0e14c2007c00f1a6a07d47248e5b1c96056472282971c824b540058007060a14d42a78e511cae192c2c68245079a0fb472785291c8607c411892b50d6a550c99e4245848a3962182d2d31cb505660588158801f112c72d8007060a07d472482971cb6392c72092d50016001c72b864b0b1614d42a78e591ca209140e1800f090e38f40af8144860b391415c85512ab108e61d281ec83eb112c64980e3055e211a09fc4c508cd039e15b80e71ca204e62ab92c70475039e21f876b0271029e8f68e3e804b070ca80401781c61bba00ac2b9057639144198e4c8017002c72895671cb200c400a8e45257a393400a8e4529b2392496a94d11c7a0734018823d0b6a4aea00ad4d11c7a005c17980151c99005e00b8e49001639440128e5d0a7e07d4a688e3d039a121c05380e7047204fc97340159c82005c724800b1ca2009472e853f03ea005471f94d11c7a029c07380071c960dfca5d836d1c8e368403d830501a634d2182c1cd090e0c1496441f580163944a688e3d01ce0aa41568e471c9a0bcc37191f8804b009472080171c920abc2b094d11c7a07340058e51090e029c07393492591005e00b8d34820f14fc0074017a5aa534471e81cd0016394424380a7001e14fc72e8017004b01ec03e882d1c8d005ea688e3d014e07340058e51090e039ca8f92c8801f1df400783dc802b005c00a8e5d29a238f403c800b1ca2029c012802b000e0abc2b08107018e038c69a8e411caa054c21a90791cb1041e00a8e5d29a238f40e280790016394402e80a70862113c22586d71ca6396472a877f073a121c9b583d6802f392496a94d11c7a0714053807900ba209c36b875d0d9e1c8c0838e451002392c1798e4d002e05b4019801d004a00ac0038e590de2391c0fa81071c8a07e40058e5129a238f424380151cba)))) (q (q (ReplayFast.packedGroup 6 0x195c35945218fbe197c3e3874327fe14823adc1390c0e465a39bc95b28d51c861a38676800710d4001471f837e07a238ac1530e3d1bc60aa922c8ddf04340888a36820f141c09c8159103e013c13e81068dc7154494546d78c461e843da8f868dab12d40c746d180aa34641e346c9a82648ba35fc031006a14cc1e346bd80aa4f7234fc99d022a04344ee45b580a24f722b0c6932aad157631686828ab34e9c3414549887a5372271c1b5009a06ca26ec76d0bd6147a258d47d251d10c608681571f3a239a203d41307c50f6680f8b68879b167420e828e873f0e7c2b8857715910e7e565857d15f90e1e2fc9550861700d412d82b5025d0886018801d04410ac61298335051d0aae19e81b2854738b42ed428b8bc6219a140c10f24f5047e0198021023d091662584d318b508ce335838c845f1a4c19d838c844b3c841fb8e2484170a7488a4207a682422a0fac1152b0e11fa0f9c33d02fe0cbc13e81ae83971d0c2d1865e82e3046cacf413f84a6167209cc40f0b39041e04e80e12495039e32c8f2881bb0534091891a817f0cec1c740bd8cc642da056c1d3035d019e06d940680cb170c227859c800b003c002400b80fe0cdc005401581a6449a007c0df04f253c2005c0972185001e205942c800b001c72294d11c7a001400a800b25fa390c2ac955a8017001c7228d35000a005472480e505360a540058e5d1c8e394400782412a4215bc2ae95811ca5018e26194bc800f392ca6880050546393414b8e4906fe001c17f83010c960592003cd351c82005400282971c920a8c726837f054a397405693671caa001c72d83fb1fd248541808e590cfa3f242738ac68017001414a8e470536397414b91ef1c8900169a994d11c7a34d4a8f94d11c7a53dc03180051c8a002c00a80c91a6a016c03292be80170054005800700f601f403c8e471ca638fc103832529f652e48f684b129790016a688e3d1a6a547ca688e3d002a032469a805b192a019c72480bd06e2001435a86bb0d7a1c2c39b8e41058a06fc97485a30f0e01e44894005802a032469a806d017e000400240bd80c6534471e80bd29ee00160338e4929a238f400a80c9016634d402d87870ef24afc62786b50e360014039823107a614d4a85406780c6392c1bf80bd29a238f400a8e41037e038c72a80c9016634d402d8787257e1ad4020807300ce393a05ec07b00f25392033c3f126d9018ea688e3d002a032469a8e4d039639040a980632baa3912031cd3500c6019601f8e4303fe005405892ba80c7534471e8e4d039634d402d80150192018c005800709c64afa031d4d11c7a3934ab18e4505e6220a00ac0bf00ce395400a80631ca202f40328e45052e34d496a80dd1c9e01041fb86d112ea01f4a2840dd80c639441d280631ca248bc0338e5500c6394405e84512a19029e02083f729fd019e0318e51020e037472980631ca21124003806701ce1fdca698e4700ca39140fc8015017a0a5c00590d90e321c8c3c482490612101c2508171014d039e06e8e5300fa018c7288449002a019c05e80651c8a0a5c96a80070272445407393e48273018c72881078a6a4d52073c015017a019472282971a6a4b5402d800b000e0894119800505e64bcc95f40dd80c653d200ad4d11c7a018c7288067017a34d4003956b1cba396421b843d1caa394c96680151c81018e03180bfa9c23902031c00b000e052c0318e55017a019472282971a6a4b5405f853501ba397400795670799037605e80651c8a38f414b92d50886373408340bf9c7a02f40328e45052e34d496a805b017e397429f8443020e22c411282330f0e00140998964817f018c72a80bd00ca391469a800f0a7622c49468e5880c70f2405e80651c8a0a5c69a92d5000e03740fa83f1086a397405f8e4701060ad406380631c7a53dc40c805b0f0e1de436893bb0d6a1c6c0028073026608ba05fc0651c8a34d405e80dd1cba0f240fa80bf1c9a0aec07394f71c7a5014040941681cf019472281f900f610d469a83f1017a0a5c96a805b0016001c3c3877927761ad438d8073045e0534099953e817f019472281f900f610d469a83f1017a0a5c96a805b0016001ca7e87870ef21ad438d8073045e0534179953e80cb02f403282b91cba541c03282b91cba02f4a6d80bf26de394205fc065056202fc15b8e4d017a4b5415e80e706161c82073c1ff298d02fe69a8e4f07da02fc03282b11c8e02f415e856b0516390a05fc0650572397422182b1017a4b5469a85350a9602fc72984151c9e01041cb83ed286d02fe201859e80cb019400380bf1caa4b34729813901ce394209cc0bf1caa01940038449018e00bca1f8e5b0aae503a073ce59017e395405e8d3501ce0fcc0078e5d299a0a6c1ce843b00fa4b5469a805b0016001c3bc92d7027254dc1ee413985364b5469a805b288a1ad400580070a6a542472184e32679039e21d807d017e395403280bd25aa34d409c8e5b001e397414d80e70d3e1b4429a803f2a12390a073cd350016001c0e781cd1c9a38f407381450d6a05340394139817a34d4003943f018e112c72e85370536533496040bf817a0af405f95031cb502fe05e80bf0aa2543205fc1391ca202f415e80072a4608ec1229558817b392405e8e5b017e04fc72285570d3104fe09f8e552926392405f80670416001c140936903e6) (ReplayFast.packedGroup 6 0x1cc600892dc8b3f1574180933106c61f6432e8d090b3e3ac43a187311a16125425f91051ae6052c6578a4b090e341491094352415292e5ba8a4123222ff2398d3310bde453c08482ea8b3f34243ec93311a5a167c3948731092a164ca62459f9a16303c99883630fb2292c65d8caf090e3414910859f0b6e53ca65dd3e7297e328c65d819519814cf62e68374a6774f5c60353098aba2aba696c7d91a43180ca3f4d13858229ca677c5b7235d32de1668cf6982f0d842df86808ecb07643b28e568fb3196456247d3898219b22aed33106b61a342ae87d9182e463c3e94c179a86196460c8575182d1f66998835b1a8619643ec84530fa6463c8878bff1832290c08a93088fa74cc41ad868d1a861a142ae94f30fa652fc19986e7048212546968d1319de348465b848705e62dd23ecd33106b61a3434285a70fb23a7430188b5098212d23eccd430bc6197432c87d91831463e74e8603097e463a99bc5b72aa94806260840f28fe12e4900847503114cc632d8a9ca5074a0c276530d82fe46e28fdc65923f54196008922d04a604fc2cd860914a6005a0a2d06502891c5601f8714877f0e5c1df53098bc617b489453058d260cec1c953018b4e33126d8c1151b614bf66d48e0309ce37fa4cec4cf13391f2632c863489e71f2427952f385b2368a85fc343217e477a974c5a12899403e16c900ea5cf0cf404d82909ef71a2c7bd46af8d5e490296ac34310714b4e31586508a8b13fc2a252cfab7e46ee303947e8a071404281514589fe15c428f4ef984b20cba71ac16f1df10c7e18f8e35228a46ea714c6170c362a5270fc34101110c7e18f8e1f1c514b269cc8d429ae34884a404c739ae20bac2f785f518e5142e28581ff0a5900568c59177088245dc84791811fba005470251538b96175c8a952c78fea4bea8e3d1c70af60bc28e3c265159910fe21c8445087e471a962c541078d0dbe1b28cc506dd3a0e03b807d1d0528f62738a3ca5830cd419446df8dbe1dc41e04b998c322e62954c60d254711d495142ab898e0aaa951c473006d4a3e8c485cf22694a3654082c115794456a0480c522293f062838fc110054a0634584f687030e04a4e8530a4f304fc2279458a4eb013c111526b81260ac25eec6570cb62f72123c1f9053a091a870ce4721c201b291cc51504a21662916c33504a60a326e9c079269528f621980db004a4e7a278c3f109e10f6e07193f508960f6c9bc4a33815e030c2334a29945228f45194c659ba63192608c4cf099630424adc95b0c6548661998328a3d7478c8f58ceaa3f3195c6c351ef842a3a428dcc11b035d46368c6923921e5452e8e785cd2295468625f84b8a33346640d7406d807a034c0aa806ca33355ec0c8512780f60a543bc511581c6119a75ec07b00ee3af2885c25323e9359e6b38904805310ac01484268f6f49043c083fc8daf1b5c3db84e8a1fb103ca1650e38b16575a3bfc77f06ed430e2c593f8a16f1684a9c50ab83ba43f2848c5a11e4942063a8879b107d41ee473926b1efd41e684e9408a01f186cb004f358b6e50b2491d00f1d42065474544cd86860b848f189231e6a1fac3fa814f038603a4708874f0ed21b848ef8d7d06ea1c2403d8295032a4cdc06c84f5099a07a252ac6dd1c210dae15d836a93bf0ddc98492fa933f267c4ef810d14a941de12193c8a0e73f0cb004fc18b7650b27d7ca13022a2d6a513ca27022a2e327cec057271d28a651e8a289ed716843894a3d9ed628f41a68a149f33032ca014f87ab0e20fa7bfc3431af93dae1a38343144d3d2e08682810bea49a27a0cf4122763eba79ccf3920f617348554f398bae172c8404f2f822a54a2642c1df022a3212477c8ef0df93c862ca860c9cf306548394e5fa0ee52da72ec0ff2ab9396e1a686769cb30d343e84b998c3618545cc4e41837a390272bc5a31e951bc60de86f09b8b187c6e24e1f87de387a72ac0cd2589394e06a80729ca3195c7e044078bf6101a419c0e31065393e34994a4870f13141c34e4d81c64fda725c50d2721392606592ce9c8f065490c4023805e008a4edc4c513b5377e03b8e78832307440c84d7f8cae35fa6c4c337218517762d185dc929b18ac4a646e58b4a1b92635c5a518d5306e1ae8f7e982712fc6ef40238036008a2bfc4c31b1115e62bf857893b71a4c4ed4c099812306c2698c129c8b48841ef842a8e1b165c2ce84510e19390e02992809c830334a254e3f83a6534a1c1c37d070619b2112cf21044a468271ed4af22e1101e3008609080d38b615b823e8bb70afc2d585da9c4b077c4114e1989a656aa41dc1a9107537363a482f698b7134c62d4d5b88b23cfca9a476f8c063a72281c4ff0a061dba69ac5a92a69331e1938d5b1d9d32562699452992718ac636958f26fe150262dc1df254d313e30f8347263256849374b69898a4e2a51bc16f1ed52776a718632933b11b441f8e19095125d62e4837492cb168c3b649138c2219b2459c61f08d612343d38cc6844b08948dc4847842a213241ccf391bed20ce2258466905b070c0e095e4904f168451d459f8b3e198c99c459f897212d4a0d86030c0e3a7434394bb0b3d20869a888198b7a3312401c59d0b2e0ad615a85c2900301541e347f9826610c23fbc35b0b6e1e2a3dad0671f72054c6e447b3832a3cba3bfd27505ed1df630d86348d67)) (q (ReplayFast.packedGroup 6 0xccc346956d015217fc1c79219001e16348e380a12b6e34ba601cacd180630368e38cae98070a04135835b06661a346118c0d08d618641c791c7183e042417a90d7001e1b9a008c0112551300600892a297fb0044721470d80221c325f1c0111c7d2086008882097c3004466346bf80221afa114c0110451002e008800a977700449664b7f8022498200bc011002d2dee0089432830f00440c34b79802251925bac01126e92cce0089350966300447834b2f8022441a523c01121f529160088d88874f00441d3435780220d5a287c0110a1d29060088ece932f00447734533802214ca3e2c01129d1031e00880c6806f004401b426b95822abc598855d04d616843b6925513e604544738a8884d72cc413582810aba307452382f503be1f1437e876d03464b2c043922d057a25bc5bd47c58f364a1c606426b96621f14344860f05022ccc26294610b42157413584930f1a15bc52283410f16169c7b78a7284d715742d087fd0f3a1c044cb89a90aba076c08781a3250e09ac59749978aba265c6d28a4096671a24307828105ea2ccc9658b59898a5182599c55d0eda49544738b7a96631f142cf8280964f1a24ab64a438eda495451accf911cd275639894588f8b1f144e1c9c30b422b3430c855d2899270e2ae8c7d181d1f166118c0d0f8a18642ae8c8f289a0424acf92ca903304548ec456da44215b23e2cc230623303417a893a85032b041408311146a270c52184c11a8e18a42ae92cb13aa470c2b78b270eda1f143cd881916622ccc1db95ae9667103c2608eab24952cc65048957165d2c9e1888281098228d46a392cb148615743b6879b28f527561888a3513aa2a72521c3112a9228d24e1c8d5138528d65218a9d0aba2c9c5f0930914692c9e1888b31153a0c442ae8b270b42197c3a18a431666440c5204b338aba1a242d087fd0f3a4a1c08a926a964f290c54e82f523b23032521c3110d12183c9028a9d05024b2c5218b330c1e4814593855d23dd2cce18886890c1e48145984a458aba2912598c55d1a860d04522cfcf14e5290e344860f240a4b2c2ae8be116663ddc3fe84530f3a303452192409457103c25c49d585fa28aa3add41b09710c4654e8281062227543ad8b7f05c21a34603855d181e11ac31390b7266e3092521c3b724951d6e5f185a10aba1fec9718b7f1efe477c0b682430eb528fe1ba8243057a4fa24ebc55d10cd2756188855d18f90c466118c030502360c523831125960cf404d840f1e6a30348a0846b19d10c46611855d0621270e00884c10c5222a46a189db06be4d442878ee92342443ca0d47d78992024485644b1867a026c7fd81b70806399a188cd3f18190a062ae8f0f0c521f5c1408bff1772300c2d0831113aa3f345fe8c0108de132c51b9549147d0c462d08bff0aba0c448f78b2c86231a24307855d067248145b48a3f180204340ee84b085031f5c787855d05024b2c54e8a43062230548f78b3086234b2c3148fcd148a5524236831105c2275c23689c2948b11b42ae8c0d183a132c51b927b1e52291c084816d2741290e54e8a2b93523e3c56149d78aba290452284cb0c4e47eca9c84031e6a27fa188c9c3142d0a063eb8f0f0d12183c2ae8339240a2da451583110b420a047978a4285031a2430792050b420ce45b4846d05020bf44e185a10aba2914520808909960d043fd876d23f6285c9718fad08064f4c27e82430b390a06344860f240a168423682810aba265c088927a8623305417a8a47183a0b6c0b790ab2102275c18882fd1c3d270e2ae9263146e2de42658b74850311b42ae828124c6270a515c60f0d1248142ae8bbb14561684a3982d916b11f5e5608f0f0fae2a7483d8ac50b4215746ea851b1d2141ee3078689182a41ec902855d17c22ccc5bd83431f9d1f5e7878a9d25ba4c5496587d70aba2c9c10a85208faf4b2c539855d0fad4c56965855d17c21f5c59952dd8c1e1a242ae920525ba305452193098b423cba931c16f0ff64b8c93152dd8c1e1a24902907b24d605bc2d0855d0ff64b8c6a18341230549ae307920513e541ee5f082f5148e05bc83d8b7aa4c73d546be4f0fa38e2b349318caf8b4215743be85a11e1e32ba931cbbb1846498c96582db16f6186cb0081092b3e0bd2931ccaf0c3230328d4c09b051d44a619c8392a08316f46d04caf8aba18d2642d1b5235212948204c1fa252308a383c2530e0e04fa60bd09d265115762ae8657159d1f66a3f93950c0e21922cfc6890c1e55b22aec7d90aba350c99886890afe167c28388658982103c657459f8aba350c984834126621f64344857f2736498c2cf8c05183e2df46428a488b3f2b042ae8d4326620d8c6d085bd0fb21a242bf8629182e17bc2f692dd00224cc42f78865148e167c063884d1412084c93552638fb2103c93152dd822a5502931d3310fb21574344857f1a8632ec25f8caf89724c5409c459f8bde291c657884c8abb15742cf8eb18c5a342e2db948123ea48849d646798a0e56fa2cfc55d0a0e1f64adf80110fb2157499890c30b3e50c428386111a1619e4a3f8139078a182c12c92a89a171f6469086828abb157424a87d91a1634b628685b72b7d342e8a085851a61342600892a324c600da660c4bf250132ee25f86070c0212d42c794c48abb15743459337060245042c28d0e995f08545234a4b8c1a) (q (ReplayFast.packedGroup 6 0x4cda7dbcfb7149a11bc52752638c32498a831c5a30b4229f27f3c46d1fcd3ede236846b14ad142e11e91d70a15370e8318fb702a6370a9b3c2c114dd4d961af8188a6c315bc9fc4c1b983653b228fc57d0a3d4afe34593369edf4afc7254b518b422d4261ec0b108cd30e62d18f6e87670ecc2164c31986230e48ca8c3ca6a70f1429853518cb2196c5d84f9f8b3a165c2df94ec84b7096c92685bf0d0d3cc62c986809b4f4e643414d5d831a074c34141519aba3cc46d381511f3d09de01f827686171cc418580368ee711643b952bf8f0a4f12590c5a10b462c825a8c5a316a132ee65d947f10ca4afa4ddc9bd107e26ea0cec1db03392cae2d185a116554d2e30d87c8a6930f0c01b4d7b8f7e197c3b087571af541b62d392ce9e3b41b4063436d86520db46c6c32903a60cba5a9c5a30b422d4a6b7cf1d1b1a35ba9a3ca5907a6299a05bc515016d489e1e991729ebf168c2d089be9aa3354421640b78e6202dc0418f5ea03f052c0b14d4b818a352a6e6c51306170c2c8e64bd1816202cc2e140b78e62164405b922687b30f645e84baf8c4219d46e6880e87b30f641a6901f175d4d0e32b934697cf168c5a04bdb97ce2d9e5ed8b66a6831604433531f8aa216625eac6590cb62f52957c6590cb62f4a630d31f18c149262d49248a073073481c52278a263d7c91385c2a39b10342ce4fdd9c0a423c0a98fdc893f16348e3849e9e8310349ed442980fe0214214449f893e461a717c4a51c5d3c767a0815502a63c7289dc033078d38c69578ac69c37386c71883f507ee38e2718ce3107f247326c6d13b1b194b4e91094f329014abe2698acea3af4a7437191f4a35746ac6e451b38d224b4a8bcd1b30a7214ec8bc51b3a1d214dc87a51aba1d20fc4876406580ca16627d0d2210a9e52027afc5990b3602143984e1ba36646ac1fd8e1a984319f43174b0595ee2b647af8b04982303349574c0b9c5218d2604cc6507190c7e6058c091822308209ec13d063d38f671e8fa12b9637fa8a5d14b23ae45442e791cca67753cc6d047c78f8e45a2998ca8b02662b4298ac5831e453e867d083e91bf142960b790368f8f38041f691728a3f1f7c3e383bb0a3e17c4a8e4db587260e349bb82ad283131c66dc8c711b69244e26189129cf3429473c9236a61307049da52eba5ee2d7a96ec34d12094b3631984dd8fd61fb43e184dc896320fc0fe810909614b2e10994009eff00ec38b49d188de36ea4bec3431efe065487f46ef92fa1bbc4e852bf8c060e12813c817074e409a954ce63161949b61e99176830b00ac0c24a4786b6291a35fc02d0d7d000e06980028a6742b429951458b424512383c3350e0d42b628490ac9d0701e47414fc980b64afa5f0c65724d90c7618e8be082eb1a3c7e440ef81de05d25bdc07f16f5324e2c18c9283e70b940f946bf803e1afa951c0d92a4d019e0e18066a48b0fec9f6515381aa4baa771cee324893a4632d8e90830f510c0c34b319dc62cc23e2c7f50ed21fc435682c12752395a1b0c36306c21f128a5d1532295435e26390d701ee4c8a258c3b7096149d669f8a8ca4d74e641c64a3788de135c51b4c6582d23194aae4f759eea29d2931c61b15190dbe225836ea4c30b646e35259970e360c51050698c32186c5c94d498b9a3e22632c16b01ea05a25d1c1d324292dbe6a48c6496c7075434149978c36185c5d1424ba5ee36445b04185866a00cc00e8b31132e092c0c280c6939f2d8c5b749898222273a122c245099e2622711c88f20d1371e08a8dc69c2b0b64a394a498aea29225c0c57516f920163188b80827b04f44028e1507ea388a927c50b0439450e8a1880ca3f7185433a51ef86922b3a8d4c61116d146866b08a98a22317b423c4d41822a36fa2b2c8e7211a053c6a0422984521592883c161071943ee19e8912a16f55d433f50ad878614aa855c04f00a606e2840c5052b1e0e942b4507b898e1a4c9274fd7980212d218dc58106350dee1bd93bc9797196c5e5436b83a60daa7c6c6091f1a14b27afcf5f15c93f1e08a927a9f5b11ac2698fc729520424095816298cb319462c420f841e166a7bbd3cb15a93cbe19d957a9e5352344064e6f874a39ba787cfd702a637fa783c28924ea0a322dac4270b6a10aa774c615099e3caa773d2f7296a4c62767c4110969390e2698e429047196469f45d18ba2174c4114e8f9b062b5a721d2591c861efa733c6572491390e2e885c51d1d0bb6235811505d938fe2db91409c3f0cd48884b81a38e2e026eac0f7024136ae1bf80f0970302a45c087eb159215749d14d898606461a6a2c5d30b8a39a2605cc09099e135c6054ce9867a331e04d84c90369235e09991a4817f1a4c05f42e18b42235a105c34d05c218548f591e31a8a1fac3f487f51092070c3a787450ed211145da82f72632036410544b1899212c25c0c63325f6186c5c04caf8b7216ec0634921807e2482226c5b92ae61134a16456d8ada50b2612c9f318472a244d48ac30ff307743fc4c1f8b6e04bc91793a4983b05ec5974a47a8aa291a117c303045d305615e92e6981f0cf48d44c0d817a15640568682980742640d94311a87a1b22140d54d018e0384a13426b822a36aa054c28104d60d6c6a18ac1050209ac60180a90aba0c446118c0f0b4211ac99d927a8623300c140826b0152303418840a986b6) (ReplayFast.packedGroup 6 0x48b20adc28b001618c426a85170136567c12e83710326127c2c6814d02b6423c8af8ed703821c5c01d8e0482b705340b090af233a3bfc71c81c11efd011665a8c8d19b61c54665400b839e145c10f84d50516132431880450c0e17ec286800b28ee0dec2c38341219a4f7470395e5099e37ca022c04512a62162022c28b039e20ac022833b09920d640bd830b1f36075a022c28b067620ac28981cf0a2e087c1b881930c6207dc28a809101424c3412285a7163e0af4022838906820da49ee4045829a056c0b0858d200242bc86d91d51dfe073402282690e2d091609782450b3107de14581cf10560cec28981f7016202445e88065261a04bc122c259006d07de26a86390fd20a2c0e793951182169c28b93dd03ee30ac8229417048a3f9ca1f482b8c62135428b849f8606127a28accaf11810c2e9a783590711073e415828b09920cec0e791ff0a2a143448385130616046c0d981811241144e08e8fb2839f073c4158dcd0a2e1354145833b10d656fc2dc8b7501223cbc400881e839f13546f886330fd61d3c14584c906760dc428b886b081e04e412184b902da398ca2781ce80170cec30490bb0a2a144c0058a45164601540504b238a2a144c30484c92432002c2ca842c963f18e43f886ad190523062cc859704ae4db20e7cb1f11822c2459088c3164a073c5914b7b8b42219a5bac40f2b7e259c6578802920f143414589210c0e103c8cb900b0302241c04b873090d70a2c26486390fd61e643d58e630b423c9443549678992103c0be84b8924316845eb905a920f132405e932301ee405440f91ec90d72c7458f8b25133a2c6226ac4d505161a4c264833b0cda17e4435910f13b6118c59944d5851618c426a822f8992026c349932321ae567c90385ff0d260ceca3f8e4f212e441c11744d5851618c428b84d50d2647fc19d84c90cda21ac88789db1c9e118c2c683571a1a02fc1818161269e42745ba44d58d260cec264866d0a2e087c27281931b6a0c0c727815f0b1a32e46668c911242337222fc03512cd073e97d87e923d2185426a89070b5232c465281cf13ba117c1a7929e92fb4dac52247c3a78e43423bec5bf284913760b78f1486c33ae429f8eec85c34f1494e8e4a851715ec17083610516137430d86332802084c04c8d8d0b42403c08a8e63286e1df226ec61b0c66398ca0087eb0fe2084c3e186ad0132168426e87c9141913762078c7d1e6a0edc8a28a10851713741b082e1051616845bd8bad201e186c31987eb0e9e25f42d081150efa19645e04bad8c360a2c9a8863496f7168430d86330fe61ef43f5874f201e045465d8bad12fa4b341db924b16f62f0a5d6d091175913761b0861b0b4213746a7863489bb186c31987f10d5a13726c6c7f10d5a168426ec4dd18fb492c229906d0bb12dee0ef845309d90d8673182e116f631f42d08ded0426514404c8b110cb24eb49544099866a094c15880990126473403f8a41166236341b085bf0816166aa28ce6318f604543ec8b0c98fb28142d08cef0fb2288c50e86170f912deea2882e118fa168463d81151f5e2e1432d816f0c6a21e45bd8f0ca8a30b842078f351c5218cc3f585a121223ebc63d4c7d98fa284a5bdc243278903c619a825301e20ac48e6807f013229045988d4b16f5512e04c83c6a88741b4675543f89fe36ea1b6c25306d950f68c88a38a86f196459c536b84b22cc2145c57b286e0ce4170868d0dce168414585a105c218cc3f5936b0f7e196432d8d4f1b062f029b5d43d09bb0edc26e4d4f8cb24daa2ffc4c511c255442ff85fb284d0b861708d4ea87b1a3419c84c10fa6207ca9985f901262082a1bce630a2e16846f681191b0629d2a1ac6930666131433685f91d3950ce2d391ae8fb3103c3ec8706a84f094c88c927929860d5aa0ccbc1232228b22ddc253235e16ec1b654178cae196457953b186824ec2966d2cd0bca178ca8a54118cae1db2a05cc8f1515501e16c865724d131ee63d85e30bde58028e6c5132399390e30f8e42992b187c64a4c778cb631da684c8f31a1113c621a84f09f8303147e04f6b84ce3daa70cc61f1c310c76040831c96f7037c5bd5403932216944cd5263a4c65132373c35b0dcd4ffe2d085208dcf094c37353f785b20b6c54253f586b60ccc9f6c68d071d3dee2db8f7a98fb196c63e4d4f9532280c6a78adc9e3b21ac2638ecf1e394dc630d8b8c983b094c38393711c3e113c60e53eb84a651645298caf00c94f9e2bd8b00a7cb15ec53e4e779cee56ba9eeca831cc62c027ebc33b2b210e9e1d38fd69e3744443f586330bc63c6a888c79922214f5e7fe8380863f46148b9917d1c020fc418f53bd8cb2196c5af53bb8c62475a645c1152a9e322c31953ad822a31ea782c1151e0a46429d5c65b1559353e6a79190a6d7196c51651d7a3ae4dac2c553a9881e130409f880301861d6a9d3c33504a60f329d0c13904a23004a3f47e78fce3e628acd15722b20fc46fb5391853a1c4a585c5a314e92826504919116153dc67b88a788053103cadf880317a2112c014538fabae18c42c5537f87a63412888d1110f7d4df62b795d6a6f316dc8fa52d9a86216fa950d2a125b2091a9bacf350b154dbe22586848adb14342b6536d8816031a9b5c5070c5a16dc2b645bf8b7e16f406345c18d1a0d742e053698486100c9ed53378d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c39986cf0d8600ec86f90b518c23f22869d06721a306f40df9017297e3ee2866c7b502aa42de9728f4e995b32b4336483b881e56fca3f88030bfa12e4225883b0cd942ce94a909308ed1b7e36f95d6a12b18941a485a91ce51b7e20786dea12318448fe508f836e34de1218d368e53094c3944315a46e1ce497182db067a303c121831502da331a83fc343147d1c5619e82910512025438a4c1584263052684c097078a10b2083cd73020e141c09c8259078a3422326c62b0c9941c64fa810d135541b60a687e6881b4b642e141718992026c19e8507286205c4283890d28620cf4acf8cc701ee1034607815904a24d22206d4310a52103410c41718a5a05c48684de9a2061ce43d492e328924da4a274dc586822cc246ed2090cbe0af43a1959f11ba4b9a51fd59f021248dc39c873b25c61d8451f93d2985730ac33a431d867244641298e1f0e0e4734302832d2986113c59992110639068e086894703ba068a6a9c61120f51f3e26085fd0c0e48cc01445cb8cae37a2253caf5094e27f457184d30b9620443de84e908b22b222e5cdc51eae169c57e942d235e2a9c3e7840f15d9129e57a8ae309a6187c8368aff20e237147ab85a715fa50b4201840f15da11bc25385cb1aa541c657f8ae3101e1fb48f3506d95ea2b8c56b8d311602132419e93b9157241b43cb91e91b8a19dc39085a70682387c553506d99f24a1a657c0d32769254e4a98caea0b729d46d189a084d709ac5604fdba3de2a225d5c6250c3a2eaa512cfdb144941168f585c91fc140e626992ed1b8915ce01d80cb0ae53ef61cc85738a923ef404545458c2e15142b9500b843e37d466e5003a8b65172800c33b0c221a348fe4f418b463f1a299c533158d194e31586529ba3197c6e886348b77141c486833504a6516409f8f411662290499294270b7537363158dcc98db141c9d3815885ef188417b90030fa115a628285830c5615a494d80c5057248bc6364ddb8e761e6417585f51bb53fee109937c85ab3f3c16a826e9fdb4f2494e856c9ae335c46364e799fd24fba6dacdb51571086e3b487430eae39e210cc21b043200da651c657133e328a627c4d3189d380e52083309bfb018403e843b0ef13656293864298c30364134938503b60b1212dc25b2789314e6fe8e03094a36525b7cc6116de314a70dd1b5232619c48db48259c36503c4124dad9b5a0fac1fc8dae9f830cd434686e6805313049d480288fff520c304813e8dbf4f6c7e094ec89d711ac30e84d31b8a21647ea880d101e20443cc87a50f7a4a1c24684eb00961ffc1ea86de94a748849aa9297084d0db619a86110fb2141c8858253121a47345988a410576520c529836d23ca3fb27f3c6931fc50c46188922e9fc718448f84fdb822a2e2a7e8c54f29e5033e06791269f67360c5604f9ba3222b027c8d473158110ce219880a86470c8ca674f458dba1dd42438441246a1b62102cf45040931865b78c60882f105c3364f81a82642da126c24d051d22ce26b88b29eff29dc1608ab29e7f16dc2b64dada12a0fcc6d64f39818a4d6a79ac01d22753cbe156878a9e5338b4945878a9ddb3d946af83ed1ec53b3e9df91729d7353cc33f4e638896170a72bc6632a3537c6874844121e137b630c86329bcb51a498e828c9b9b160c3274db5858229f26c6cf39215242cc2e7907e9597268416089a68a672b3c5658ac1158616a442c4171a15a05c48698037043614ca6a7c4cf24e620fa427c6571fc6213c2e38de49a6b13046a34d318c1e1a249024d0f9a6218d266dc09d003a013c2994ccb9e7e30e265ac507005132c68a1867499570edc652c21302b132362d18a809907141c0324c2b8b4e19e260fcf81187130762698c0389d252ac6374bd78a1a1e1498f4a6994d2045462047cf85b6187c32b816f08de3f448ca85a70f5a1ec43e7875709fa467a0d1d25703452f2e08a8ada8f871f0c1484bc38cae03922f8c4f32a390396a8e85f12a29024e04980e4975b187c5724b7b8cae4eaa5bac21513412c969728c0296470d1c3ea4b1f8c3e135c9a1440d881a3fea490c5a10e2d1f563ea8e568a3f168428f49078cae2f2a460c4591c3121ae32b8caa90b33ca46e2482b8cae34d238bc6230b521c5a3bed2211c8a10b2279c5eb0bda15746ec857d09e51c5e26993428467198c119471584a20912127c24f004d14562268c1e89ab006c01783c720e1127e32b924887270f1c4008fb286b3002c28b86310b1a15ec1808d0f16f50c2e20680368157026c19e84c9181e4b9cacf81b5049a0944a0480f705a62334055842e848b130c7f98d08801715ec00542038c063b3a0fbc17f023606ca0e4c40b089652b2022d2ad0719002e145800b008a056e264833b0d1a258474e92070136567c99180f702b651fc84b41c5838a40e47c841c5838a07247ed40458516002c0fb835f06b6515428b821f040618c419d868d07260c0c264866d048a47fc0c994bf008a0284048877d148d01161c981610089091619d868d072613240c994571f3601161b880448407145c00581f70d1a0a2c264833b0c620dfc336858d1a1907de145833b00161324346815b92c21a0a005c00b0516026c264932303ee17ec0ad92f107064fa20fbc28b0016026c264932301020cec28b815b03a64bc49f494c3181e0b1c9bb90ab0446080c9f541cf983a) (ReplayFast.packedGroup 6 0x13940678193008e3abc0d29067202e06f404390e7019643b406d81e90e121ae49ec8dc88197011c75781ad0389021e0238eaf035a000c08f80471d5e419c0d29017037a064c00184e5019e43b406d81e90e121ae40438dc923564cfa043cdc9008e3abc83381a5202e06f400184e5019e064c87680db03d21c2435c933f074a011c7579067034a405c0de800309ca033c0c990ed01b607a438581ad009a01fc1fd90f31f3a03e46638381006d011e00184c70326021c02390e71b92419c06590ed024e39148d540cb8196405c0d381c58006047e67288a321dd032e8338dc90076032c001819309ca033c9f08e40808f0714001811f1f72011c0c984e5019e419c9f0871e823f43bc001819309ca033c0ae90f11b92419c0e181e90e121ae408f8e48838b033483341439c92032c9f8412781b6033c01d93f281eb036c06793930f2903be6e480cf2725000e83380ef21de000c90d812302ba3ee407a920b21d222e40e240f5a1de03bc091815d1f72372400190e7008204240678ce721da079c9ec8ac30d6a1adc3b880f521d648848748397077e12141e085a124f503d63b594de81df372400190e7019e064c07790ed01ea207475740f583ce064c0d2901700f206f406d80cf0002372402d804127b2452435a86bb06e21c2c0f484570f0e0a4c15f82d321bd03be0008dc901a6049c80b80f501de1ad43b58467083243c422490eb100e43a2077c00321ce372402080cf01de01ba07ac00321ce37240208193019e03d2093c00321ce37240208193019e069407aceaf01161b1435c8e4901df000c873800103ce22e490690ec800743bc07790e900061054875839d08423abc20f849702ba3ee46e4849501ea015467290f1090e2b0c1f990f30c8a19b40938193034e15cc80b4003892e419c0ae8fb91b9203bc87490ed0286000a07dcdc9019e1084757841521d608b41f990f308760e7407d93c307b903ee6e480cb007601543bb86c30116064c0cb889b202d03d679a80fb01ea3ee407790e9076e339487784951b9209dc7fe852521e6470c1f9853284ef18fc87983f3038b2b0c0a1c48721e103ee67280fa81df0154672938301de527494b80fb8a0a3ff43158d7681f303ec07c83a519ca050a077c4c9292e01549c1817101de424c02a93830a0e01549c183a519ca3ff4296855307c503be02a83a5006e04948778055270605c40c98277202e033c0ae90f1038a37247dc906701a603bc1c08f9d252e1254315908087031aec36380d300b601e40678001216a1afc72a840104723abc86f90f508421074167843f05261b4a13bc0552706020407b8b79070213240d28e4484d309a43f3422da6e63922067c0cf20cd07b61ef90e8828b16ac87a4143a4520f8a067c0cf1b91047e07a901521ce00ec45c83f7244243b4905909921d6047c80b81931f79033e0aa8f4f264e1ed2064c05b038610dc89386b9267d02363789016801303fc0a54001811a43b4878800109ce419a000d0f100023abc8338dc9011a43b421b80cf0192138406780af0d72435a000c00921d243c404690ed01be437c00081430b9e43d20a1cdc9011a43b487880cf028a050c8734145886e01044254143a1d6419c0e180df21be372404690ed019e050c86e82950d4a14d45e893db0151050e02890eb20ce037c86f8dc9011a43b40a1814504fa08b4294905c828b372413b90b482870e7403e81c300c202348768437019e03240578ce50d6a1aec3ba802525461c2c9ab83d721ca14d424382bf17a23ee40f5867d0b2205340a24001811a43b421b80cf019211848338dc900c202348768437019e03243c8800101be07b2004d0f1028600220f6d0df05360a5487a859321b9050e04690ed086e033c05781ed0f2a1e4c35c86c30286437c06f8eaf20ce372436d8c611c91050e14c90e5019e37248338e5300da05343da81431e9d07b6067808d21da03242304009811a43b487880091d5e037c6e490df072a173c2eb81ed21ea43cc87582390866439a1cacdc900b6419c04690ed086e033c0648791000300046e9814d0f6a426480b400180b61e543c886b900ce000403741ed811a43b42e785d721ea0eb48794009a0ce01dc04690ed21e210dc0f6876b00ce0024910840521d507b6067808d21da03249cf40cf819e02cc0f693bf21cd07b604690ed03cf0fdc6e440cfa35602360708eaf1b9221047cc873321ea372483380e11d5e038c86f80c90d6a1adc35c876b0d86079c86890cd1e9e43c404683df21ce0fe4879854f03da52641ca90eb087a1012046cdc900b600ec87488b91be20fcc02a80cf21e64374046845d21690236294822d04ba02320f3d0ef216e43ac0f390f0a16f03847579067219a3d3c91090b683cf419c86880c901c6437c0708eaf1b9221048668f4f0d761c2c35a805b015e009414c829521ca437486d81e70326065c80b80f729f1436e07182bf21bd433635b86c30db542de8748841015e1ad48788f451f72057497248419b92419c05790cc8e6743c483381c301c23abc6e484450192038c86f829b216e439c02d88410d7202bc86d88b90e66482ca14825d2529436e6e4906721af3924866c14d2199434e19290dca16f0f7c874844301c6437c14d8dc900b60384757803b00ee419c06480af21a6210435c8fc900da31860a690b70f691cce03b8dc900b6)) (q (ReplayFast.packedGroup 6 0x48634683391a5a13043e9840f0f9e12ec2fd8d370b3903f6534893481f7045453140ef8b42418c07e84a701f6418c19c861b01de053431885a109ca131434982f10b1a500431987eb0e9e17fc336811f199a1f7441681951f0a324208fcbc5022a28ba07ec61b0c62471ca8840fba0c618c411785a1094d03e623684b081eb27a46e78c4081d71cdca3582130fd61d3c07540ef8b4203d408480ef133503d649a940a81df567c2d085a31ebe373c59d40eb89920cf404d908f181d035e2e985c906d20afc2d1861b05b243fca88863300921fac3f887e90e261cec3a787cb0e8a0c3c78582f905f607ec07482170e1e1b7495a8e110462034434b898711b6026448c40d187aa14042a140cf8b52288a04fc0950519021e958806f8b0642b42b4406782de1f72026c3491ce5012e02c8067009a49f402540599bba016416080670b4201340258a7700de208c6f9406fa3ce1fc435685a1259a0edc2d08c7c80cf36d402cc04d00960b341808cf720c6219a026c04b06024f94166857b1b6a33dc2bd88bf1525012e166928d043e37d418090b8808f17bc4814043a98a0aec1c24041a7ee0baa017c68d0d35009630b8baa8043444c29d91bc800726847e789a68003419c02390f1004243b427380db009a43ac21e81c300fa000c7a780cf005e28f403387790d9e4ed438286e10e46064c0ca81eb202e46ac01080431d5e00948738001084a014404e90ed009a339c1d2804b1f72010487a93bf0b9e171c06190df2412506c02c82851b89012e000802100863abc01290e700a2027412e807f01fa325ca108037030e0c2419281ef26364372017c02521ce00bc7dc806f010e39bc87a829b0096437a043c02123561ae401090ed01b6000c7a780cf20d63722037c02100863abc01290e700a201fc87890ed09ce036c0e1804d00063d3c06780010e1207a40f58193032a0afc04e8425202e437c13c828301fa325c1d38211096900be149802121e243b427380db0386033c000802f21be012c87a80410dc21c24955404180063d3c074802521ce43c4067804080970a4c01080431d5e0094873800119ca0a9c15090e521ba09e4212838305a100be01090ed0b9e00bc87a40418db239bc874402f80063d3c074802521ce43c401090ed09ce036c0e180cf0bae0afc87981eb04721c2487486e10db1009601090f121da139c02690eb019e01046e44021805e43c402690eb00063d3c0108eaf019a1b6c3608025008f016c6e4402181ae008487488b9008d0086043802121dd011e01780031e9e035c873804b21e2070c02690eb019e03446fe86b900de3722010c04d0002339490583af004200cc2248423079e19940d48046810f013487580d721ce0e6487880031e9e405c2528e470dee1e3c2a440478daa518404e402f9b92035c873804d005e0fe445c90f308920f942a7942c805f035c877809f0526000c7a790e7009643c4067800100de1aec38580eb21d21124905802f018e021c0b18497008e064c13540eb819e000c7a7804b013e01bc35a8293009a43ac21e800112f63d1429a8fb9010e05142258e63081a02a2043c04d21d6074491d808681af43c40018f4f01ae3ee40758e1124561aec0368dc881d7121c0f640d781d6035c02690eb21e210f40e1807d019e33946e4805b01a603bc80b81d101ea43cc87783df01f243a4250839d192e064407d8caf1bfa132c96b83dd0a6a162c322956c81f702040008293018e112c87a82a70542434c87240f987be43a4077901701f201348758dc901a6016c878843d038601f43678789103503e607e81d10102000c0008293018e112c87a829b054e0a8486f90e521ba502419294fb0676003c8cc40f587e607b2077cdc900063d3c02690eb21e2129487040eb81ae03ac80b808101de07446e4804d21d643c421e81c300063d3c067800100b600f4069806f0d6a1aec3ba876b004a1c2c14981e9018e1124874839d244a132c20440efa1e2000c7a780cf1f72372401e80d300de1ad47a281ec81d743c402690eb00063d3c25286f11b91035e0018f4f03361084757404380063d3c0cd804281a3034c6e440c9a4563842026d22101923abc83380031e9e066c02690e70096033c6e488b902850326064841921da013487383e9086a419c06d90f109ce118407a8dc8819701e40de8195195d032691090e8809b000c7a7841d1d5e10540268042811b03ac0ca84892625021e0018f4f03a20234833404d8336419a021d0ed01a2000c7a78043019e57146e44047a0ce033c27290d103d101069ec934d0865000e87780030082011c262877c808f000400180471b92033c6728e0d010e42d401f804d21da1064451906721e243ac142827f01a6070c21e807d21be437414a8fc8809b114c00184c5008201349108426809b021c023804d00820e94a4e929701f24b12043c0030002011c70680411b92033c67292db04fa0a1c86f90dd114643c49b190ed086e419c04380c921ce0fec7ce90f28083000c6e484e521d2010487691ab086a035c23080ef0f290106874800320ce43c402090e7019605742498fb9090e03ea065c04708423abc02a800321e2419c27780cf1baa048420a901717f243ac0cb84a51331010683390f11b92034c87480cf07da010403786b51e8a3ee40ae92fe810f000c27280cf27b24d3440540478006) (q (ReplayFast.packedGroup 6 0x26e434486290f1a167c800856f134a269c32d8cca886f10dc38b89b0887f1414315858325620e84840822d249d10e64c789ab135a10cc21f89b503ca26ac21989b10a0e10e221fd2b10742084c1db88ce88731164ac58435099626e46a18865135d10de2d18171134110d622c8c1c886710cc4dc89b7135626c40f2946b0fe626544d64433936e26ac6c1898f02e240041838499084b0b34565913488472a1c0ef89ec881b27fc54a926115b1080e6d682028813211447340d18c46034204fc33d013d0f7e2648d0883ef0cdc0fb436f81860dba1eec5811bd90c8e0e98322800f16e400343d780ee30421e7c659146d09c62d1827086df03141b740b78a1a02da1e0c11502de4714a6543bf8d1e0e7624984f6871b0434705428d8b464d020f2cac303ca2a7414683cf13510a361e08ac703ca2a7416d8ac3073a0efc560828d01522b245678e3109920e34aa28aae871b187c23583470e424a945f0880d0a325232146c3c1158e2b0456181e5153a0e741df828d159e38c430f838d155e0d1c6278e190baa4a921c6c69106760bf41c683411f590a361ce828d20022aba146c39d09920dc41df868903ca2a741ce90fb14e60a342d193b715110f061e089a903ca2a7456183cf9f1e2b021e0c39d221a0efa0f2c39d077e0cdc7ff83d7158e0f0454483cf03ca2aba1e7c39d077e183c1e743c187ae0f044d4839d066e0efc1a08fdb155e0be617e82f887af0efc3078b2707390f061ce8337077e3ffc54482d915860e741df860f158e0f0456788d71fb62abc1e7c6912ad90f0656383c11a860efa1e0cac3151204cc16c83412a8e46943a48acf0ec60d6c1e041e5959e224c448855d1f9e29cc0f285a10b762b220f2c7bf26ba48243598747101a07941cc43c1a4ee2aba1cec39d159e0f0455789f30aba2a247ed82d915824644a3987390e7647a43b0897519d50f061df83c115820f3c2498ac313524bcc54443cf95860e745678ac713e62b0408a855d0c3e38c4a3192870f2e1e648f487b91a990f061df83c105fa2a2416c869113e615741e78a730b463e421e7c33918110f061df8a8905b21a444f9855d1352251c92a8c25158e0f3c5398339158251cc2d08fe315910e761eb89f3073a3b141e0439d87ae27cc1ce8ac7077e0bf461143d795822a2416c839d158e27cc557855d12de51cc2ea894315850e764f98a891f3602a44f98043158a0e742ae925512ca29cc04c8ac103ce2a721cec9f304262b0454482d907390f56677932b26f10efe1df8acd07aa05c47d989f287ab157453985a307aa15bc8e38a8928be575a1eac5a313ae2b321e7c55d12c90f0654e8ac310322b021d8c61b1bc60d2410983b0877f270c56443b1a6fa1aaa1d6c76d18e649541db8f3305dd0e9e7e68174874b0b8c783439d85da2b0a1ccc2d919d620548fc9243088a070c0524397a8620e5207cc7990f5603e21cac17106d90d7631285a906b90e06166914681df18ac22680ee86c318ac2c190810a5d0d761a487d4861f19644b242fba496038440f42f98d220e3217ac5a30ff9066e17a85a5042a0b0413a922305de066c7d442f5842a169436542f18c2248ca168c2c1157d0aee7c591511c723bfc8ce90af03361272146cd13155d09de6d185ef1b4903f608a8ad4817f365c1f58d988087010c88284bf11aa22a46a1850f03a628aa021c04312ce32ea021c27701fa02fc02186030b5a52fc6b2404384ee12fc07e80bf0d161a0c02183651ae6052c6b241a786c23c0a07eccbb0d1612fc07e86030b5a069c4b04281992204a669183ed1a3503f63458683017e03f40e981830ab103f63458683017e15fc9e88043220a12fc25c8967177502fe65d91050d1604a405f83850d0a0abc07180fc825304a414089db148d0a062319104825312fc345918f05a204a417884b511aa0ce433685f9298a20842c982c9220a03841464203a146426c1f68db88253393c46a910f05a205f415d835d06721a2c8c7820305022cbc982816102520c0c34584bf0c1e1f0a101c4bf04060dba178c60308ea4d9434142d18d1612fc2d685fd24610aee34580bf26de2cba153c5bf13a90a866e58f52852b4fdc9344293907600a2143c4dd099e34e2142c56925610a0e2c1864c84ff19643df427da13a4e0213cc4c509ed09de24d8cc084d73ebc1774231822a31ca117c3f31ed908b683e852c83db07b494a940e83db503c90781ec8423101c29841ed876214c20f5c5090a6107a685e90ca83cf05bc6f441d1a2f246320e2ca6d042a2a4a0decfb11601065e0ae932e830f2dd44d941458232381c0ef8ddc824f187c269846b0cae35a4a31886b0ffa4d0c95281c101b61e9c21c82a7294e123a08fc21305d903f63018f1c81df141429593bf1925035e06b90630b422e1c5c9893f127633e451040d7824e03bc30d85a10c6e1fac3fa873b0ed2051482280fd0c3618dc3fa876920c6168449a8d610426026408f834301ae0dd20a2c5a117ca464441341439a8a277a093d0630c3618dc3f581218e7628d2077d063067203bc264809b0372042449a40ef8b4203bc07e861b0b4218c43469063067218dc49a8d610fd6084c3a78099023e048409384c5070e4e2c6ae82f10b1a0bd465f8515199a3ae40ca93471a45049e2d0861b0c6e1fac3d58935024e04544fe412794a230b456a91951869) (ReplayFast.packedGroup 6 0x4ae8d981e50f8e4d544b5405da366017457b81d50d221c948d9804500ba04ac0b58b7d15860b3c1a0834d2b5a2ef2167d4a9180907568d98ae508b21c948d9805d025605ac46090390682169c837416b98ce309c22c917d26aa1f1a095d1b3076e01743928af7160a03f622c81e480bb46cc348865101fa168c09591b30d2219441c38b47162a017497989c082570e1c59e40fd9c9e01148d987250256195c07e812b0cae05ac5ca8e1514b505ae32b846b280e3f1c511412b98aa2ea46db8c4281fb3cdc5c440cf8d2213dc3358c08808b05ac02286912366121406780fd098a0e72067c725236601140b58485019e29ac08a8c4281fb03f453240cf8256033a0b5c0452366552434f40cf808a46cc61791b3008a04540888a5b090a278a022c04515a2011408480cf032605ac83840cf819e075402289f483ab01147278ad50257134c8c240cf808a1c9456e404582220454022872513721214501405d898a0efa022c05d021204540888e4f0d22194430087250006214c0b383bf0cd608cc72b835303aa0ab4022940524f20b3a02ec111022a017409589f680bb033c34886510c260454085811702220174095c4850005017616c89fb0b5211ac32b84d31eae10d442c8fd5101a01743f088630a05033e244848f08c22a2c08a8a1b019e118c50f40cf891211845458115143611ac08889932366033c084816702560efc25f8fd509ae2872230c48f0912393c24e8b8308c22b5224ece4f090a123c2448111138e118c4e4448fa3662e2408a8111144612144e644898e4a289c392848513122e32242c33b18ca0be2231c5a9086a24842754461886a2dca226c9fd13de31dc4ff443f8a9e3682211c423152110e61578f2e886738f40f243cf8b46356a143d2f715490656589800b162d05be21984d30c3e10e40ca862b02de1684143934282df10cc21c81950c5605bc564845920720a1e2d38fec832b06540b784d3087e1ee44068e131cb20f3c62e8ac9187e116414343cf916216841e78127186d10fe0ca816f0cae1eac9d1919518b910e6219816f03260c2433784e5087246ec0144439881e1304307862b28fe182c2da8a330eb510ce0ca816f086e2c0c21984c1081e43f4a3f85a70bfa180c30585b508a640e2219c43709a610e43dc880d1cb22e942d083cf0866306221cc4370cae1eac9d1919518bd06560b78921086a2b220b7c195069a10dc26984e502de116421a903909d2169c3dc87ab232a10e433c8d71173d10e63d5873b0cf2440c618416f832a0d34269861f0872203433985a70a0e19e42cc824316ee05bc8ca87b10eae513a21cc195068e10dc39d87ab232a3c9488185a317be2ffc6038d3516590656269861f0cee203439d874f1f56460c0ca9236886f134c32b8e43109d10ce22c84e8884b05fc8e6956d0e622cc45d185988783116460142938a0e1b7c2c182928733186c1b0d2550fda36447fd863280df14142c185c100de14bc1b086bf25750e562dd8fc10729066e0889070830f081c00140ef8cae1efc40687610eda1d241a485cb06ee0b0c1cc400381de26cc2128433134e03bc4d9860f000626c4262868f033626e432b818728c226941a38a3f131e086c0e34187833626e432b800313621a3c30780ef136626840c385a51d221db44d292552ada526c177419b800626c4347860f01de26cc0cd8439131d066e00189b1008626bc26286290d1e183c0cd9461134a0f044d5419b800626c402189af0cb210cc4d380ef033626ca001c4370005066e0cd89a0800710cc272800317da26e44d380ef136616846bf89a2800703bc4d985a11372195c21989a701de1db43ef92550e5e10fc4d283370006290c4d14003934e03bc4d081870006476c6eb82e8887f195c1a38e9111ba061a21bc60f01de26cc3448437087355b469889a51342061c21f443781de26cc4c78437134a196c16d85a128e626aa21bc43309ca2fb407789b3086e10e432c85ef135e1f6469689a1108e26d221cc43324a2269a21bc0ef0b4226ca219c433131e10dc4db8691087226e4314844d13420ce469a89af13560f0437389a4889b03bc4d98437136e10e44dc844d134a268c16c88470fee26d2226c0ef1366085421fc5a51d2110e632b8433131e03bc4d989ab1346168470a4437886603bc14589b2886703bc4d99549084b0d644db43dd8afa0792105c4c721f503be21980ef136e18440f2820b00861a2c4d78659098a0f74a30843687bb03bc1ee8307136e26b430c89a52022126c084949b2b3e1092105c20b07bb10cc07789b703ca16046a9898f191626aa105c9b901de26dc0f28581135a0c1c10589b50b164b4c936420b935a03bc4db81e507ba1fd43b489a30a6a269c8f5820b1fc2169c4d291af159510de14689a081df03bc04389b481df10cc07789b9008626bc0f284c50a6a294c4d589ad0aee0f4c3088b690cb218a43478437134e307c4d092b728c2526c7c389a4886f26bc19d955728f2263ca4d89a51aba05bc79340ef886613140f289ad0c3e195c3478611135611ac077856f0b0626d452983d30b5210e44d085a31f8e2c7c4c789af1cda3f5c21b443988664adc091949b1ef2192c7b24437934e2c8c4d240ef88661a3c07789ad03ca10cc262866f136a0f4c2d48507052622cc4d74433892e10cc4d6843902e2268421f89b5086e)))) (q (q (ReplayFast.packedGroup 6 0x25320bec33d051e4c3c0dc411d9ff2104c261833d0c1e06e408e824506a6094491c9211096a0a3a05bc33d013605f46f284c300ea01f403b807b0c06182c2598ebf1db63bc41288c01049a0b4c05b8b2485a7183c03e80771cd6121c3648ee4849b24a44b683471229019603a809b0986019419e824d016f04740dc4065830205f419e80b705a600dc1a98251247242744a9806485a700d4122424d8302130c04d833d03724c3c148824d05a512d63158bfc8963520c12982e5065a0d8c15344af8e4e242a253c0b7027d04f609e81e485274adc149449d9d6e3c0429f8eea85270014149448f8ce2238c160893685270a4c7ff448d80ee01ec1384293a21a0a4a245c8bd0c424162149c337098e0a4c44c42f984e2168c8f942938d1e122c088946d0716245c461804305260be2245c07700f620dc418883509131c9c242c753071b1cbc13842f980ee01ec0888c6b071624620d0c2711f7e0762002c005034222da150c4c51a8d0686022849300f201dc150883d071a21a40d088f08543011424982a105f20e3441442f985420be43cf87431a2221741c6c33b1ffd0be6088946d0c1e1a4c94389591fae21ba150c1a70dfa49543cd81151101069e03c807728b9056e3728de70e5900160ad81a7116e001417c838d107a0e3403e8945054223c2231c49700890e3603e807928921ec43ab87ad0f3651b4348860f1e76045439388352ada20a217cc2f912b10e2ea42872685f3001442189492a5e1e7c3a18d1111f5001603c807705fa0be44ac8939129211ac0028ec5122e1c9c3a887550f361c046ec945d12e640044384005808a252449c895905fa1a44307807700f625dc26989950eaa20443938677122e0d04199956d0716441c4388115000a3d6217cc2fd0d22183c03c8077071a1ec438187570e4e118c17c894528ba55b443742f985fa1a441c687b10eae1c9c2318ec5066601e417c8955293e3ed217cc4cb08de0bf4348838d0f621d5c39384631d8a0ccc38187ad0f4a1e6c03c807d00ee2634a2e83b7090a22c494289411f760be2242c60f07421214ab68862890b3764ab6887688c70e343d687a50f36244448a890f08da132c6ec911b12323734458438d80f201f4a2491dd1289069e0ad897f12e2257c237807900fa12b43d887570e4e2a94245898111fe257c310807900fa11bc26b84af0f5a1e6c3d2848d127a2b541e99241129e22c41db83a112f1056e0ad88b7034e13046c741a78d22183c0d3891f0cae0e34488807900ee21cc7eb885e871b168c69a88c2834f1c9c971865b0d2201e403d88792942130469a82930b46236a0d1c8b100ee01ec0d1838d1d5a3acc2c985371d75068e45881a300ee01ec7608593034d0e3603b85390a763bbc2c98ebc834701f403b93cf1d69056e03c8077090a068c1c6891d0e4e1d54380815b10f651744a8415b871a247439387530e5e01dc03d846313061b940ad88de88c70cec3468912871b1a34199835b0ede25a41c6887b03063fac8d18f3106590e3603c807712a204546ac945c834718a423181a3071a3a74472438d88c62144244807900ee1c9c3aa870128ba0e3441e448990a201e403b848b0911068e428807900ee068c245882f0913123c3938911022a51749328488891f01e403b87550e02517444c448b8c523a72244c2fd1d8a24449438914890b01e403b897f08c621d456a811528ba35644af44638c1e1a347eb446184a61c1c3ff8ba30b350f06318804a877f477c3f2911c873b0cf42618715215609121c8c4d30c2a1d2a04bc4c9295a10bc04b830a870f1304919422381c6354200dc01b04450d4e9998290844700b4a1882232a790c2e042830a863f44c48ab8373210d0b3e93482db155509e61ab832a84674a7434c828883ab02c499a412b8cb22742022d549008a0bf4001812b0246066c11981d513da27ec4fa81331dfa3c649648a0283ab08cc095804505fa000caa4819b024609840ea8a9084c31fe49798ad484671a4413c42078c46189c54a412baa92081c262804502562b8c17e812300062b440888d47043e29dc10a8f48840f011417e800315a227dc09182068257011417e812313ee000c568812b040f081c570412b8d220a0c02282fd024627dc0018ad1022213140954207822207560ee8f3c82d339dc6c9412b83ca351c6c78d6b27ee371c1fb83ed1f0607b47bc40cf8cae51ca02ec9c5021a044450c4045840e05a40ea84d70d22485c8d9858902564a5c067816900ba01142b7872511ce1cfc39c86ad23d2241496e83410466114c7b981e4846716a42ec85df0b460af41c5839106760ccc19c8cb51639075634891b302564a5c90b80cf00ba05a42d4856f15863dcc22981d50e7e1ce435691e90bb2177c48292dd0b460af41a0838b06660ce458d420780ba05a4637880d0e760756067804511cd033e022805d0256033c8d9929703aa2a24727812322122a320ead1b302564a5c067816900ba07549138a8883ab1a448d99297076e0174022860f1586271c5c883c1099e2e3c7eb8a1b03ba489c5c88b8308b209820b4c725236601140ea812b252e033c0b4805d244e27947b492ff040d05a6561800302663f6497f8f68819f033c34891b302564a5c32886030e4a31942458169046628cca5f84b7063d033e0228e4f019e048c7b441d58e4a2a620b5c4a71601) (ReplayFast.packedGroup 6 0x242c0b78928816f400c39340b1916e183c006800500f201dc02a8861125a1a3c25f94611216028e39387550e02517449240558fb20034002805510be245430f80a3069202da051c65700f201dc488887328ba168437c891923d230aa032d45d15a90156006885100f201eca44875710261d54380807728ba510c4784021897e340a006c8b7000a0a4c010859f114a0034445806511421bac03b807b00aa028c17c88e280ab01e403e890900aa22f2051c34900f201f425592f921f101969ca802080ab0bd43d784aa8043008402a800d00fa01dc03d836700ca028c461891f11ca0d248918edb058244f415493288147003402a806500f201dc03d80a311c624241a184851af9028e006805500ca01e403d94890eae204c05188ff0e4223da051c07900f652243ab88130ea61cbc24688d91c122342032c079121624dc49688e90fba1d5c4098e5b1251018e03d872b04e1008602a800d014601ec010806300aa0194485836711ca0d248924065801a0154031807b016201e403240b180f201ec46288c30916238a031c055001a0414058806311b2134c4684063801a015408280b100c62a94269891480c701540068063001a015408280b1099e0474207892a823b01e403d83130ea61cbc03b8270816301e403b807b126e238c058891e820b0154006824d1176134c03140b791d20d1c47240b1890a0c4a051c07700f624dc4718489123d0086051800d0b261e1401080b1016e04146f788b1293223b2082c1a90c1e06ac33685930b2a191431d864702ce04140608255083a07843068103012d041698b81870966064205bc00d0b26008405880771e023bdc2e782cd1d9502c62ca85930146111c0068a330162119a010c00d014601540108105025e28cc223860f03c202dc3158c3d262d02de2ca8d3d0b2656fc0c880b729320472097c1050042003405182cd001a01540318d3d00ee04bc27385cf1d2504be03b8ec9091e3b72082c0210b2a00342c980a300aa183c0d481ab083219b40318c17020a04ba0b3c1a502ce56fc0c8412f825e19146c6412fa14e173c76a41058b2a164c60b878509ce041432286490c7a50e491081d1116104168a5864722f9008601080a2816302c4adf8d16804301dc006805500c6164c0108c9d020a114c09784d311a21774494412f926e177447141058b2601dc77d84e71d450086006805500c616542c987850c1e06a40d584190cda305c08284e7239e191431e91d3287222c4a4c8020820b363432290b08147028c2c980a3001a01e403b8595020a3a2482a8419209e305c2e7902c820b028c0068105025e0aa4165412f825e106403c80771d1a3a2c2e68e7a825f01e403b84191d0e01e403b864b1cf904160518595001a01e403b81051d0a414c60b902b0b9a414403c904d0c9640da082c0a30b2a003402a806309ce04bc0828937099e56fc495412f91c656fc26788d2820b01dc03d81a0814701e403d8ddf204a10648118055001a018c03c807b09ce4012031c07900ee01ec4968981154a2364242948880ab003403c807b00aa018c6d0858f0b2640948028ddf00f201ec20c8c1720464074273892d05822362032c5a310f1018e6a188a903a60d9202ac689001a183c02a806300ca003403c807d00f64084159820f00fa01e403d9021001a0194926820d0f0a406c2db9035209222c434486290c1e01e403e8f810c96410c29d904a80cb003402a807900fa01ec3c58065204240ec2c88c17201a40a41b9888a80cb003402a86890c1e018e0d481ab0cd901566a186890c5201dc03e807b1d7e3a0c307924d041a3bc49cd8f8103623b94735848711390036307807d00ee01ec04d806300aa019475f8e83001a350c6d090970646041474f400d825e026c0328e8300ee01f403d8ebf00aa003476d905f17c5003603e806500ee026c0068ef500c6015405b8ef0801b026c03b807d00ca0154741836b1db604bc03181911cd63bc412e824d090e3b949df8ee1014600341d08b6e814701dc03e807b056a3afa006c07700fa01ec75f800d014614d42af854f1d6a3bcc179851b046a3aa438d94ef0e6a3b1c3668e9a825f018c02a809b00ca410403b807d018a3a0c0c88e6b1de234ec76d812f08a205e4772412f80fa01dc77880b71de9019602a8063013601946ef93e9262204ba0bcc487049904be8f680f72b3d019602a8063013601dc2c98da100ca18ac1b388b129320904097849d032205f2032c05500c6164c6d0860f00ca51a409794cf03c23c82097cda100aa018c04d807900ee3a2474680b71cfd019602a85931b42026c19e807900ee132486a812f1d123a340db8e7f0ce20424032412f867a04bc91c809b00ea05e4050803700a602aa0bec11d049a01dc05b8eef090e39d208ec0771dbe3b64732848712be25b42678958816f19c41268981099625da02ac05502f633a202acce90b3e01541928fe527d10156127817f0136183cab680b7102e409c02a80bc816f02dc2648415044648b205bc07520ca2332031c09b067a130c6c5806280cb0e2c48f4063867a183c03186892b21018e261809b067a06d40c084c3013601d403280b300c6181c7fc811d0b2a05f2031c065016602c430784c30302026c19e8075016e3fe4209811d02fa09442c9803700c6014c02a839d02b206e4a4c94950b12068a0dcc62b0412)) (q (ReplayFast.packedGroup 6 0x2863468195067613244b080a1015e02d40618b328143065419d807d0d1a132433685f90ef60d6c9498091014203dc74e87d686b71a342df867e832b1a340ca83390dce01f400592af063a265c17c4195863a002c4cb80a90c6e1fb42bc835b00fa002c3188b9d061e06521adc00b28023a3c08c432387560eca18ed2d105c10be606b944c80fb1a3403e8d210d060d7c900407d86b61a34199807d0d02169c17c8631001641a49fa82bd01ae38fc4ee43178c62125217cc2f90c6234b42c543138c5a3cfa17cc50705f204e4283822d2656575a17cc611070d0bce3188d8885a7044c77142d1952a2aec5728aa9042609746c8873925c61d1431383be814b33ac40a844506920b643b487430d620dd41bb8d91248603640e180a48597045420442b5866e340a159c33712f9069610a81a48553160c3158174852749a42fa927a84e718a47ad91c284e30fcc1f58e1c84ab08b4995424f8b462c22119c111046504de2628136849b37442f185ef25c10916a958ad481df18449eb4005800a03ba11ac0050d41049e0028126846700149da4223800a37aa107c0051f910836002935883c3001495940a5800a02920ecc00509e9072600286d28373001435141b7800a1a720d8d1670a5243220d5c2d1150506a68fa858c834f15ac11941a58b4a14820d1c1d31a8504ce0c38aed03222bcc34481e50266124c141933b15be068c7b88aef07a60e020d1ca8f15e61a2410589f9033e2b4a00bc0171b4106865cf8a61186e067e6a0919082670644579862902ea160c09989ae83232bcc3148fcd135e06440c38aec83232bcc0378133951e079456f82d90c4e04cc569846b24fe1e8c24883d315dd061e569818183ca0eec2d0857d09e60392023c65d008d05f69798f8f16bd05e661a8a5f022a41ca0b3cd9125d5047610986330fd61cec97b8a2d023a2f020adc35b19de0c72097d2f728022d7a08fcb11141a403c08a8b38823b04541778fc325bd041e08f815881b700142d182c11d8647840ec85db0946036c22a9308820b04446ed40f18b46077c7d440b787d2079200dc37d06be0b2400d85bf0b32180466240a38c5a38b405140b18b1614b2051c68d0c5a1a641c7407d8d1a17e43e9407b84264e3a03ccdbf05dd01de54b80658aea2a5202ac65b05b644e42fb91f70e72147497b40218a1a04e2006c62f0b7e30840eb400580421fac00280551106186c319856f0aea22c4286807726fa08b41ea88bb001a220c010807700ca01544068ceb0b4e442c43f407780ca0014006888300421fac30d86330aea22c42bd8055101a236c67791af1b36261a032c005110600843f5861b0c6615ec0328005001a220c03b807b04e20e64396405580fa221c01087eb0e8e001400680550c36447431982270ade22ec72585751161015601087eb000a01e402a863280f301ec03c895d042600149be857b120101f601087eb000a01f497d807900f600340028615112e00843b085cd263101f601087eb000a003447292fb101a33ac3b085cd1fc101d604c80f080cb479c4b14063881607242cb40218e9e01d403180210e4e244405183951295008603187ab000a01e403e944900ca00841ac897280431f643a7800506b20082051c35900090196031817100c9018e44c806300fa01e43d5944911a61d3c37d80770e4e5174461939510ad018e03b8063001b0014006861b00ab186447b400d800a003431b40218e4e2462006c7eb0e9e0034002800b00aa028c0588fc102e20082058c7271f822462051c7eb00aa001400587e923d21d3c03a80a31202261c30d81051232094c05b80b10682026c0e740b18cea2414058410580f201ec18b40b790ee1fac37d807900ee51744a540b18b4e4f2445840a380aa05c43f58065804201d41ca40218e9e1c9c37d807900ee008202ac0790fd61eac3a786fb00fa01dc02a88cb0e4e5174a2488c310ae4e5446940558b46001400587eb0e9e1cac03b807b0e4e09cc109805500ca13044558887272a041a032c00512e6141c9be853112920edc78d405584fe1faa010c85f28ba2442006c8e9000a01e403e807700422314006893107321bf43a887ad095e2494a2e944910c24e54495402191d2001403a8021126205c41cc875106da12ba010c00511d2186c03c807d051615ec31987eb0e9e1eac2578729125612b42378928801b01dc03d815a800b0034002888a801b003443f807700f601541c686fe801b01e403e80550dfa1be492a87a900ca008400688711292045447388fa80ab003402a885080cb5124256846f128901560d388988043001403c80770162028c010892528ba045447740218162015445b8021033e077c3808767248d01560108043014602c403c807700aa1d04380806480ab010c8c88ad48043028c0588055000a24dc05b8021130102de0cf86fd24aa46444aa40a380aa02dc0028937016200844c0819f0dfa25543cd8115250e25b2010c0a300aa247c19a8021116d02de02188ff0162001447488f1033e045437e879b250e23da058c00d10a1028e006865b01461c9c3ab88690cbe1c9c3a8879b001a01e403d895d10de084c92083b70a3a056443b40a3814601e403b80b1008602dc56a40b180aa01e403b80b712a9028e051819f0df24b8c39340a3801a001403c80770146218202ac00d000a02c402a88610fb2) (q (ReplayFast.packedGroup 6 0x2c742668b288163084c097407d8fd61e640fe83b702b20054308850701bd01ee58c8ec3177101e6274818f2819006e006801b00f201ec34584c724064afc87d86310b0a522a03dc68b098e4afc87d934480f3006c021800d002a01ec7e181e500aa18cc3f580b100fa01e406d8b4b0b42523a06dc00d00863f0c319868b1e2e1f145f7407d801a010c03d80551f8618cc345807c81631a2c0218b6b0f8a2c4203cc04300f200347e186330fd61cec09785170fea1da43f487450e9e403c08b80b1163a093c59440b180861a2c3e28ab480f702c432c807b1616513203dc0b10cb2513403d85a301b615bc2c085751ede2cd206dc0d70c2202c403d8043002a18cc3f5879903fa0edc0ac8213040a096c10540b180f6003430c861b1d9a38a45878b5d1ef6168c16093b080f7196403d92e90c32186c78b8b0e80f7006c03c906905f101e6308807a8037006c1459069100a160406b87c90161006e3458fe3001a006c19f80db00f202c206dd3c506323dea058c01b0d16010c00680151f8607942c086330fd61cec05880db0f8a322c50640dba87a2daa058c04303ca160400d868b001a01f600a8ab10f8a2ce203cc01b00f201f41268b731e1a0d8203ec65908da01f49b08a4917020edc782407d80fa18cc31a87eb0b461cec504407980f24e3a046c7e3037101e62c0801b0426028c109858100fa18cc3f5873b001a006c6c880b080ab16040f2401b803618c495f805522820a2c021899705b205e432c80d70c69015600d828b24b1006e00d8055257e4b2c9c74055a57e0c6a00dd2bf271e084c00d87430fea2a54318861700ee18ca00dd43125ee0bbc1ca8fae802b01e400a868b008618b431486130bf2006c02a808d01b655b40b3821321c5093e88e90bf2722497a0b3c20b26c215d41db8ae522021cec3cc81fd02cd082e6b093bd1816256c12740db802a010c03c801b001a0154046862d0c2602c46b089350c6e084c08a87eb02b23edc3cc94a28163373c31b8c8f0fe21fd408a86ad0ed2281450a8a2310b615d406d8a16811b005402a88e1003601e4345862d0c26082c1ca938f0636084ca0080b1191d01562fc801500361a2c0218613011a481402a828b255e0be2046c5f9002a006c00680790d16010c3098359011a31245a28b9317d6196416c827b14b2035ca39427baada2f34a268d6104ce497a046c5f9002a010c345807900360d646c1808d0cb24abcab68a5e811b006c06b8d3e80f318a403c8ada80f70cdca37407980f20234316819500f6028a126c55d12ca2cb2095cb85061e2c32051d401049a168c5864079802a023431686290c26097403c800d00aa142c9c783010002084c05186330fd61cec8d4827b0b1644846c892a081474e3c2ba82d0811b18a40468ada8143131c901408d86b22b5a00ac62d0c26006c00a835901422b5455886370fd61fa43f9873b0f561d143d087bd01462e1c61f8c2d11ce36440248d21186a132c7a98f95264204ac2378855011a14f488e40a380360054050861315622b543168d21014606562ba85811809028e31b87f30f7a1fc435680fd1e5613b48f081df0146132c59c8171149d028e5268171166d028600d8d2106b218b430986370fda028406b939d18ba15d400d86290c2612549098d0e8143184c316801b002a18dc3f886ad0fd61e640508d2101460edc0fe9241189607945f48d830aea3b0c52b81711685063e22b87728143006c690862d0c2618dc3f58799208e0edc051835918c615d405040a38c5218b486140a186b22e8406b934b18b10156300860500a9024e32c84cb01ce1ecca314055a23219f4a2c401b80f2006c3148055152e024c5738db7022a28048008301251a32da049c601121a18a4a18839527422f5202ac079003618a431690e3042602840b8809300aa2e5a049c62905b2024a050ca971b221d0c646865e81272b9c1768a0080f318a456d401b803618a457f40559716289403c401b8c522a5c16c86290c5a2c0c27f861315ce2b6c2358847109a0154540821301322aaa006c0a1001a0bc42628015801a028c00a82c901260c1400d4093831e028200ac00d0672028478f80a306be005434682f10c2218c41ad8093083e105c9ba93f88163256c7d740a3802a1a343414015814218c4316860101620284300862d002a14a43189297092a0284006868d0c0218b400a819506360b1c98382c9060a0ce4051837122563bfc8e0911705e6475414e8061029a110415d8685233a20cc78490af03820f5a15dc37f18c90656050863123ae0284006860106720dac2cb852b08360bc207bcd8316b5003607b80a1001a063e99b938e80fb186c30b8f0d1916288a006c0a10a0e0034308807d01bf424c10290b328810036050862d0c0218c400680b18b1614aa006c0a1001a1a3405883c5098a4cac9ed841509f102c631680a10c02005631880b0801b03dc050862d0c021844318868d271e3e7c006866d0836037a006c0a10c5a4e3c849800d029603dc60d91f525b2180418d867d1f3e52640ca86310cd60c5c9cb81650606005206fd1d727f100561c480e301be10bc2948014801b028403e80f70c5a4e3c60d91f5269e02bc18d867d032a424c0c794310c620e24006830302be4e1c318934f015e50c48eb8cdb05750dae33e93ec832b400405040f7814218c445a91d720b9) (ReplayFast.packedGroup 6 0x61c0378107143a20645af410785b2041c4fc406f85fa30d46149315186e01bc21a8af2825b147c0f2412994ba2e6c56a819f188d029e145804d1476249c558404d809a006c9f3801b201e0a2c534804d825201341a48d48809b186c7f0804d0b4e0a2c3b08d45014d04a61a4828b0c3618cc1b487eb0fea1da41ba85a70b92029e13f92cf15d901ce17580718e721cec8f48761267a19d202ccee70b9a24ca01fc61506d232cc7fb86ab0b5e012412f8712807315d401c87e51e162ebc3a485cd251100e69e9874d0eae173440991fa801f04b402c800f0c22183c0a78535025200fc63c8cf319c6507486c92b50d6a00e4132858d1a0100e60078611282a01c40398cd3007200f40a68643024a327a01fc60f0252053c29a812d00b2003c3088669007e087c321825d1e0e007c0f780a7283a0654676829727be1c6c95a87350d6a0b141b8818f04ca04ba0cac1e50c22183c2c69244831f01c4039803d029a049465040a78c22183c02c80a6825304a49968059040250bc02b8667085d04a600786110c1e00fc9fe91c71a0100fe30780590c2200fc053cc890bae065201fc60f025a0164308803f19da175c2c68cf0807f053c3078197007e14d402c861127c61c6495a86c30d6a46c4132818f0b1a34a409480a727aa346a0cbc535025a016463a8cd119b213c42eb85cf19ae33742a78ce0829f016400786110c1e161c8a08d011a52173c0a78d32825b016400786110cd2183c113812d0b0e45041208d011a5207640cb8cdd051237d453f8a7d0b9e15120cbc00f0c2219a40ff819683b3184412e821f001e340466e825f19e9063e02c86110c1e1634a0f412d83b2063c09680590aae157c69485cf1a650766096805903b21544a0f81e483b318442fd85f90c1e16342b1418f801e04b46808557001e31e402c8cfd19f605e61f881e4825b003c0968c7900b233f40b3c3fb03c904b602c812d0b9a175c695855f1a3a054e1f981e4825b01642eb8c8880b3063c02c412999ba003c680845d193501660f2805902ce003c33386110cd21984307812d00b616346808cdd199a03540bc812926aa13540ec840100da054c6568d0d271a32e20ecc5350892003c68086b50d6e4ad436193e308ba33c464d82b70abe038420c8d33018e349414d81bb288905e60078d01084205e41348c9a832b16346484059825a06549fe8d0d001e340468a82990c2219a4330860f071e333402c830706e609740a69152832b059c308860f0b1a33720b3c19502cd065e783821e82cf07949fe81670c22112422f922e832b015c00786110cd2087ca17842106a504b69fe8c90801f4ff400786110c1e471c648400f825a4884333877d001e4eba097c58d1a5104b69fe812f03ca183c094812d283e10846978c9b20da126a096c12f03ca183c1fd83f31a3e347424d8421029a1f9c64c4129825a04a2097c61104ba087c0974167850204b60b3812d1901059e1f583f318fd04be0ca816727fa07940c78d291936507c64893d5025d059e308860f238e09740cb93fd08a60af43088cf519ba059c133801b037a18542f0419781c653c20cad3fd04ba063c3088cdd02ce09b400d886d0379063e308860f238d05e633386690cc232446668d2f02aa054c65681971971059e308860f2015053e6948c9103ca507c1f0812f87ee346a090c61f069a499a07bc4c7056903b67d285c91bc5037e3df865f101a029206dc0b90729006632f87430f7e20343a3861d09fe006467588e70692423440a935d0b9603b42d985b1029e120c0ec40b19fea086c40940a983d2433a051d2210e1a14342034077913e0292002c6b3000901be037869104e615bc3148ad50c1e02c405483cf00ee028c59d920514a102c6051900113e901be31482fd1d8a1a4432d855d177e02c40378eb926fe2f1a058c69104e64cdc2c440a383ca18a434882730ade0bf47628ad508b20f3c5688a9f14ea34d471a8ad280ef16846ad401b80ee028c56b80770146006c6c189fc8147006c14540778162006c051938f042601dc6b080f7142501de3188d6105b601dc64340a3801a141c00a94310c2202c406d93db2776575c116852b076a084c1db8397148238a430684690c6e1fac3cc8479032a028a06dc0b104a6141c318938f0b160952058c0151a160c7204ac2e31df1023e2648337215501f6264817f01020cdc2128259064e0c8c01b401b803601f400686310096023c006863123ae012a047d4310a0e184419b95d7045a3e349958425065d01f619b8193001a18c412e88af04a633bc032922d051e544c2c3934500f70c048908ed700020a740fc935f1c09019619b807f011e0254258817f02f60a9a00dc00d00ca006c261801511e651fc967896708e615642df866507260bea032c01b0c62141c0b8840f1a5a3e7c871401b803605c400d833d00ca1fac8f186371516553c08494b080cb006c1ac8065024203e45ce40658e760d6451a8b86803718c4006804b003615bc9be8f6f04263584032401b8c7201ec3f587990e76141c00d8ad5154a0a1c32d82130a620edc0fe81e5051a2d2203dc6390fd21d143f886ad0fda003403e8ab1014602c49ce807b0b462c3430d900f24be4474024829d1ed502c60f28ec3167101f631c87eb0f321cec283800d00fa07940588531076e1abc78d847908fe179c2d1874b1622))))) (q (q (q (ReplayFast.packedGroup 6 0x5641db802103ca1fac3a7802900ce354c56a801b048a0a3422c8be720722cda033c01b17b60da480940298fd61e64053947f08d2528c0ac40218036196432e85e300aa18cc9ca87eb2222241a008c0a726fa05641db801b0022195c32e85e30c661fac8888adc802307940538011001e50c428395d726a6006c0ac83c31482008402a85bb26fa0edc31c87eb0fd21fcc3fa87990f5647a43de8769051a07f44338b0d168203e48228ad502522ac2010c00f00520084adf825918025322008c0a726fa006c0ac83b7002218e43f587ed0e9e1e64081805503fa04ac30d8f1300ce2d02081d37d0c721fac3cc874f0a0e006c0ac83b700520084121947f08d22e647898479161a2d045da8b1880cf282c0338b188023029c0f2850702b20edca1895d726a60f0c00d80110c62040c0d482430215040e283801b26fa50c4aeb935302b20f0c00886390fd61e641db805503fa18c411c810b0206090c56a93db026e1054180836717b64562085d37d0c721fac3cc805503fa1d3c00d810315aa04dc5588bdb021a404a081c6390fd61e643f987bd0fd247a43d5810a8023003c01480212b7e09442a680371802004408191968263130402a40f980362c3446380f91681042e02a81fd0036418444a8a8b01f304cc49a40f582e606e2053c3590017002c0f280f501f2029c92c40f9829a006c0a78ab1125e2db45fb82d9026224d43f587e90216045c39d87990e8a03e472f8f0b10123e245db81fb039a055a07cc1310fd62fdc32b80f916561efa0abc5a702ae07f426b83b90469055e9678054829f0f0400d833d029e397c09887eb0fd21fd439d874f23d21da4125837504260af4144824327a62d8403b8bd8829f006c09887eb0fd21fd48f480f9170e01dc62040f98e5203e402a40f58016006c09887e90e8a1fac39d80f502ae053c5c385651561055e09887f50fd247a44e5807713a5053e00d8131020a1faa07ac01b01e904ce2678849099e43e492d8ee929220d441a7929108b608340e4878f25724c4c25584a908e21012098d46b2965035e007907a801704cc0058131001a079449a8a6901ae3982099c00b24b204c60988631238e002c549800f001a002c09992fb0fd61d3c264833b2802403c08481b302da1f740a786930cd9053e56b92fb0fd61eac3cc86570992498c7038b21133a050e9ca805482672e9c0de94008263041c005800d02d504be0078ff0820f003c349833923e101ae0018e23107101560838ab500d6552402a4107830e041a090c5a10033195c00c4107951e041c57683490cae01ac02a80051f9e03b410992b102e20dc45a68f712129041e5478af306e201ac02a810714f23dc42d193b70b3e2a8a083c06b15e634c402a40a58aee079201fc347007e32f2035c06b15e2041c5478ab50c360e6440781210762227c67580a50b9a545a090c01b15e5041e578835915d901ae578800b00d62bb42d18af1001a2bcca088399151d01ae5768a7902e20152034ccf9062901560838af1151e01ac0348055000901a6099812080ab04bc02a85a10b462d2a02ac12100d204bc09884930d1e01541418f710b462c445948b4d212a04ca098c1070b462d3a097c107024204bc3478af0825f048408f8055156a04bc0838af0825f04bc2d08aec825f0484034849305062bbc55189f9016204ca034c069000504761dd81e4820f015455a810700362bcc7e1811d069230ec6c18a1c823b0434319937d00e2084c6c88a8e821b195c3f587e90fea1efc8f4876912ea47ea035c055156901a60f2805500d227e40ed8ab480d32b7c097805b00d201ac086814d0242139402a8ab513f2047456983092a5e368c082954f08d61e5c3cf85f305ba0b7c37487610f461c0c0ab819d026205dc37986f7257206dc3ae83cb07720e8c8a6843d09be07241a58376825f0534091810d1aad006600c80de8243048402a812f14722ec4558811523b22fa2097c12115d627e40ef81e508b213b43dc873b1546440c569412195d62a3c4fc805502422ac408a8db717d10486090818713f22a3c0ef812f0e76464461a89f9151e079409081df025e1cec6c8821308b201546368f711c4904be3b0837706820d246a18af2824327e402a812117e2360c558412182422a3c5788aeb0692195c0ef81431b010486579801b15e1047e0078b58821b04340888a4e823b000c56f817d15a501be91c830a80ab01bc578811f0672041c0068af300aa1854a188395023a4bec3f5874f0e76141c0ac8395079a090c0908bb52831048650e8c8b1709047e0068af30c2a195c0f285811e26047a083c28b15d901be022806f092607940c886570242041c569812f25e6147c4f3412f8a3e2e72090c04500de124c0c88657171e30a44f08f970b460a845a14107801e011403784930322041c5278b8513b20b644a387390e8a04845e08129898a1582083c00f00de064423580450926195c3488137098a555c0be89991e8226f2037c1e508c604a40c3806f08b2041c32b812f1892297c4ca88c1207205bc17a83410b4e2f4c70f8b4a825f041c0f284630252061c03782fd262a2b7c4ca84350e8229848c88b9e820f2b7c23182fd15e63b140f28129030e01bc34881071b9a297c40c8bd2820f2bcc0d084630d2209cc2b781e5025211640c3806f07a61edc1db858908c60bf476281e50252) (ReplayFast.packedGroup 6 0x60c02a427988e60152131c47500a909262618054848f12fc02a41f9866609e202dc15500b501b603686b525de530414b81f9049243841238263273a495497b40cb8b422f0a02dc05b01950a0e0918ca2839f511c0e74281a8620e5213fc65b278100be2db862d005d09f608a8d6c84f72acc5748349151909ce843864b2141080e10181e484e3416c53b426d9ade36e43f38ea084bf097c6b1426b866a0e92005c00b15fd09a60058bca84cf002c167426580162c0a12fc00b1be9096e0058c8c84ab002c5a9424f80162f72126c00b251909160058b648483002c4c242398016378211ac00b18a108ce0058bce845f002c500422780162dc2112c00b1715086e0058af8841f002c583420d80162cfa105c00b16a908060058bfa83df002c62b41eb801631a20e4c00b188906b60058bc88343002c518419180162aaa079c00b15cd03ae0058a80819f002c55e40a780162a5a03bc00b15b501ce0888cc280df0f0c0f54059864a34f2026cff300a900fe6c892f704d500e66c892f71611006e2628190802301bca40400d904a0792005c01b0016004410991a08017003401c87d9014e00e4006800b00aa133c079910a8073002c43685a3086e29da006c359001a2a9c00d8ad71602360c647886d13fa04240759062801b0794006800b007251ac3f9803f13ea26544fb403f801a00e40f28d8300160e44568403980360164501400d80362dec0b8800b003607942c0828d0c7229d454187f3132a29da005c039001600349fb81e50022160410982e928021d0c9638a988017002c01c8359020e2bd44538394801700e41ac803f00160ccc7f3403f807200341ac8af514f62a4457d861b0cae0d844b2403980ee013401c8171007200fc4f68399101e006c0398a02807f013401c801b007e01666c18adc807f0d6430a80cf03422a1401f8ffb00b106861ac88ad0729033e1cc83b1101e33ac2e4800480e700141d885c919d50136067804d0072141c3188301059a01cc53689ed0582168c67b8a8b022a31ec2b783ac80e70b3400d80731eea0ec456e407385b2068454189eb0692045403941a185b20b042d183b119ee51cc50140cf809a2a1c53889f105b2168c00d8ab1019e2afa026c04d00ef2a1c0f280110b024b2a026c0390c620c04166804d14da168c1608cf724e9013616681930732006c0268a830356168c67b876c809b0e64407876305b20d241d8881519d601cc752837705863dd415f8445038621f4119403986b218c457a8a9300960b641ac8ab9009a186c12e833d01421a2c580807706924d1403880390a1a0ba4553821304a60a2413e828e831f10aca25842682eb0cec26480f882e7072402a4151857e0d12039c61500e6580203bd2fb0fd247a403b87f481a7034c107414f86820acc72f410f821e1bb447c413fa29e0152095c17f04a6129c09f859b013e143494c410380ca0ac2071c08f03dd02fe2a58555017902b68b59165094a40c2040c177078d01fe28380bc8087010c34784c509f1010e021807f0342124c07b81228087010c03f81a10926346490f8da10c520e140ba817301021824056818f082a4f6a056c1230b1e13bc09581ad085902060a780bd024a007c173407f81c606846d0844b115218a41c281e50926010c02a8465010201fc21084190a1e4e2407b81a303b2000c48d864b1ade080c05683f902aa08ba056c0ad0206129405f410384e2389a056ce1707d63882040c1af015a020428740e38342124c02180e30336015432c85a305263cdc54540e38342124c0ba80431322080410980e3119226ea071c62902ea040c0d083851b42038c24989910402084c0218055273219646b781510ba623d2100c1750342124c081820b2bae0802105c1a1092618a41c2810327320794001857d1add08064df8b4515ae4bcc589410383423684249864b1fa2040c10040e38896038c5238e4c840307940cd8eec820718a40d0864b1b42112c1c2849302ea10540818201078e119429291a9148e167418c833e84030684249864b0c520e1400e80032aba0372081c6290206397410041a1834219ac94042099b2e129470b419b8336526a102c22503c9080648d800282eb13149408629256e067c0ba84930d1e192c3148da701ba000a0fdc04300a9003e007832280fb003c03e40a1801e02820f7c00f084907a6007920283b7003c20b41d9801e0c420e4c00f1fad06e60078a4a836f003ca3741a9801e0dea0d0c00f16d1067e0079232833b003c1ed4197801e0e0a0cac00f0d9106460078560831f003c35e4187801e156a0bec00f299105de007901882e7003c981416f801e4c5a0abc00f2409053e0078ffc8273003c7c94137801e55b2099c00f28c104ae00788a28253003cab7410d801e555a085c00f0411040e00783aa81f3003c33640bd801e1832033cfdf15ad00a63be84491d4d00867d092d2802300a402a80a702b20edc008817126fa019c07c87ed004202f458685a3282102f601080a726fa07940ac83b70052015403380f90fd247a43f5873b002202f49858ad4817b05642648d53156233ac2d39481082a107427c80bd0212239a010c0a726fa05641db802900aa019c00881710042006c5f394e7171903e600d92fb26e218ca033c8fd03f900a6053801b17324df431980a70a0e04e40088171272a56fc2d3824326fa)) (q (ReplayFast.packedGroup 6 0xad48d6407d85ce321415e807c813f027c05640a7812e37ec04b80a722ed03ce0988d4681d7002c315858321020e8206bc23f047a03049bd40cf80164a6c95d92b128e90336519901e814f059c8b8409f98a60afc04f4093a5861fba03bc527017901ce4fe8ab915ea2a4c6bc8b00804b03f4a33400f9c0245a415f9172801701dc07980a704360334005868d001e03ac012810d0262024c117402580e6003c0128102819b11ac00780eb02563f1c11740a7814e002c174807301d650d40fd81ad04661964a3140a7841e195c00582e901d63cdc0534073801e196c07582db01ad003e005800f0d1a05d2007c00f019a083c00582e901d601dc10d819100e6049c07940cd849e03ac133404d8cbe1d0c97b8d870099002e066800b045d033603b80eb018f04541498115011717b42f7954080df0a2c2ce4063823a031a026c1c10fbe1cbc47a826f04ea045c14f80cd01160d543ac86c08017003c075819100160134053824500c6001417a820a80c7089c1008621028601bc733404d801609140c8865b01d6013411382010c42197c73387570b4e16a49e9907704c901360058245147e0642005c19101d6018c5588225068641fc10682c128e2383c121800b23ea169c0264063819e06440ad846d01d6029c32d865f0e861fec97187bf0ec20d0c6c391df11ce05447e7804904861c4c9e2806282b703ac0c8865b0cbe1d0c3fd92e3014e0d0c13f8d8723be239c904935d1c8e1bd4a6041438c42196c3fd8e6725c6169c83b8bb4825f0a2c286942d0b3a169c1218cb0824f3254093412b8cae083a092c11505f1040e8ec819080f316847c392f7022e1ce43a087a90f3a1ef403c81fc81d709042d0800b04b60a040b88191045e00bc03b40e3a4821e0407140e78516200a072caa5005f00bc0f38130805f141c486910303ce1ce414592e30b3a090c128944f02da00bc1478263006d038e14e80a50589035e1349268818f0f7407240b78262067a050d2210052109a04fd175206612948b74097812e054c1618dfe812f07bc7024095812a37e40bc9162812b02dc15e8dfa81230bcc7b1408f87ba05aa042c24700a9020e8aa82bf22ad01f682891d1094a472203dce2b094a38ca02cd1671bfe0afc8b8404d85463fec4c54025834204540d6400f809a168c02c80d709920094007814300ee05b40f580e680b3033c02685a3014e016412685cb001e083a037c5a904c9019616082d480c750fc132404d80b203aa012c00f066e0254026806509c6001c132802500de0cac0d48007001e02e40f5862f00c607dc24c918480c71cc401b81b90752018a037c00704ca196402c800f01720b5c3048a4100c60edc1e191410016095427f82390f81019619b800f017206d4032841901220cdc04a841d03f20b9404b4065866e06cc27181b50122003c05c8065009a031c0fc835705ca29040eb8467024a52b40ae83c3270607ac8df91cb02f238da026c04d010a0bea026c33704920254017804c80cb0cdc12b832f065a1824a15400f866e003c0c18249012a00bc17d8085009b138c026402f84f20a1c147400f802a0164007824104aa04dc017867b23ea520412c94b900c900be80083370a0e00bc7e5832b0652095c12c804b00c614c4063808f012201f2017c2e3005e012e1e183c5148900be17182e520020cdc2838531012e00bc19380e2805f0cdc0db850700c6494c233400f8cb2003c02c802f0096099400584ff2282097a025c059005e020a007c09f27ea0cdc02584030472196401787fb001e0cac037865900f5003e19b8059014209647e590bb0096100c00a94b90d0e1a0c2df8663012201f4216800f07be0e4a050c04b08060cdc2cd806f0651027e02c82cd002a3a72041c58b1f19012e02582390cb20cdc3fe87af095a05b4196832f0c121664037c67b026d012e02c80151d3a020c025929500dd012e02c804a810708e419b86590ffa1ebc256816d002a020c04f832114821a0c33184e2813f08e419b86590ffa1ebc256816d00ca005474e87fb005e3f2c1958137242a01ee2cb84fd04ca36ec0534065802a0cdc12b80830b261a1c1b1840b24a6031a017c059005e3ac4025404d809a00da02cc059115e097419b819319de040c12980652282069c2c3925d02b601ea02cc197025e33a40bd817f0256016405080231fca485404f412ba232065c674818302da04bc15887ad101e04ac70f84030b4e51240e48ab119d60892158d25505ae35d40e7c09b0561027e04f89d4832f094c04d84c9026e4fa434a8197039d0bee0c1824905310be6235847c85eb093c10082451f9d0bce6af82bf1ec90ba606b82e905e209a6134822e85e3124c02242e981ae066a173ce3b1c5e367a16fc2df213e42a40a98db285bf0b7c0bc82c31b710b7e6d7816721450b766aa81531d010b460ee8430859f3fa46a5846685932a542b88a92846b029454a407191ce0d2403841ef82f246020f5c23503d6132c0f742c782620a2c14c42898b7a0a2499c418d8d1a067c0988015031a0d7c34141e587fe0792162c3fd03c90b0e1f781e4857f0fb40f242bd87ee079215dc3f503c90ad61fc81e4854f0ee40f242a1877a079214ec3d303c90a6e2508476831b12840c64055896e015214cc4b900a90a3e25d8054851b12f402a428b881e0152144c41100a90a1e20980548307) (q (ReplayFast.packedGroup 6 0x15bc325827318e20afc842404d95ba2ba402681151b6e2a62026cae91406032c235804d01ca19645bd818301e6520c305805481e7005c10f81bd03560b3466a40e59602168408e951c809b005c2358a0301962afc0b88a8303560b342d1827700060394a8e865f1f9e0edc3b48379194a0132072c65916f633dc67f83370306515a065c0cb0992280a065c01701ca032c57d8abf03be2ba4938895681cb2ba40658afb099604c2065ca9915ba032c005801715321a3c55f8137155a41fc54181ab0b46005c54c8abf276e2ab2065ca03022a46443a0879d250e2ba203ec28101c90116005933b053a09cc851401b95a2006c022801715622b5462d8a8a80cf002c16c81df1eaa1cf2022c0170016006c56a8add1562077c07e8f552505006e005804315ba2a2c00d800b002e2ac43478ad705522b6484a80b11eea047c54f401b802e2ac40908a8a802f002c348801700360cec848401b80fa011400d8a8b13ea098456840178016005c17e80cb0336011456b85a10d2204dc0958a9f00ce3a42065c00b008a005c56b85a115160bf4001801b15aa1a446618a9f26620b4409b89f48037002c1748043008a1a44083801b1fc60ccc48380cb0529006e083800b002e087c174804505fa000c53a8ad7042a006a022c0450116044403ec00b002e0bf400140458016005c17e80450222000a022c2930b4603cc0228a6d0016005c348840902e604c403e4045801616846a38045081204c2022c01702623e1c41f879f0e860bac17782d7042601145b08dab223101160058017008a192caeb40f3820e032e2d1800b002e0bf413882d914d9006e1ee800b008a005c3258f4d270e370a00bc1430196066c00b80cb0286048c00d8d5f01e63d94179829d081903ce94b93551ec60af47b3401795a2006c57281430196066c0018017050604140798a770b460a4a079c80d00160ce400b869115d2527c48240cb8016006c00b814305e2032c5708ae513ee2ba45688115014a03f44158d4f0b4603cc53b40cb8036005c06581670196006c00b814302a24a1c4ab810d140630744ff4151819605d4313801b002e050c3cb879f0f421d0c8c88a0313fe134c14e914c8197002c0ba82f102a2032a0bac00b05e22a44546801b002e050c5458a99152a27b410384d3053a3a544ab416795b202b456e40cb9b6e2b5200dc0170036168406580fd03022b744358ad08197002c00d85a1002e05440b38b7b02f6002c0a1816702a2006c791856f002e05fc08e80cb02e905fe0a8801b02fe041c56a417f8016050c0919315043e3f7c7a140cb823a07d40658aac82cf006c00b814302ce280c56e8a99023a49820b3c00b02a2006c2d0865702ce05ee1788ae128c62b520b3c00b0cae054400d85a11e4615bc0a1800302ce04747a581758a4627ac08389fa82cf002c001814302460ccc0a8869124d64cc4788401b80164c5456b816715ea0bc457180031f1e006c55341678016050c98a89fd15ae045400b8b010cae13940b58ae320c6518a07dc0fb15a9054617481431eed043617480fd1eed02de4918f2c8113002c314836f1a8501e686390c5057e36f200bc00b0112005c76291c30b122f5c189401782a2005c07e8078802f002c0218d47083e10a400b40798016022403c91c30ade050c683810d0b422b5c08a8f672436162421f8801086502260a88ec501fa02dc0b3830d002e01e47628175022a2a7a00bc00b067202241af8691002e44a20bac00b262a470c31481431ece03bc29284070865059e00580b702a203f403c91c30ade3b14314814302ce341c08685a302ea2c620b3c00b016e054407e931500f2470c2b78ec50c52050c0f68167021a2a7c55481150a0e03bc550829d1951059e05b8ec50b4629ba05bc00b02a203f498a91c30ade196c08685a302ce02dc0bd81ed001601e43148143166e141c08a81f501de0bca0bdc00b00f218a40a18b3702eb141c08a80ef1ecd02de005815101fa3b143488339061a02241af9129002e01e47628143016e063485241678016470c2b7815100f203f432d810d0b464c5476286911c6a059c0ba8339061a0224894828906be2cba0bac8191679059e005815100f203f48e1856f0cb604342d182db02ce29d41768cab01c5059e0a8807901fa38d405b40799d8a050c03c817b02ce0604517416782ce01e40bd81510286196c0c081750b46283c05b9337024e299a0bdc14313e901e60a189f50016470c2b7815102ce03f40bd865b021a168c98a814302fe284405b84cb00f232ac7ae417f801605440b380fd1d8a049c07183b702624ee40ac828b247905ee762814313dd05d60058151238615bc07e810d801618a40864167828627da0adc2891d55054600580431d8a2a940a18ad513f6045488187410f3a11ec2358ae082875524005412b80161a440ab4087810e002a093c0fd0996188c14e95892299045e97a85c90dad02b626980ac821f03f4071410da60254d2081cd5f02f23d92056c0fd180501f60058d8f1a8e002c17e807d015a2a9400181dd153e2a840878a84815b02b400582db0cb60bf402081cb04e102b600582fd033501f600582fd033601f44fa88e70e821e7423d846b13ed01f650c8a1323b2286a03dc07d015a040c08682b500f63672086d1a7094a40fa081c16705760822056c0ad02ce0aec70e40ad9c66) (ReplayFast.packedGroup 6 0x4dc0ab826123360674896409380c2097481e8045014a0e7c11a8171033a2222005c04504de098c005810d00c203f402c808908ce099c0c0828711122a32005c181021a093c005829d033a3f142439136801700040fe80611fa637ec89880fd00b20224233800b04ce024a022c0e500c2011404b8ae113ee2a3407e91910f763702022c0e500c211ac0228a911b6227ea022c06101fa016412e8045009a134c81c886b0b9244da022c10501fa03940f3825b008a05ec4a189fe808b04140f3825b021a000402f8061049e07f42b780fd00b20974072829d01c601148988fd31a0a0a9c1508279037e0a5c06c8117026a08ac26881e082a7077c13e410581ca054c08a89f7020a27f20a9c0f701c90416235806881ef03dc5498db715c503de08e85a118e5037624b800e80c3003c0f6800300c2037202ec99f00ba0d2412640d5a2da458c0a98df88107020c6fb406180c2003c0f6804301ee01aa030c04301ee067a01dd06310560352007c03b001e06040308105226a059c14e819d94fe0b040bd4167801e0a1a082c00f020a0604030935502ce0a1c8984167820a01849aa917505860b3a082c4fb0075003e0308105057a01649aa800f0b12149411c8061057a01649aa800f020a16242108529041a0a4419a819f055104160fb803a81ab195c57e81a514fd01860dc816703ba00ee106827b0372097c0b386630cca00ec0309135251e0164014800f230a1084026827f279a0a42030c26504ba016415c8ecf057500ee13d81f50a9e45cc01d819d0572016201dc27b03ea153c8b980610aa200041069135052e380400782b901aa013402c84150842422c8bd91851da6070c21d827f0076041213dd185041a09ec572804d09a62bda13dc2cd04f653cc8b9427b814a461c166820d042244d43718001055e0b3c29e827f05a60b4413d8283264a456a169c48109a62a440bf8e51101e227a13fc28709a609fa157c20d009a0b341068211226a0a7414382af05a204c409942d1841a067c128915a859f083402642cda31208342d4804c8587135c12382b0857f4554897837321090af615d82b9252e45ca15dd169057a380215cc1791c010a160218aa514f605fc32d828e80e7010c0f380152a3a11ac8e28072805b06a45458a9f050a4eda00fc035005a007c15942b183ba13da12cc031005a007c39882590b310a7e2b7829f02f2002a0dec1bd0436046474b81c4855b0ab4157c4cf15c10ab626584d715f50aa6130915a854709bc0404215842a0474113407395c2025c6c089f6802f005c0394273802e0b3a005c273001509ee00b827a853f31c40054145802e0512021c0430015053e00b814e80d7005c0354295802e0b4a147cc1f001503de07b800a8347068c0054047808e002a144d2b100150a1e00b8f7e850b005c7ba4283802e118213fc0171ce109e600b842284ef0a140054275874e002a138d39b001509be2cf800a84d3005c6da4267802e4f42132c0171e71098e698800a84c3005c711425f8ca6002a12ec0172229096e6e6800a80eb005c03a40ab802e02aa12bc0171655095600b8d4a84a3005c1ec424fa676002a126c0170ddd091600b8c0c84834b24005423d802e223a11cc01720f108ce00b8a28845f005c2ac4227802e397a112c017139d086e00b8ddc842b005c5ed4211802e4a62107d2b700150836392800a8047005c011420b802e2d9a104c0171ea1081e6d0800a84070e8400542019a86002a089c017022507f68e1800a83f71e3400541f9a21a002a0fbc655001507d690e800a83df005c19f41ed8926002a0f5c6470015079e344800a83bb1a3c00541d78c82002a0e4c63f0015070631e800a837318ac00541b7802e2a1a0dac017142906c600b8ab8835b005c44641ab802e23aa0d4c0171561069e00b89f08343005c503419f802e0d9a0cdc01717e5065e00b83648327005c5fa41918b06002a0c6c01716d9060600b82cc82ff005c55b417b802e2aea0bac64b001505ce327800a82cf19440054151802e29c20a1c645001504ae00b8b568247005c54d4121802e2eca08fc01705fd044600b8e7881db03b48fc410d9e52002a083cdb7174101c63108070820b097435440f380362942072c01b13e902b600d8a18812f005c559408f802e54b2034c11d0b4217c202cc00b002e023c02c917108a236846a5810c80b301a46ff82130792025c15f805903624f32047c08f00d202b407583e522e201642948096815b01a49e6845f245e10ca047c00b00d207fc95d92bd05721e2c08640698016023c95880e5015a2b440ac8c6d076e2a840fa806913ed02b6005808f256203cc8be8493015a2b5457b829d01c645c41db8210815b005c07280ad15762b644a1817113fd0396005801701e645f424982cd22663dfc73880ad14fe0b0455d40ad80160a74056917126760132047c00b219203cc8be8493011e381c0728ae3042a29da072c00b1a0e45fc269804d0c521a248e1867f0ade169c8319534811f432412e81072266023c0828ed0811f03946ff84010d6a4ad40888535011e047c9f18000823f15442ab8059083a50b2047c00b01e645f424991c3011e4602088c589073e4602083c1071da2005c005938108720ab4157810da0ae0132083c25d020b37fc07287e681e7000c072cdff211205340aa8f0f25fe3d9a065c00b0406)))) (q (q (ReplayFast.packedGroup 6 0x3c1a019c2c529aa0792000c1eb000100c60eb800080570584000402982ea0002010c15f0001006e00d8a0a803b09240f44011a15a09da007c5d30f7d000e001844c801b07b4006400ba9064464129864303a6304a004c11f0001001e000820502ea04f2001c2dd016d0006005800f000207b40ae80070022000c02c810301fa2b5404993ca8007003c0008007000616240e4800b03da28ccaaf814b01fe01fa001c1fd000e000c0268009014a08d4002817a8013002c007800103da00740048a3302960114005800f000207b40048a33029603fc0fe8273297e0084130915e803b07f40048007001e00040f681d51cc6002c519814b04e6114c0ae8f35009a0e7c01d8e1b02d6567c08e80e48013002c0038011014d001e007800103da002c004814b1466016400382010a6a52fc00182c7009a196407e817f01be2a42004c1b9001603fc080850d0179001e003800f000203ac0dc81ed00163974aae8f35001203140ea8195086500260dc800b1cba557408080bd022607f42a38206800f002c0038e5d2aba0adc0188101022608ec05f81fc800f003c00081ed0016001c0dc801d0a96155c004955f018228cc06784328013042c05e80c10011007600381b9001e002c000815d03da52fc0b98663003a052c06680c3014e48849df807b053100760058007037205cc33281fd0062007401980ff02023b8c0c380bd0a0a3cd406a82150105001e06b800a8003002c7be8149028e030401880ff000e000405f823a8003002c7be82410292051c9cc800725fe52fc014866b00aa00d4007800b1efa030406180ff0056072405e8143003a02bc0008d95009a00f4054957d0252141c0de403d84c201348b0915d1bee40bc7b09083099e1364152805a806b003c0058f7d0182072419e8337269e05bc0008261223e37dc817912d1ec201b4841402b82fa170a014c00b028e00cc0a480c3001e3df40038143297e48bc0148a3303b602147f18f35013d00a60058147000e03fc0078f7d039202f402c850d0016051c01981490186001c917800f01fe3df40e480bd0b12149404a40078016051c07f800f1efa001c0e080bd0a1a002c0a38033003a00c40a480c1001e09040038665052a07049cc80c301fe06ec97f823b0b8604e401440078016051c07f8033003a00c40a481bb018602bc060939925fe0904a5f8173037208ec2e183e7005255f41958337013a001a014c00103a208948b08df71ec2455c8418443054a00f40aa80d2800f002c0a480c3028e00cc0b981b907ce090406085c3006208ec97f94bf033207444ff40038016000c0f3801516c6001c0a594bf01fe00540f39483045d000e00180070016003c01481ed21324bfc9cc8149028e030c0198f35245e0aac048805d010500a6003800b001e03740ae94bf00520cf426481b280530374001802b006a00a402c40358016003c0ae920b00660332015c00b001e0374a5f815d0006001c0158059019a09cc07f8f352afa168411380828057000c014c5a101fa03cc62680fb020d000e043800b000600461f183e50066030c0a54003800e0044007800303da002c014814b016a28cc10c83c3086500a6008800b001e000c0ae81ed01fe04040a0802b000e002c07f80288057005403b81fc8053002ca5f804d0042067c1308df722ba40bc8418f61055a4382010c3350411000e003800b27320524120814725fe02bc06181850006098461940118512001c005800f0a0e0564aeb81c9078a004407f810101790046005955d0296004410080c10186170a003c00b001e001c0f68f7d028e03fc0108045039201fa010c00b000e003c0f681490186051c019922f269e007401592ff2732010c12b8f350442024403c8083057e500c28e814e800f00a40058061000e00842198a33006a052a003c0610096003c01481c90b12001c03485570a9e15b2034c21f001e002ca5f80cb086601e45198467028a052c07091b880c3002c0348f350296030c9df806080d30edc01481910b4629ec53a8a77021e29fa030c00b04ae2d4479a955d029628cc9a7805925fa05e418f404b801e002c01481c91efa051c0a4803301fe030c519922f00b210cc05e8525053e095c7af81e316a100d68498158805300a401a90630016052c022c01d00620874aeb40359466029a014c00b297e07f491080b9005248bc9df8033075e052c1468a3300f500a605980c30145006609881e70516056a005c029001601140308ad5152205fc453803515ea16841ee8019023a2bec0b4826314f500d62828191051205c4856806901d608b48498237006d00a600581b9008a018407e84c900b2075402581fd005200d42b385b9200d00d60dc929d2576042c01880350a220a6c037406985124a6c075404b808a002c0078143026e0644025815720c600b407b810902c5012e03080fd00b20754519825d00d20114007800303c636a483a82c10096050c09b8157032e4d9c96a8a6c8097000c030800b123606e402281fd02e63f7413990f7056a01acae8801f00961b42034c1a90016018404b846b01b2064403481b081b303f402c825d012e07f402684d3207244dc2e6918a80170184022800b01272a4457b80a50126013413782630509024e0bf85a906ba42547d28c1514f5002e0308045001e002c07e805904ba09cc9aa81d5047e398c00080930286) (q (ReplayFast.packedGroup 6 0xbdc80485c9101a203c02f81f1037e1cec3e688e7009203a410b808d0e1e1b7495a813b01a24f7a005c00b001a013407681ad03520034026865700160b64010801928e50086006804d0cae002c011801780060004008400d8016000c000800d002e069c0108e91004b09bc09140218cba00440114017801a06b40d4800b002e197400cc5a1004606c401782810245005e06381a8801b010c00580030ade003400b8d910e7e1ab413189fb0032006c2ec801f8b4e081a00dc8a715aa168403e8af48033010c00b800d001600642d085d515ea0a047f78aa48033010c0638ad4802f0034005800305b2364439f86ad01fa005c0ef82630012000c0008031005215bc10385a70bb216844fe8507050203bc1178b6302c9005e0008031238a1cf2007c65900390036001800100160604006804314f6019c4f5800f1b221ce4971813714de3a448ef90630baa090c283859d08060a2c74c8a76801f3fbc09b8a6e801b00a42b7800e8017000c014856f0016060400681b714da003e7a3828e801b013400580030cae15bc0db8a6d001a30e40c8803a8017003c005401182ae069a007c0030052195c2f5865b009a2a1402382811525002e001856f001601345458885001a098c14089ed005e2a12005c0030ade002c006d3ff1525002e0b88003032219bc0db8a9513da02c406d8a848007008432b800f0426006c001801f0b42002c0088a928017008432b800f0426000c00f85a1003603b400881b08007006c006800b0042003c10986570012000c00c80ed0046004422f9433002d008e0a881cb1b21006600683370042003c1098657036e006453685a3290e019200cc00d066e000c011801b001e004400c40178426188407681a9002e05fa00fc0e50cbe23d43a18d912845006e006800f0006006c06d850727f2424c82e9487045a2dfc995825919064c9422780c1003e0cc40c580e6803700340078003043e190c1298035042248b4135804f25824c942534017866a005c0c1816d099e332478a400d8042003c1098657001a197c74887431b222a12006c0250016008400782130b42006c125802b0e72003431082d901da47a40cd812121f204ba00dc02702e2006a015c5a1004e009400d818d147e2d82013c0250042003c1098657043e424ca9d80270b4600e439c800d23d206e4282822d043a07fc11485a71f4e19d2013c65f1d221d0c6c880391f9e04aa012c23d0041006e010823d0042195c0078213007e1d0c32f85a30e821e7400681b9004a087c015801b290e14141018115017a0edc6c24025801e084c01f800d0042195c00587430cbe071c39c91e90006067c01286750b4e17142e4913f011e4f22012c5e90c4202b4012818d036a04ac0d5802e804b09e439e400d8e7247a401089050006067c0068bad0ce9003639c91e90042241432b87430cbe1cec3b081c7001e169c2e285c9227e0dd404791f50325002e010800f0426002400182750372184c0068025098e091c0058027007e1ce48f4926f120a0112005c025001a002413a8605001e000c06d800a804b0094004402784ea180432b820b04a2083c01f82330e821d0c3ce81c7024a329c113400d801e003401381dd043e07bc7f1402783f20022006c027001e002410f827503724a54006932b000609549d991f4804f003c004827503724a54006932b043a54ec0f68e03004e52fc9cb8164805706840768a04801b015c0064017a47e005c029804f035d005e0118037023607ca007c01707ba575c02a8051004200ac00b865705922bf44829095001e203202ac051004200ac00b86570a823f3c0108a9315ae29f40388115015627f2028d5d7036100ae010802b07ba005a015d5d703620d2454940178012005c262802583da0ac200bc017004a575c8314025804a0084a08800524aa3644aeb821a804b008432b95d7002e06040e290c127fe09a200bc0ab004a000c0108a9113f62b5408a86571e6e1684aeb8016804b03940018021004a00acaeb89ed000a03b42d0816b023100ae01081a7004b045401280971b6e06da012c11502a635e454640218006013200cc00908be000cacf809b0a2650ec159811106a500560f880f4800f022c14940038086001c001801515ae2b8c57a812705c22bf200ac6590b4204b456a802515a1001e00c80030086001c04b817f024e00440bd40078012010c00c80030cb207ec0158021000e004402a80fd002a03c4028405593f60b2c5484051849e19640fd801503be0f4406582df0ba21084136401593ee049c4ff400783f6002401581e7008600547368157002208bc1278a330346001c0d7841d20b90066001865903ce010c56a80fd01ca2b4426592f502ae2c2a001c05901ca000c1db93f90006047402c89fd022a03da001c0030262010c0508019000d000e09881e7000604cc02d81e70262000c099805900864f34170839f20c601cc66f8145199d000e00a81e7001201540ec817700b204c40fd802b00864e9414580f903de017479a8081031e014451981890005017691e95d680b70a2c82e405980b200540fd8009005604fc0f381570516417415180510489016600a81fb001200ac09f81e700aa07640218007146608ba02ac0c50186065c100404b80860224233404589ae2b9201ec5a90b4e2a540dc8fec807716a454a4035a4720cd41298e1f0222) (ReplayFast.packedGroup 4 0x13432b8005035206dc16c86210012086c0a881910b4605eca3981a7093e39b411e4009809a06dc16c81a90cae002c1098003001206c42d09473002d00260db819102f60024636823c801316a431081a90cea203439d919102e2069a002c04d0012002c00180010ade0014545800d002600545498191152a18742d489050faa2034536873b01b6055ca118040802b2a2c02686570ade168401e8e670bca0474a8a4013809a195c109856f047a0dcc009803d152616843ed4013809a195c2b78191152a16a46368c3914d90036001800b0012001402682130ade003454a85a91ace1d9411e807514d90036001800b00120014545804d0cae084c0c88a93038a168408e823113da4d740e7823c800b013432b814d0ade0b643108349000a0ddc9538d670efe1d843b1875f00be1cec3a4878323d2239c8468ceb0092073407485af2af2005495a80130d6a120c24386a7073600ca002c34905b2195c0a6856f1f9e00142d0800d003200845d792430b924fea010c5a1069207c401085c92af20dd438c87610e221cec10b804911cd00860e183490c4219d4734880d101e088c9f1873b0e92136c38e88e70192423200cc3490b5202ec482805f03e22034407873b0e921f34473908d009203a410b808d0e1e034452a400d8b420d2416c95a50fa2))) (q (ReplayFast.packedGroup 3 0x27ec11883b702b2381a003c56f01fa00240038341022a3e8c4f5401181ca09bc016400f9a4e004a000c00f0006002c1098043002a00042b7809902b2081c1db85a704620044a9a80fd04c627ea00ac17101c9003e00582130006000400a80e515160cf400780991af62a7a007c00f01c9005600582130006000406380150132004200ac003018e00040ab806313f9004632c865b003a27ba006c0050016084c00180010352003400a81ad035216840d88011005e02640914015818e0042006c04302fe06a4001856f02a2168c07e8007022a069c0068013803e54d2006c65b0049002600080310d05001600580030002) (q (ReplayFast.packedGroup 2 0x3c4f6802f01322a12008c01b13f5003e47387410f7a03f46db8dc113ed00260218213022a27ec4ff80fd02b20edc07189f6800f168c021800b0426000c8318a7514f606440ac80fd14fe0edc0718a7680030034002800b0006000400880290ade001c137828501fa0024133804b001d001e0218213000e) (ReplayFast.packedGroup 1 0xa000c00082710b110006001800b04260014021800d0002001c00a81910b4222b413180090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34512 : (runProg 6 (evenMask 217) (s34512,get4 s34512 0) p34512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h80 h84 h90 h91 h100 h102 h106 h107 h111 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z7288 u44 44),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4919 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1843 u44 44),(R (R Z5665 u100 100) u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2955 121),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7443 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R Z5071 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2200,(R Z6002 u68 68),Z2200,Z2200⟩,⟨(R Z3259 u125 125),Z6925,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4347 u91 91),Z7610,(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5182 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2521 57),Z6526,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3456,(R Z7035 u111 111),Z3456,Z3456⟩⟩,⟨⟨Z632,Z4671,(R Z7761 u28 28),Z632⟩,⟨Z1639,(R (R Z5453 u91 91) u100 100),Z1639,Z1639⟩,⟨(R u56 Z2683 56),(R Z6756 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3653,(R Z7160 u111 111),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),Z7337,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4960 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1963 102),(R Z5692 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3031 57),(R Z6863 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4159 u20 20) u84 84),(R (R Z7470 u44 44) u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3323,(R Z6944 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u106 106),(R Z4422 u100 100),(R Z7650 u28 28),(R Z488 u106 106)⟩,⟨Z1484,Z5229,Z1484,Z1484⟩,⟨(R Z2582 u58 58),(R Z6639 u44 44),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3517,Z7056,Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4751 u20 20) u84 84),(R Z7799 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5488 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6779 u68 68) u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3716,(R (R Z7192 u28 28) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4014 u107 107),Z7375,(R u1 Z39 1)⟩,⟨(R Z969 u91 91),(R (R Z4993 u100 100) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1995 7),(R Z5778 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3106,(R Z6886 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),Z4197,Z7520,(R u71 Z330 71)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6311 u28 28) u80 80),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3372,Z6980,Z3372,Z3372⟩⟩,⟨⟨Z520,(R Z4511 u100 100),Z7707,Z520⟩,⟨Z1553,(R Z5276 u106 106),Z1553,Z1553⟩,⟨Z2633,(R Z6720 u68 68),Z2633,Z2633⟩,⟨Z3569,(R Z7080 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z4779,(R Z7828 u44 44),(R u7 Z713 7)⟩,⟨(R Z1735 u38 38),(R Z5543 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2869,(R (R Z6802 u44 44) u68 68),Z2869,Z2869⟩,⟨Z3775,(R Z7223 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R Z7406 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5031,Z1079,Z1079⟩,⟨(R Z2052 u38 38),Z5827,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3200 126),Z6904,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4248,Z7581,(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2426,Z6398,Z2426,Z2426⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨Z588,(R Z4598 u107 107),(R Z7740 u28 28),Z588⟩,⟨Z1594,(R Z5425 u91 91),Z1594,Z1594⟩,⟨Z2659,(R Z6739 u68 68),Z2659,Z2659⟩,⟨Z3615,(R Z7128 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z775,(R Z4868 u107 107),Z775,Z775⟩,⟨(R Z1814 u100 100),(R Z5592 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6823 u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3835,Z7265,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R Z7298 u80 80),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4925 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1897 u53 53),(R (R Z5672 u100 100) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R Z6848 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4136 u20 20) u84 84),(R (R Z7448 u28 28) u80 80),Z268⟩,⟨(R Z1124 u118 118),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2208,(R Z6010 u68 68),Z2208,Z2208⟩,⟨(R u126 Z3291 126),(R Z6929 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z440,(R Z4367 u91 91),(R Z7615 u111 111),Z440⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,Z7039,Z3471,Z3471⟩⟩,⟨⟨Z646,Z4704,(R (R Z7765 u28 28) u44 44),Z646⟩,⟨(R Z1653 u80 80),(R (R Z5468 u91 91) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6760 u44 44) u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3663,(R (R Z7167 u44 44) u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3975,Z7347,(R u65 Z27 65)⟩,⟨Z928,Z4966,Z928,Z928⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5753 u106 106) u107 107),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z3045 121),(R Z6867 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4166 u20 20) u84 84),(R Z7481 u80 80),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5110 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u46 46),Z6143,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,Z6953,Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4435 u107 107),Z7668,(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1495 u125 125),Z5239,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2602,Z6682,Z2602,Z2602⟩,⟨Z3524,Z7063,Z3524,Z3524⟩⟩,⟨⟨Z686,(R (R (R Z4756 u20 20) u84 84) u100 100),Z7806,Z686⟩,⟨(R u65 Z1694 65),(R Z5502 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2830 56),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3733,(R Z7197 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R Z7384 u44 44),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R Z4997 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),(R Z5790 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3116,Z6890,Z3116,Z3116⟩⟩,⟨⟨Z334,(R Z4214 u106 106),(R Z7526 u28 28),Z334⟩,⟨Z1222,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1222,Z1222⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6330 u80 80),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3378,Z6987,Z3378,Z3378⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4559 u106 106),Z7718,(R (R Z544 u91 91) u107 107)⟩,⟨Z1560,Z5285,Z1560,Z1560⟩,⟨Z2642,(R Z6725 u68 68),Z2642,Z2642⟩,⟨Z3575,(R Z7091 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R Z4806 u91 91),Z7835,(R u7 Z720 7)⟩,⟨Z1765,(R Z5549 u106 106),Z1765,Z1765⟩,⟨(R u56 Z2882 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3782,Z7241,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z156,(R Z4083 u106 106),(R Z7415 u80 80),Z156⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z6910,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4319 u91 91),(R Z7590 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6418,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3433,(R Z7018 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R (R Z597 u68 68) u80 80),(R Z4615 u107 107),(R (R Z7744 u28 28) u44 44),(R (R Z597 u68 68) u80 80)⟩,⟨(R Z1602 u91 91),(R (R Z5434 u91 91) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2663,(R Z6743 u68 68),Z2663,Z2663⟩,⟨Z3619,(R (R Z7133 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨Z780,Z4893,Z780,Z780⟩,⟨Z1819,(R Z5617 u107 107),Z1819,Z1819⟩,⟨(R u57 Z2941 57),(R Z6830 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,(R Z7269 u111 111),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,Z7308,(R u1 Z15 1)⟩,⟨Z859,Z4932,Z859,Z859⟩,⟨(R u117 Z1911 117),(R (R Z5679 u100 100) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6852 u44 44) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4143 u20 20) u84 84) u100 100),(R Z7454 u80 80),(R u102 Z288 102)⟩,⟨(R Z1128 u118 118),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2213 u44 44),(R Z6022 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3303 126),(R Z6934 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4383 u106 106),Z7625,(R u26 Z456 26)⟩,⟨(R Z1470 u30 30),(R Z5214 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z6574,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,(R Z7043 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z651,Z4734,(R Z7773 u111 111),Z651⟩,⟨(R Z1657 u80 80),(R (R Z5474 u91 91) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u117 Z2758 117),(R Z6766 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3689,(R Z7178 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,(R Z7354 u28 28),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4977,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R (R Z5759 u106 106) u107 107),Z1977,Z1977⟩,⟨Z3071,(R (R Z6874 u44 44) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4171 u20 20) u84 84),(R (R Z7485 u44 44) u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2330,Z6202,Z2330,Z2330⟩,⟨Z3339,Z6963,Z3339,Z3339⟩⟩,⟨⟨Z500,Z4447,(R Z7690 u28 28),Z500⟩,⟨(R Z1499 u125 125),(R Z5250 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2611 u118 118),(R Z6695 u44 44),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3534,(R Z7071 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4761 u20 20) u84 84),(R (R Z7812 u44 44) u111 111),(R Z700 u80 80)⟩,⟨(R u65 Z1701 65),Z5513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2842,(R (R Z6787 u68 68) u80 80),Z2842,Z2842⟩,⟨Z3741,Z7208,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4051 u20 20) u84 84),Z7390,(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R Z5015 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),(R Z5800 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,Z6894,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z338 7),(R Z4219 u107 107),Z7547,(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2406,Z6350,Z2406,Z2406⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4583 u106 106),(R Z7728 u44 44),Z548⟩,⟨Z1572,Z5292,Z1572,Z1572⟩,⟨Z2646,(R Z6729 u68 68),Z2646,Z2646⟩,⟨Z3593,Z7099,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z4828 u106 106),(R Z7846 u111 111),(R u71 Z742 71)⟩,⟨Z1771,(R Z5558 u107 107),Z1771,Z1771⟩,⟨(R u56 Z2890 56),(R Z6812 u68 68),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3823,(R Z7249 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4091,(R Z7427 u80 80),(R Z164 u20 20)⟩,⟨(R Z1100 u30 30),(R (R Z5060 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5963 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,(R Z6914 u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4331 u91 91) u106 106),(R (R Z7594 u28 28) u111 111),(R u1 Z401 1)⟩,⟨Z1355,(R (R Z5170 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2497,Z6442,Z2497,Z2497⟩,⟨Z3443,(R Z7024 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z615,Z4623,(R Z7749 u28 28),Z615⟩,⟨Z1606,(R Z5441 u91 91),Z1606,Z1606⟩,⟨(R u56 Z2667 56),(R Z6747 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3633,(R Z7148 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4908 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z5630,Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z6834 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3862,(R Z7274 u44 44),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3903 u20 20) u84 84),Z7325,(R u65 Z19 65)⟩,⟨Z897,(R (R Z4956 u91 91) u106 106),Z897,Z897⟩,⟨(R u102 Z1954 102),(R Z5685 u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3021 57),(R Z6858 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7465 u80 80) u111 111),(R u102 Z292 102)⟩,⟨(R u7 Z1137 7),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2291 u106 106) u107 107),Z6074,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3318,(R Z6939 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z462,Z4399,(R Z7630 u111 111),Z462⟩,⟨Z1475,(R Z5225 u106 106),Z1475,Z1475⟩,⟨Z2566,Z6610,Z2566,Z2566⟩,⟨Z3500,(R Z7049 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z657,Z4743,(R Z7778 u44 44),Z657⟩,⟨(R u1 Z1666 1),(R (R Z5480 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6772 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3708,(R Z7185 u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u100 100),(R (R Z7359 u28 28) u111 111),Z35⟩,⟨(R (R Z964 u84 84) u91 91),Z4983,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1987 7),(R Z5766 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6879 u44 44) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4184 u20 20) u84 84),(R Z7512 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6226,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3353,Z6969,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4483 u100 100),(R Z7695 u28 28),Z514⟩,⟨(R u126 Z1541 126),(R Z5269 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z6715 u68 68),Z2620,Z2620⟩,⟨Z3563,(R Z7075 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4767 u20 20) u84 84),(R Z7823 u44 44),(R Z704 u80 80)⟩,⟨Z1714,(R (R Z5522 u100 100) u106 106),Z1714,Z1714⟩,⟨(R u117 Z2863 117),(R (R Z6791 u68 68) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4056,(R Z7399 u80 80),Z88⟩,⟨(R u117 Z1067 117),(R Z5023 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2047 56),Z5817,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6898 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4227,(R (R Z7561 u44 44) u111 111),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2415,Z6382,Z2415,Z2415⟩,⟨Z3413,Z7002,Z3413,Z3413⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4591 u107 107),(R Z7736 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1582,(R (R Z5419 u91 91) u100 100),Z1582,Z1582⟩,⟨Z2652,(R Z6734 u68 68),Z2652,Z2652⟩,⟨Z3606,(R Z7115 u111 111),Z3606,Z3606⟩⟩,⟨⟨Z761,(R Z4860 u106 106),(R Z7852 u111 111),Z761⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6816 u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z3828,(R (R Z7253 u28 28) u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R Z7437 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5065 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5986 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3242,Z6920,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4336 u91 91) u107 107),Z7605,(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5176 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6502,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3451,Z7029,Z3451,Z3451⟩⟩,⟨⟨Z626,Z4651,(R Z7753 u28 28),Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5447 u91 91) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z6751 u68 68),Z2674,Z2674⟩,⟨Z3645,(R Z7154 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4913 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z5646,Z1834,Z1834⟩,⟨(R u121 Z2949 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3868,(R Z7283 u44 44),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R Z7293 u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4920 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5666 u100 100) u106 106),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5072 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2202,(R Z6003 u68 68),Z2202,Z2202⟩,⟨(R (R Z3260 u111 111) u125 125),Z6926,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4348 u91 91),Z7612,(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5185 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2522 57),(R Z6539 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3458,Z7036,Z3458,Z3458⟩⟩,⟨⟨Z635,Z4687,(R Z7762 u28 28),Z635⟩,⟨Z1641,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1641,Z1641⟩,⟨Z2694,(R Z6757 u68 68),Z2694,Z2694⟩,⟨Z3654,(R Z7163 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3947,Z7338,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4961 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1965 102),(R Z5696 u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z3032 57),(R Z6864 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4162 u20 20) u84 84),(R Z7472 u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5107 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,(R Z6131 u28 28),Z2306,Z2306⟩,⟨Z3325,(R Z6945 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4430 u106 106),Z7654,(R (R Z489 u90 90) u106 106)⟩,⟨Z1485,Z5230,Z1485,Z1485⟩,⟨(R Z2586 u58 58),Z6646,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3519,(R Z7058 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4753 u20 20) u84 84) u91 91),(R Z7800 u111 111),(R (R Z678 u30 30) u46 46)⟩,⟨Z1680,(R Z5494 u91 91),Z1680,Z1680⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6780 u68 68) u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3718,(R Z7193 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4019,Z7377,(R u1 Z40 1)⟩,⟨Z1023,(R Z4994 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5782 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z6887,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z331 71),Z4199,(R Z7522 u28 28),(R u71 Z331 71)⟩,⟨(R u56 Z1202 56),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2384 126),(R Z6318 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6984,Z3373,Z3373⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4554 u106 106) u107 107),(R Z7709 u111 111),(R Z540 u91 91)⟩,⟨Z1554,(R Z5277 u107 107),Z1554,Z1554⟩,⟨Z2634,(R (R Z6721 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3570,(R Z7085 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4801 u91 91) u100 100),(R Z7830 u111 111),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),(R Z5544 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2876 u120 120),(R Z6804 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3776,Z7231,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4075 u100 100),(R Z7409 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,Z5036,Z1080,Z1080⟩,⟨(R u102 Z2058 102),Z5838,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3202 126),Z6906,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4251,Z7583,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2427,Z6406,Z2427,Z2427⟩,⟨Z3427,Z7011,Z3427,Z3427⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4599 u107 107),(R Z7741 u28 28),(R (R Z593 u68 68) u80 80)⟩,⟨Z1595,(R Z5426 u91 91),Z1595,Z1595⟩,⟨Z2660,(R Z6740 u68 68),Z2660,Z2660⟩,⟨Z3616,(R Z7129 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z777,(R Z4871 u107 107),Z777,Z777⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5596 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2938 57),(R Z6824 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3837,Z7266,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7300 u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4927 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5673 u100 100) u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2963 121),(R Z6849 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4139 u20 20) u84 84),(R (R (R Z7449 u28 28) u44 44) u80 80),(R Z269 u38 38)⟩,⟨(R Z1125 u118 118),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2209,(R Z6011 u68 68),Z2209,Z2209⟩,⟨(R u126 Z3293 126),Z6930,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4371,Z7616,(R u26 Z450 26)⟩,⟨Z1461,(R (R Z5210 u91 91) u100 100),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R (R Z6559 u28 28) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,Z7040,Z3472,Z3472⟩⟩,⟨⟨Z647,Z4706,(R (R Z7766 u28 28) u111 111),Z647⟩,⟨Z1654,(R (R Z5471 u91 91) u106 106),Z1654,Z1654⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z6761 u68 68) u111 111),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3665,(R Z7168 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3976,Z7348,(R u65 Z28 65)⟩,⟨Z932,(R Z4967 u100 100),Z932,Z932⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5754 u106 106) u107 107),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z3046 121),(R Z6869 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4167 u20 20) u84 84),(R Z7482 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5113 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u46 46),Z6151,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,Z6954,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4439,(R Z7683 u44 44),Z493⟩,⟨(R Z1496 u125 125),Z5241,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2607 u118 118),Z6686,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3528,(R Z7065 u111 111),Z3528,Z3528⟩⟩,⟨⟨Z687,(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z7808 u44 44),Z687⟩,⟨(R u65 Z1695 65),(R Z5508 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2832 56),(R (R Z6784 u68 68) u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3735,(R (R Z7198 u44 44) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,Z7386,(R u1 Z44 1)⟩,⟨Z1051,(R Z5000 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R Z5791 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3117,(R Z6891 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4215 u106 106),(R (R Z7528 u28 28) u111 111),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2402,(R (R Z6334 u44 44) u80 80),Z2402,Z2402⟩,⟨Z3380,(R Z6989 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4567 u106 106),(R Z7723 u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨Z1562,Z5286,Z1562,Z1562⟩,⟨Z2643,(R Z6726 u68 68),Z2643,Z2643⟩,⟨Z3579,(R Z7092 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R Z4807 u91 91),(R (R Z7843 u44 44) u111 111),(R u7 Z722 7)⟩,⟨Z1767,(R Z5550 u106 106),Z1767,Z1767⟩,⟨(R u56 Z2884 56),(R Z6809 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3784,Z7243,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z159,(R Z4084 u106 106),(R Z7416 u80 80),Z159⟩,⟨Z1092,Z5050,Z1092,Z1092⟩,⟨(R u57 Z2086 57),(R Z5954 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z6911,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4320 u91 91),(R Z7591 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5165 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6422,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3437,(R Z7019 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R Z4618 u107 107),(R (R Z7745 u28 28) u111 111),(R (R Z598 u68 68) u80 80)⟩,⟨Z1603,(R Z5435 u91 91),Z1603,Z1603⟩,⟨Z2664,(R (R Z6744 u44 44) u68 68),Z2664,Z2664⟩,⟨Z3620,Z7138,Z3620,Z3620⟩⟩,⟨⟨Z783,(R (R Z4904 u20 20) u84 84),Z783,Z783⟩,⟨Z1821,(R Z5619 u107 107),Z1821,Z1821⟩,⟨(R u57 Z2942 57),(R Z6831 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3859,Z7270,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,Z7309,(R u1 Z16 1)⟩,⟨Z864,(R Z4952 u91 91),Z864,Z864⟩,⟨(R u117 Z1914 117),(R Z5680 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,(R (R Z6853 u68 68) u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7459 u80 80),(R u102 Z289 102)⟩,⟨Z1129,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1129,Z1129⟩,⟨Z2287,Z6030,Z2287,Z2287⟩,⟨(R u126 Z3306 126),(R Z6935 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z458,(R Z4384 u106 106),Z7626,Z458⟩,⟨(R Z1471 u30 30),(R Z5216 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6587 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z7045,Z3491,Z3491⟩⟩,⟨⟨Z652,(R Z4736 u91 91),Z7774,Z652⟩,⟨(R Z1658 u80 80),(R (R Z5475 u91 91) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u117 Z2761 117),(R Z6768 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3690,Z7180,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3994,(R Z7355 u28 28),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4978,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5761 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6875 u68 68) u111 111),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4172 u20 20) u84 84),(R Z7488 u80 80),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,Z6206,Z2339,Z2339⟩,⟨Z3341,Z6964,Z3341,Z3341⟩⟩,⟨⟨Z503,Z4450,(R Z7692 u28 28),Z503⟩,⟨(R u126 Z1530 126),(R Z5252 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2612 u118 118),Z6710,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3545,(R (R Z7072 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4762 u20 20) u84 84),(R Z7813 u44 44),(R Z701 u80 80)⟩,⟨(R u65 Z1703 65),Z5515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2843,(R (R Z6788 u68 68) u80 80),Z2843,Z2843⟩,⟨Z3756,Z7210,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4052 u20 20) u84 84),Z7391,(R u65 Z69 65)⟩,⟨(R u117 Z1058 117),(R Z5016 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,(R Z5806 u107 107),Z2030,Z2030⟩,⟨Z3121,Z6895,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z339 7),Z4223,(R Z7548 u44 44),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,⟨Z3386,(R (R Z6997 u28 28) u44 44),Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4584 u106 106),(R Z7729 u44 44),Z551⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨Z2647,(R Z6731 u68 68),Z2647,Z2647⟩,⟨Z3594,Z7100,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),Z4832,Z7848,(R u71 Z745 71)⟩,⟨Z1773,Z5560,Z1773,Z1773⟩,⟨(R u56 Z2891 56),(R Z6813 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3824,(R Z7250 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4094,(R Z7432 u80 80),(R Z166 u20 20)⟩,⟨(R Z1101 u30 30),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5970 u68 68) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),Z6915,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4332 u91 91) u106 106),(R Z7595 u28 28),(R u1 Z402 1)⟩,⟨Z1358,(R (R Z5171 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2501 u111 111),Z6450,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3445,Z7025,Z3445,Z3445⟩⟩,⟨⟨Z620,Z4627,(R (R Z7750 u28 28) u44 44),Z620⟩,⟨Z1614,(R (R (R Z5444 u91 91) u100 100) u106 106),Z1614,Z1614⟩,⟨Z2668,(R Z6748 u68 68),Z2668,Z2668⟩,⟨Z3635,(R Z7149 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z5632,Z1828,Z1828⟩,⟨(R u57 Z2946 57),(R (R Z6835 u44 44) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3863,(R Z7275 u111 111),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3915 u91 91),Z7326,(R u65 Z20 65)⟩,⟨Z909,(R (R Z4957 u91 91) u107 107),Z909,Z909⟩,⟨(R u102 Z1955 102),(R Z5686 u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3022 57),(R (R Z6859 u44 44) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7466 u80 80),(R u102 Z293 102)⟩,⟨(R u7 Z1139 7),(R (R Z5102 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z6094,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3319,(R Z6940 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z467,Z4402,(R Z7631 u111 111),Z467⟩,⟨Z1476,(R Z5226 u107 107),Z1476,Z1476⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,⟨Z3501,(R Z7050 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z663,Z4745,(R Z7788 u111 111),Z663⟩,⟨(R u1 Z1669 1),(R Z5481 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6773 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3710,(R Z7188 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u106 106),Z7364,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4985,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5767 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,(R (R Z6881 u68 68) u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4187 u20 20) u84 84),Z7514,(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2346 u125 125),(R Z6255 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z6970,Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4486 u100 100),Z7698,Z515⟩,⟨(R u126 Z1542 126),(R Z5271 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2623,(R (R Z6716 u68 68) u80 80),Z2623,Z2623⟩,⟨Z3564,(R Z7077 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z4774 u106 106),Z7825,Z705⟩,⟨Z1726,(R Z5526 u100 100),Z1726,Z1726⟩,⟨(R u117 Z2864 117),(R Z6795 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3760,Z7219,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4061 u91 91),(R Z7400 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5024 u107 107),Z1070,Z1070⟩,⟨Z2048,Z5818,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6899,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4231,(R Z7562 u44 44),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2418,(R Z6386 u44 44),Z2418,Z2418⟩,⟨Z3415,Z7003,Z3415,Z3415⟩⟩,⟨⟨Z575,(R Z4592 u107 107),(R (R Z7737 u28 28) u44 44),Z575⟩,⟨Z1583,(R (R Z5421 u91 91) u106 106),Z1583,Z1583⟩,⟨Z2655,(R Z6735 u68 68),Z2655,Z2655⟩,⟨Z3611,Z7120,Z3611,Z3611⟩⟩,⟨⟨Z770,(R Z4862 u106 106),Z770,Z770⟩,⟨Z1790,Z5580,Z1790,Z1790⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6818 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3829,(R (R Z7254 u28 28) u111 111),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4115,(R Z7439 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5066 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5990 u28 28) u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3246,Z6921,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z422 65),(R Z4339 u91 91),Z7607,(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5177 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6506,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3452,Z7030,Z3452,Z3452⟩⟩,⟨⟨Z628,Z4654,(R (R Z7755 u28 28) u44 44),Z628⟩,⟨Z1633,(R (R Z5448 u91 91) u100 100),Z1633,Z1633⟩,⟨(R u56 Z2677 56),(R Z6752 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3647,(R Z7155 u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4914 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨(R u121 Z2951 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3873,(R Z7284 u111 111),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z7295 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4922 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5667 u100 100) u106 106),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1116,Z1116⟩,⟨Z2204,(R Z6006 u68 68),Z2204,Z2204⟩,⟨(R (R Z3261 u111 111) u125 125),Z6927,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4350 u91 91),Z7613,(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5186 u20 20) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 Z2535 121),(R Z6543 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩,⟨⟨Z637,Z4688,(R (R (R Z7763 u28 28) u44 44) u111 111),Z637⟩,⟨Z1643,(R (R Z5465 u91 91) u106 106),Z1643,Z1643⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6758 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3656,(R Z7164 u111 111),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3967,(R Z7340 u111 111),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4964 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),(R Z5700 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3033 57),(R (R Z6865 u44 44) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4163 u20 20) u84 84),(R Z7474 u80 80),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6138,Z2310,Z2310⟩,⟨Z3326,Z6946,Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4431 u106 106),(R Z7657 u111 111),(R (R Z490 u90 90) u106 106)⟩,⟨Z1487,Z5234,Z1487,Z1487⟩,⟨Z2589,Z6666,Z2589,Z2589⟩,⟨Z3521,Z7059,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z4754 u20 20) u84 84),Z7801,Z683⟩,⟨(R u65 Z1689 65),(R Z5497 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2790 62),(R (R Z6781 u68 68) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3719,(R Z7194 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,Z7378,(R u1 Z41 1)⟩,⟨Z1044,(R Z4995 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5788 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3114,Z6888,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R Z7523 u28 28),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6322 u80 80),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4555 u106 106) u107 107),Z7713,(R Z541 u107 107)⟩,⟨Z1555,(R Z5279 u107 107),Z1555,Z1555⟩,⟨Z2635,(R Z6723 u68 68),Z2635,Z2635⟩,⟨Z3572,Z7088,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4803 u91 91) u106 106),(R Z7831 u111 111),(R u7 Z716 7)⟩,⟨(R u102 Z1757 102),(R Z5545 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u56 Z2879 56),(R Z6806 u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3778,(R Z7238 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4076 u100 100),(R Z7412 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨(R u102 Z2071 102),Z5842,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3203 126),Z6908,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4315 u91 91),(R Z7588 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨(R u121 Z1280 121),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,⟨Z3428,Z7016,Z3428,Z3428⟩⟩,⟨⟨(R (R Z594 u68 68) u80 80),(R Z4602 u107 107),(R Z7742 u28 28),(R (R Z594 u68 68) u80 80)⟩,⟨(R Z1600 u91 91),(R Z5429 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2661,(R Z6741 u68 68),Z2661,Z2661⟩,⟨Z3617,(R Z7130 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z778,(R Z4875 u107 107),Z778,Z778⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5611 u106 106),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),(R (R Z6825 u44 44) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3840,Z7267,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R Z7301 u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5674 u100 100) u107 107),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6850 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4140 u20 20) u84 84),(R (R (R Z7450 u28 28) u80 80) u111 111),(R Z270 u38 38)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2210 u44 44),(R (R Z6014 u44 44) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3294 126),Z6931,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4374 u100 100),(R Z7623 u44 44),(R u26 Z452 26)⟩,⟨Z1464,(R (R Z5212 u91 91) u106 106),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6562 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,Z7041,Z3475,Z3475⟩⟩,⟨⟨Z649,Z4730,(R Z7768 u28 28),Z649⟩,⟨(R Z1655 u80 80),(R (R Z5472 u91 91) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6762 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3666,(R Z7170 u111 111),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u20 20) u84 84),(R Z7350 u111 111),(R u65 Z29 65)⟩,⟨Z935,Z4971,Z935,Z935⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5755 u106 106) u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3055 121),(R (R Z6871 u68 68) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4168 u20 20) u84 84),(R (R (R Z7483 u44 44) u80 80) u111 111),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5114 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2320 u46 46),Z6162,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,Z6959,Z3335,Z3335⟩⟩,⟨⟨Z496,Z4443,(R Z7688 u28 28),Z496⟩,⟨(R Z1497 u125 125),(R (R Z5248 u100 100) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2608 u118 118),(R (R Z6691 u44 44) u111 111),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3530,Z7066,Z3530,Z3530⟩⟩,⟨⟨Z695,(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7809 u111 111),Z695⟩,⟨(R u65 Z1698 65),(R Z5511 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2833 56),(R (R Z6785 u68 68) u80 80),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3737,(R (R Z7199 u80 80) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R Z7388 u44 44),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R (R Z5012 u106 106) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R Z5796 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3118,Z6892,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z336 7),(R Z4216 u106 106),(R Z7529 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2403,(R Z6342 u80 80),Z2403,Z2403⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4570 u106 106),Z7725,Z546⟩,⟨Z1566,Z5287,Z1566,Z1566⟩,⟨Z2644,(R (R Z6727 u44 44) u68 68),Z2644,Z2644⟩,⟨Z3589,Z7093,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R Z4808 u91 91),(R Z7844 u44 44),(R u7 Z723 7)⟩,⟨Z1768,(R Z5553 u107 107),Z1768,Z1768⟩,⟨(R u56 Z2885 56),(R Z6810 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3787,(R Z7244 u44 44),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4086 u107 107),(R Z7418 u80 80),(R Z162 u20 20)⟩,⟨Z1095,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1095,Z1095⟩,⟨(R u57 Z2089 57),(R Z5958 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6912,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4322 u91 91) u100 100),(R Z7592 u28 28),(R u1 Z396 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5166 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6430,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3439,Z7020,Z3439,Z3439⟩⟩,⟨⟨Z599,(R Z4619 u107 107),(R Z7746 u28 28),Z599⟩,⟨(R Z1604 u91 91),(R Z5437 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2665,(R (R Z6745 u68 68) u111 111),Z2665,Z2665⟩,⟨Z3621,Z7145,Z3621,Z3621⟩⟩,⟨⟨Z784,(R (R (R Z4906 u20 20) u84 84) u91 91),Z784,Z784⟩,⟨Z1822,(R Z5624 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2943 57),(R Z6832 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3860,Z7272,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3895,Z7313,(R u1 Z17 1)⟩,⟨(R u26 Z882 26),(R Z4953 u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1951 102),(R Z5681 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3019 57),(R Z6856 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R (R (R Z4149 u20 20) u84 84) u106 106),(R Z7461 u80 80),Z290⟩,⟨(R u7 Z1132 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6031,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R Z3315 u120 120),(R (R Z6936 u28 28) u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4387 u107 107),(R (R Z7627 u44 44) u111 111),(R u26 Z459 26)⟩,⟨(R Z1472 u30 30),(R Z5217 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩,⟨⟨Z653,Z4738,Z7776,Z653⟩,⟨Z1659,(R (R Z5476 u91 91) u107 107),Z1659,Z1659⟩,⟨(R u117 Z2764 117),(R (R Z6769 u28 28) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3691,Z7181,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3995,(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z943,(R Z4979 u100 100),Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5762 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6876 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4182 u20 20) u84 84),(R Z7491 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6218 u44 44),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨Z509,Z4462,(R (R Z7693 u28 28) u44 44),Z509⟩,⟨(R u126 Z1535 126),(R Z5253 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,(R Z6713 u68 68),Z2613,Z2613⟩,⟨Z3547,(R Z7073 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4763 u20 20) u84 84),(R Z7815 u111 111),(R Z702 u80 80)⟩,⟨(R u65 Z1704 65),Z5516,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2851 u53 53),(R (R (R Z6789 u44 44) u68 68) u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3757,(R Z7211 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R Z7396 u111 111),(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),(R Z5020 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2036 56),(R Z5810 u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3123,Z6896,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z340 7),Z4224,(R Z7558 u111 111),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2409,Z6359,Z2409,Z2409⟩,⟨Z3388,(R (R Z6998 u28 28) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z557,(R Z4587 u106 106),(R Z7733 u28 28),Z557⟩,⟨Z1579,Z5312,Z1579,Z1579⟩,⟨Z2648,(R Z6732 u68 68),Z2648,Z2648⟩,⟨Z3595,Z7102,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4839 u100 100) u106 106),(R (R Z7849 u44 44) u111 111),(R u71 Z748 71)⟩,⟨Z1779,Z5564,Z1779,Z1779⟩,⟨(R u56 Z2894 56),(R (R Z6814 u44 44) u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3826,(R Z7251 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,Z4095,(R (R Z7434 u28 28) u80 80),Z194⟩,⟨(R Z1102 u30 30),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5974 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),Z6916,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4334 u91 91) u107 107),(R Z7596 u28 28),(R u65 Z415 65)⟩,⟨Z1361,(R (R Z5172 u20 20) u84 84),Z1361,Z1361⟩,⟨(R (R Z2502 u80 80) u111 111),Z6486,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩,⟨⟨Z621,Z4644,(R (R Z7751 u28 28) u111 111),Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R (R Z6749 u68 68) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3642,Z7152,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1830,Z5638,Z1830,Z1830⟩,⟨(R u57 Z2947 57),(R Z6837 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,Z7276,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,Z7332,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4958 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),(R Z5687 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3029 57),(R (R Z6860 u68 68) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7468 u80 80),Z294⟩,⟨(R u7 Z1141 7),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6099,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3321,(R Z6941 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z477,Z4415,Z7636,Z477⟩,⟨Z1479,Z5227,Z1479,Z1479⟩,⟨Z2579,Z6634,Z2579,Z2579⟩,⟨Z3503,Z7051,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4746,(R Z7792 u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5482 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6774 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3713,(R Z7189 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4011 u106 106),Z7370,(R u1 Z37 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4990,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3103,Z6884,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z328 71),(R Z4195 u91 91),Z7515,(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5125 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2347 u111 111) u125 125),Z6266,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩,⟨⟨Z518,(R Z4487 u100 100),Z7699,Z518⟩,⟨(R u126 Z1546 126),(R Z5272 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,(R Z6718 u68 68),Z2629,Z2629⟩,⟨Z3566,(R (R Z7078 u44 44) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),Z4776,Z7826,(R u7 Z707 7)⟩,⟨Z1727,(R Z5527 u100 100),Z1727,Z1727⟩,⟨(R u117 Z2865 117),(R (R Z6796 u28 28) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4063 u91 91),(R Z7402 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨(R u56 Z2049 56),Z5823,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 Z3181 62),Z6900,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4246,(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2423,Z6394,Z2423,Z2423⟩,⟨Z3422,Z7004,Z3422,Z3422⟩⟩,⟨⟨Z576,(R Z4594 u107 107),(R (R Z7738 u28 28) u111 111),Z576⟩,⟨Z1588,(R (R Z5422 u91 91) u107 107),Z1588,Z1588⟩,⟨Z2657,(R Z6737 u68 68),Z2657,Z2657⟩,⟨Z3613,Z7121,Z3613,Z3613⟩⟩,⟨⟨Z771,(R Z4863 u106 106),Z771,Z771⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6819 u28 28) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3830,(R Z7255 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4121 u20 20) u84 84),(R (R Z7440 u44 44) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5067 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5991 u28 28) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3255,(R Z6922 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z424 65),(R Z4342 u91 91),(R Z7608 u44 44),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5178 u20 20) u84 84),Z1439,Z1439⟩,⟨Z2507,Z6514,Z2507,Z2507⟩,⟨Z3454,(R (R Z7031 u44 44) u111 111),Z3454,Z3454⟩⟩,⟨⟨Z629,Z4666,(R (R Z7759 u28 28) u44 44),Z629⟩,⟨Z1634,(R (R Z5449 u91 91) u100 100),Z1634,Z1634⟩,⟨(R u56 Z2678 56),(R Z6753 u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3649,Z7156,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4915 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1839 u44 44),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2952 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3874,Z7285,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R (R Z7297 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4924,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5670 u100 100) u106 106),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R (R Z4135 u20 20) u84 84),(R (R Z7446 u28 28) u80 80),Z247⟩,⟨Z1119,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1119,Z1119⟩,⟨Z2207,(R Z6007 u68 68),Z2207,Z2207⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6928 u44 44),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z436,(R Z4362 u91 91),(R Z7614 u44 44),Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5192 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6551 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7038 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z644,Z4691,(R (R Z7764 u28 28) u44 44),Z644⟩,⟨Z1650,(R (R Z5467 u91 91) u106 106),Z1650,Z1650⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6759 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3661,Z7165,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3974,Z7346,(R u65 Z26 65)⟩,⟨Z917,(R Z4965 u91 91),Z917,Z917⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5701 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z6866 u68 68) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4164 u20 20) u84 84),(R (R Z7479 u44 44) u80 80),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u46 46),Z6142,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3327,Z6948,Z3327,Z3327⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4434 u107 107),Z7667,(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R Z5235 u100 100),Z1490,Z1490⟩,⟨Z2590,(R Z6675 u44 44),Z2590,Z2590⟩,⟨Z3522,Z7061,Z3522,Z3522⟩⟩,⟨⟨Z684,(R (R Z4755 u20 20) u84 84),Z7803,Z684⟩,⟨(R u65 Z1692 65),(R Z5498 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R (R Z6782 u68 68) u80 80),Z2825,Z2825⟩,⟨Z3722,(R Z7195 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4022,(R Z7379 u44 44),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z4996 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),(R Z5789 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,Z6889,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z333 71),(R Z4213 u106 106),(R Z7524 u28 28),(R u71 Z333 71)⟩,⟨Z1210,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1210,Z1210⟩,⟨(R u126 Z2390 126),(R Z6323 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4556 u106 106) u107 107),(R Z7714 u44 44),(R (R Z543 u91 91) u107 107)⟩,⟨Z1557,(R Z5280 u107 107),Z1557,Z1557⟩,⟨Z2640,(R Z6724 u68 68),Z2640,Z2640⟩,⟨Z3574,Z7090,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4804 u91 91) u107 107),(R Z7834 u111 111),(R u7 Z719 7)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5546 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2881 56),(R Z6807 u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3780,Z7240,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4082 u106 106),(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,Z5042,Z1083,Z1083⟩,⟨(R (R Z2081 u100 100) u120 120),Z5846,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3205 126),Z6909,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4316 u91 91),(R Z7589 u28 28),Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2463,(R Z6411 u28 28),Z2463,Z2463⟩,⟨Z3430,Z7017,Z3430,Z3430⟩⟩,⟨⟨(R Z595 u80 80),(R Z4614 u107 107),(R Z7743 u28 28),(R Z595 u80 80)⟩,⟨(R Z1601 u91 91),(R (R Z5433 u91 91) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2662,(R Z6742 u68 68),Z2662,Z2662⟩,⟨Z3618,(R Z7132 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z779,Z4877,Z779,Z779⟩,⟨(R Z1817 u107 107),(R Z5616 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2940 57),(R Z6827 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,(R Z7268 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R Z7305 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5678 u100 100) u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6851 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z7451 u28 28) u80 80),Z287⟩,⟨(R Z1127 u118 118),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2212 u44 44),(R (R Z6018 u68 68) u111 111),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),(R Z6933 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z453,(R Z4375 u100 100),(R Z7624 u111 111),Z453⟩,⟨(R Z1469 u30 30),(R (R Z5213 u91 91) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6563 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3488,Z7042,Z3488,Z3488⟩⟩,⟨⟨Z650,(R (R Z4733 u20 20) u84 84),Z7769,Z650⟩,⟨(R Z1656 u80 80),(R (R Z5473 u91 91) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u117 Z2757 117),(R (R Z6764 u68 68) u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3670,(R Z7173 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3979 u20 20) u84 84),(R Z7353 u28 28),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4973,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z5756 u106 106) u107 107),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6872 u68 68),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4170 u20 20) u84 84),(R (R Z7484 u44 44) u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2321,(R Z6195 u28 28),Z2321,Z2321⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z499,Z4445,(R Z7689 u28 28),Z499⟩,⟨(R Z1498 u125 125),(R (R Z5249 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2610,(R Z6694 u44 44),Z2610,Z2610⟩,⟨Z3531,(R Z7070 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4760 u20 20) u84 84),Z7810,(R Z699 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5512 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2834 56),(R (R Z6786 u68 68) u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3739,(R Z7200 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4050 u20 20) u84 84),(R Z7389 u111 111),(R u65 Z67 65)⟩,⟨Z1054,(R Z5013 u106 106),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z5797 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3119,Z6893,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z337 7),(R Z4218 u107 107),(R Z7530 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2404,(R Z6343 u80 80),Z2404,Z2404⟩,⟨Z3384,(R Z6994 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4582 u106 106),(R (R Z7727 u44 44) u111 111),Z547⟩,⟨Z1571,Z5290,Z1571,Z1571⟩,⟨Z2645,(R (R Z6728 u68 68) u111 111),Z2645,Z2645⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R Z4812 u91 91),(R Z7845 u44 44),(R u7 Z725 7)⟩,⟨Z1770,(R Z5557 u107 107),Z1770,Z1770⟩,⟨(R u56 Z2888 56),(R Z6811 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3789,(R Z7248 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R Z4087 u107 107),(R Z7421 u80 80),Z163⟩,⟨(R Z1098 u30 30),(R (R Z5059 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5962 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z6913 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4330 u91 91) u106 106),(R (R Z7593 u28 28) u44 44),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5167 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2491,(R Z6435 u44 44),Z2491,Z2491⟩,⟨Z3441,Z7021,Z3441,Z3441⟩⟩,⟨⟨Z609,Z4622,(R Z7748 u28 28),Z609⟩,⟨(R Z1605 u91 91),(R Z5438 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2666,(R Z6746 u68 68),Z2666,Z2666⟩,⟨Z3632,Z7147,Z3632,Z3632⟩⟩,⟨⟨Z811,(R (R Z4907 u20 20) u84 84),Z811,Z811⟩,⟨Z1824,Z5626,Z1824,Z1824⟩,⟨(R u57 Z2944 57),(R Z6833 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3861,Z7273,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3899,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z4954 u91 91) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1952 102),(R Z5682 u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z3020 57),(R Z6857 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7463 u80 80),(R u102 Z291 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z6051,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3317,(R Z6937 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z460 26),Z4391,(R Z7628 u44 44),(R u26 Z460 26)⟩,⟨Z1473,(R Z5220 u91 91),Z1473,Z1473⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3498,Z7048,Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4739 u100 100),Z7777,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5479 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6771 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3707,Z7183,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3999,(R Z7357 u28 28),(R u65 Z34 65)⟩,⟨Z956,(R Z4981 u106 106),Z956,Z956⟩,⟨(R u7 Z1986 7),(R Z5763 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6878 u44 44) u68 68) u111 111),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4183 u20 20) u84 84),Z7494,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6219 u44 44),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3352,(R Z6968 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z512,Z4467,(R (R Z7694 u28 28) u111 111),Z512⟩,⟨(R u126 Z1536 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2619,(R Z6714 u68 68),Z2619,Z2619⟩,⟨Z3550,(R Z7074 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z703,(R (R Z4766 u20 20) u84 84),Z7817,Z703⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨(R u117 Z2862 117),(R (R (R Z6790 u68 68) u80 80) u111 111),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3758,Z7213,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R Z7398 u80 80),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R Z5021 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2038 56),(R Z5816 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6897 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4226,Z7559,(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2413,Z6374,Z2413,Z2413⟩,⟨Z3390,(R Z6999 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4590 u107 107),(R Z7734 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1581,(R Z5418 u91 91),Z1581,Z1581⟩,⟨Z2649,(R (R Z6733 u68 68) u80 80),Z2649,Z2649⟩,⟨Z3596,(R Z7103 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4843 u100 100),(R Z7851 u44 44),(R (R Z754 u80 80) u111 111)⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨(R u56 Z2897 56),(R (R Z6815 u68 68) u111 111),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3827,(R Z7252 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R Z7436 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1103,Z1103⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5978 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3234 u64 64),Z6918,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4335 u91 91) u107 107),Z7598,(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5173 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6495 u28 28),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3449,(R Z7028 u111 111),Z3449,Z3449⟩⟩,⟨⟨Z625,Z4647,(R Z7752 u28 28),Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5446 u91 91) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z6750 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3644,Z7153,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6839 u28 28) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3866,Z7278,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,Z7336,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4959 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1961 102),(R Z5688 u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z3030 57),(R Z6861 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4158 u20 20) u84 84),(R Z7469 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6126,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3322,(R (R Z6943 u80 80) u111 111),Z3322,Z3322⟩⟩,⟨⟨(R Z487 u90 90),Z4419,(R Z7643 u28 28),(R Z487 u90 90)⟩,⟨Z1481,Z5228,Z1481,Z1481⟩,⟨(R Z2581 u58 58),(R Z6638 u44 44),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4750,Z7798,(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R Z5483 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6777 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3715,(R Z7191 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u106 106),Z7372,(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4992 u100 100) u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z5774 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3105,Z6885,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z329 71),(R Z4196 u91 91),Z7517,(R u71 Z329 71)⟩,⟨(R u56 Z1191 56),(R (R Z5126 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2377 126),Z6286,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4510 u100 100),Z7703,Z519⟩,⟨(R Z1547 u90 90),(R Z5275 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2632,(R Z6719 u68 68),Z2632,Z2632⟩,⟨Z3568,(R (R Z7079 u80 80) u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),Z4778,(R (R Z7827 u44 44) u111 111),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),(R (R Z5542 u106 106) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2866 117),(R Z6800 u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3763,Z7222,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R Z7404 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5030,Z1077,Z1077⟩,⟨(R u56 Z2050 56),Z5826,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6902 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R Z7578 u28 28),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2425,Z6395,Z2425,Z2425⟩,⟨Z3424,(R Z7006 u111 111),Z3424,Z3424⟩⟩,⟨⟨Z582,(R Z4595 u107 107),(R Z7739 u28 28),Z582⟩,⟨Z1589,(R Z5423 u91 91),Z1589,Z1589⟩,⟨Z2658,(R (R Z6738 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3614,Z7123,Z3614,Z3614⟩⟩,⟨⟨Z774,(R Z4867 u106 106),Z774,Z774⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5588 u100 100) u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6821 u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨Z3833,(R Z7262 u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4123 u20 20) u84 84),(R Z7442 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R Z5068 u20 20) u84 84),Z1110,Z1110⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5998 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u111 111) u125 125),Z6923,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4343 u91 91),(R Z7609 u111 111),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5181 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),(R Z6519 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3455,(R Z7032 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z631,Z4667,(R (R Z7760 u28 28) u111 111),Z631⟩,⟨Z1637,(R (R Z5452 u91 91) u100 100),Z1637,Z1637⟩,⟨Z2680,(R (R Z6754 u28 28) u68 68),Z2680,Z2680⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4916 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u44 44),(R (R Z5664 u100 100) u106 106),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2953 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3875,(R (R Z7287 u44 44) u111 111),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34512 ok34512)
