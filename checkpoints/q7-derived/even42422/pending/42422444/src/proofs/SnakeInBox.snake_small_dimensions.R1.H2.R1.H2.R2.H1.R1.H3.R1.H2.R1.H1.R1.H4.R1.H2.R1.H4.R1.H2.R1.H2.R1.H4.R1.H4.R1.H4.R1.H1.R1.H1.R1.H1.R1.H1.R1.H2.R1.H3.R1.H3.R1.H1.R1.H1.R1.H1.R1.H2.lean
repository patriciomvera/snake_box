import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 828743704692031500) (lf 90117) (lf 90117)) (lf 1351106279510409228) (lf 128108608413863) (lf 125354795368476)) (node (node (lf 1269899) (lf 6125057705276382412822) (lf 1269899) (lf 1269899)) (lf 11732417495893935505438) (lf 3260681) (lf 15301640278)) (node (node (lf 10537312403) (lf 7969930278730879074340) (lf 10537312403) (lf 10537312403)) (lf 50032947060803) (lf 3211591) (lf 1035947767908483124)) (node (lf 123708011454623) (lf 1549291054346977352) (lf 3441021) (lf 7969660047360073564168))) (node (node (node (lf 1204363) (lf 720652910756888588) (lf 1204363) (lf 1204363)) (lf 4362477613) (lf 1062978719843958954) (lf 12885426220)) (node (node (lf 647215) (lf 720660606935629850) (lf 647215) (lf 647215)) (lf 1597507) (lf 3162391) (lf 8043645193033766928412)) (node (node (lf 120409073885339) (lf 936839987327434790) (lf 120409073885339) (lf 120409073885339)) (lf 51132458688525) (lf 3359063) (lf 8633977051981774651456)) (node (lf 12013854883) (lf 6241869853) (lf 12886007872) (lf 6272631650169745866760))) (node (node (node (lf 4630814725) (lf 7969669061156398088212) (lf 4630814725) (lf 4630814725)) (lf 12550824099) (lf 811091) (lf 102266795671606)) (node (node (lf 5435957261) (lf 101165807730720) (lf 5435957261) (lf 5435957261)) (lf 98531217785703672605851654) (lf 3227943) (lf 1053952271081603112)) (node (node (lf 86322065875085) (lf 7969885249331675054128) (lf 86322065875085) (lf 86322065875085)) (lf 6510223439) (lf 3375461) (lf 127553416159254)) (node (lf 15302172804) (lf 15101206689) (lf 9328558124) (lf 7969741112153366380552))) (node (node (node (lf 1122313) (lf 936849887495585812) (lf 1122313) (lf 1122313)) (lf 12886417590) (lf 15571026104) (lf 109964048269376)) (node (node (lf 7674638256168252833928) (lf 7453250307880231714852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 48933703852041) (lf 3522869) (lf 1008926169741606956)) (node (node (lf 4228112411) (lf 972886377069330500) (lf 4228112411) (lf 4228112411)) (lf 6107619411) (lf 3441009) (lf 127556637384774)) (node (lf 26940786663433) (lf 1603345245797105700) (lf 918839882200645639) (lf 936823494653018120)))) (node (node (node (node (lf 286731) (lf 7453151215494289850380) (lf 286731) (lf 286731)) (lf 4228259887) (lf 15503777959) (lf 12482723880)) (node (node (lf 42334217805837) (lf 828753600967917590) (lf 42334217805837) (lf 42334217805837)) (lf 175926223028272) (lf 3195149) (lf 125358956118106)) (node (node (lf 10256777031044682629126) (lf 7305703377987562766374) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 120410282221763) (lf 3342663) (lf 8265042165009354391606)) (node (lf 123708011454609) (lf 1777865) (lf 3383707) (lf 6493929528659879837704))) (node (node (node (lf 1597587) (lf 7969732107153134878732) (lf 1597587) (lf 1597587)) (lf 12886352046) (lf 130307833233612) (lf 15301640236)) (node (node (lf 1302673) (lf 6272631660065350516762) (lf 1302673) (lf 1302673)) (lf 13624729795) (lf 3293463) (lf 8265060165114212745244)) (node (node (lf 8043618172539944263818) (lf 7969930279830390702118) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 130306155323595) (lf 3342681) (lf 1035937872303800392)) (node (lf 8338730055520019054755) (lf 1843419) (lf 1138774) (lf 738665110243147784))) (node (node (node (lf 10000375941) (lf 7305604288900155785236) (lf 10000375941) (lf 10000375941)) (lf 1387172460461703188) (lf 1859763) (lf 125356540198966)) (node (node (lf 3288604689) (lf 972865486348386336) (lf 3288604689) (lf 3288604689)) (lf 126457260597382) (lf 3457321) (lf 100059182432300)) (node (node (lf 103914654638229) (lf 108863999754308) (lf 103914654638229) (lf 103914654638229)) (lf 6510223433) (lf 3539301) (lf 101166210785318)) (node (lf 56628540153895) (lf 7181475939) (lf 100064886702132) (lf 7305703361494888349704))) (node (node (node (lf 9740205138888510980100) (lf 7674737328758622568468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11585104751532957909018) (lf 1007709) (lf 112163608428616)) (node (node (lf 10134659219) (lf 792723698531827748) (lf 10134659219) (lf 10134659219)) (lf 128107668906183) (lf 3350935) (lf 1053967664244621356)) (node (node (lf 1319071) (lf 127557308121156) (lf 1319071) (lf 1319071)) (lf 14698569923) (lf 3539313) (lf 5682227753418909384712)) (node (lf 1400875) (lf 129757943210210) (lf 1008926172627337306) (lf 7969885227341442498568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305586270103599759372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879702695) (lf 15638241481) (lf 704552)) (node (node (lf 112710479126669) (lf 891795194289618966) (lf 112710479126669) (lf 112710479126669)) (lf 106115557171361) (lf 3162383) (lf 126458870415456)) (node (node (lf 100066162565254) (lf 101166210334758) (lf 100066162565254) (lf 100066162565254)) (lf 981896882577490058) (lf 3244363) (lf 8412697184591615311930)) (node (lf 1008911880453079184) (lf 12765696388745191374922) (lf 1105960) (lf 7969669054559328321544))) (node (node (node (lf 872488965) (lf 7969759128750899150860) (lf 872488965) (lf 872488965)) (lf 12886352016) (lf 15705358510) (lf 13422362676)) (node (node (lf 1302663) (lf 747682205102555162) (lf 1302663) (lf 1302663)) (lf 15235375299) (lf 3244315) (lf 119852807651368)) (node (node (lf 18143888236565) (lf 972870983906525226) (lf 18143888236565) (lf 18143888236565)) (lf 129756332400842) (lf 3473755) (lf 8634058121173113978952)) (node (lf 55528357437477) (lf 1843297) (lf 15436144742) (lf 7969732104954111623176))) (node (node (node (lf 73735) (lf 7305631310497920057364) (lf 73735) (lf 73735)) (lf 34638307581975) (lf 958517) (lf 109963645616186)) (node (node (lf 11879456909) (lf 6272640672762163413028) (lf 11879456909) (lf 11879456909)) (lf 48933166964805) (lf 3457325) (lf 900822184887795756)) (node (node (lf 846764701413228684) (lf 972886383511928902) (lf 846764701413228684) (lf 846764701413228684)) (lf 123709085556881) (lf 3359083) (lf 936845487368699952)) (node (lf 100617059360931) (lf 15772459235) (lf 125353654517812) (lf 101164197117960))) (node (node (node (lf 900799099506311300) (lf 1044953870738587668) (lf 900799099506311300) (lf 900799099506311300)) (lf 103366643761306) (lf 3162371) (lf 126457259802696)) (node (node (lf 10403111059) (lf 1044931881579446308) (lf 10403111059) (lf 10403111059)) (lf 119311039013001) (lf 3473729) (lf 900825483422728244)) (node (lf 1318945) (lf 1720468) (lf 3539315) (lf 7969624018563054534664)) (node (lf 837765199679471754) (lf 129757943210148) (lf 10469310492) (lf 1044949471886704648)))) (node (node (node (node (lf 1335429) (lf 693631312992616460) (lf 1335429) (lf 1335429)) (lf 1433767) (lf 1630370142498865194) (lf 15435874344)) (node (node (lf 918813498284261508) (lf 7969885235038023893014) (lf 918813498284261508) (lf 918813498284261508)) (lf 106115490054304) (lf 3293455) (lf 128658296356966)) (node (node (lf 85231410240267290920763402) (lf 936849888703545382) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1679437) (lf 3178833) (lf 900825484362317888)) (node (lf 11476967587) (lf 14698504347) (lf 1138740) (lf 828750301493461000))) (node (node (node (lf 1409392645) (lf 891789696731430924) (lf 1409392645) (lf 1409392645)) (lf 3959873587) (lf 24696717360) (lf 15033172020)) (node (node (lf 1187857) (lf 828753601639006240) (lf 1187857) (lf 1187857)) (lf 1630279) (lf 3211553) (lf 918844280247222312)) (node (node (lf 51129505521677) (lf 891809487940780080) (lf 51129505521677) (lf 51129505521677)) (lf 5436465227) (lf 3473761) (lf 8486511192379956658252)) (node (lf 15302172834) (lf 1585320401323032608) (lf 100059182333963) (lf 747672309497905160))) (node (node (node (lf 1122439) (lf 7674593213570546450452) (lf 1122439) (lf 1122439)) (lf 101167352135830) (lf 15638143161) (lf 123157785346106)) (node (node (lf 14026940553) (lf 7453232293481722200100) (lf 14026940553) (lf 14026940553)) (lf 48933166964745) (lf 3375413) (lf 981894675969933356)) (node (node (lf 2214846491) (lf 108856349327422) (lf 2214846491) (lf 2214846491)) (lf 114912656949392) (lf 3539307) (lf 15570264126)) (node (lf 1035927981531652230) (lf 15772442787) (lf 1008906381418037302) (lf 127555697967112))) (node (node (node (lf 221195) (lf 693636810148102166) (lf 221195) (lf 221195)) (lf 12953559197) (lf 3383707) (lf 123158993305676)) (node (node (lf 14161240211) (lf 127554355232804) (lf 14161240211) (lf 14161240211)) (lf 1044949476249747592) (lf 3195205) (lf 981894675969933364)) (node (lf 87046201075363972919820304) (lf 12618104419557713788998) (lf 3219847) (lf 828743704423596040)) (node (lf 26941055131661) (lf 1612353544697462822) (lf 105563585773596) (lf 6051198665889813790732))))) (node (node (node (node (node (lf 155653) (lf 666609714825691148) (lf 155653) (lf 155653)) (lf 1433647) (lf 15504007367) (lf 126454307012636)) (node (node (lf 1400971) (lf 6272631657866327261206) (lf 1400971) (lf 1400971)) (lf 11732417495893667069982) (lf 3293449) (lf 15435874390)) (node (node (lf 10537312389) (lf 1044949473765752868) (lf 10537312389) (lf 10537312389)) (lf 58829979623499) (lf 3227975) (lf 7379562420672666271798)) (node (lf 106113677893777) (lf 189121973370952) (lf 3473789) (lf 5682272789415183171592))) (node (node (node (lf 1335435) (lf 7305631306099873546252) (lf 1335435) (lf 1335435)) (lf 4362477609) (lf 15906726117) (lf 13422362668)) (node (node (lf 81605370723245044590002182) (lf 720660607338283034) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 4765294659) (lf 3211543) (lf 8265006121918684200988)) (node (node (lf 120409073868947) (lf 972868784883269670) (lf 120409073868947) (lf 120409073868947)) (lf 51132727140421) (lf 3490135) (lf 8265123235300205346880)) (node (lf 15235080355) (lf 6510321741) (lf 13422878792) (lf 6493992579054663139336))) (node (node (node (lf 9463472261) (lf 6125012668180596998164) (lf 9463472261) (lf 9463472261)) (lf 12550824083) (lf 811059) (lf 109963377180726)) (node (node (lf 2214731785) (lf 891813892027105312) (lf 2214731785) (lf 2214731785)) (lf 98531217821732469624815622) (lf 3309863) (lf 1008918473160097832)) (node (node (lf 103914386186389) (lf 1044943977012838448) (lf 103914386186389) (lf 103914386186389)) (lf 53331750395977) (lf 3391845) (lf 792721503602212896)) (node (lf 1368103) (lf 123709622460577) (lf 102263909990444) (lf 1044926382142177288))) (node (node (node (lf 40134925950981) (lf 972858889278570516) (lf 40134925950981) (lf 40134925950981)) (lf 1531963) (lf 1007723) (lf 112163071557696)) (node (node (lf 1543675923) (lf 7969759141945038684196) (lf 1543675923) (lf 1543675923)) (lf 12101460473106039078920) (lf 3359035) (lf 1026940568519524396)) (node (node (lf 4228112407) (lf 127556636950596) (lf 4228112407) (lf 4228112407)) (lf 1794259) (lf 3457393) (lf 127557308424272)) (node (lf 26940786647049) (lf 1603345245796859940) (lf 1026930675532202056) (lf 972852292208853000)))) (node (node (node (node (lf 548875) (lf 7674512144379207122956) (lf 548875) (lf 548875)) (lf 4228243499) (lf 1044962122311188646) (lf 12885426216)) (node (node (lf 80999653353768227677749252) (lf 7305658333195195957270) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 175926223028256) (lf 3244301) (lf 126458467762266)) (node (node (lf 819742003734659206) (lf 7453277330577507614758) (lf 819742003734659206) (lf 819742003734659206)) (lf 129206375243971) (lf 3424585) (lf 8265060179407863906358)) (node (lf 1008894837821505680) (lf 15101272265) (lf 1105931) (lf 828744803935240200))) (node (node (node (lf 1597603) (lf 1044925282898968588) (lf 1597603) (lf 1597603)) (lf 11879694480) (lf 1925351) (lf 12214255668)) (node (node (lf 1433745) (lf 6493992588950267789338) (lf 1433745) (lf 1433745)) (lf 14161600707) (lf 3326231) (lf 8265123215508996046876)) (node (node (lf 8043618171440365453450) (lf 1044949473899970598) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 114912724082829) (lf 3359067) (lf 1053952271081717832)) (node (lf 1351717) (lf 1843359) (lf 14630871130) (lf 7305649318299359805448))) (node (node (node (lf 11074117765) (lf 7969687075554907602964) (lf 11074117765) (lf 11074117765)) (lf 11363716796102272647188) (lf 1728691) (lf 126456051843126)) (node (node (lf 5436088337) (lf 127554086797344) (lf 5436088337) (lf 5436088337)) (lf 126457193447558) (lf 3522857) (lf 5771788332)) (node (node (lf 103914386137229) (lf 114361557975108) (lf 103914386137229) (lf 103914386137229)) (lf 101553310987325458780586000) (lf 3359079) (lf 101166210834470)) (node (lf 88858040197222780681601030) (lf 7181492323) (lf 102263909990452) (lf 7453277314084833198088))) (node (node (node (lf 79791760605864921497911300) (lf 7969885233938512265236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816351084699) (lf 208915397509212) (lf 119860189937736)) (node (node (lf 10403094675) (lf 7305703376888051138596) (lf 10403094675) (lf 10403094675)) (lf 119310502125705) (lf 3375425) (lf 100061329932340)) (node (node (lf 10671579287) (lf 7969930297422576746566) (lf 10671579287) (lf 10671579287)) (lf 14564352149) (lf 3359091) (lf 5903588682303826657288)) (node (lf 58827831877675) (lf 1062977070778040484) (lf 1026940571136852058) (lf 1044943974328483848)))) (node (node (node (node (lf 1106053) (lf 6051225687487578062860) (lf 1106053) (lf 1106053)) (lf 1450159) (lf 128108541542600) (lf 14630469672)) (node (node (lf 112710479093893) (lf 936831191234412566) (lf 112710479093893) (lf 112710479093893)) (lf 106115557105825) (lf 3211535) (lf 128657893703776)) (node (node (lf 819742003734659206) (lf 101166210383910) (lf 819742003734659206) (lf 819742003734659206)) (lf 1053954476615417994) (lf 3391821) (lf 8486484160886587736122)) (node (lf 1008911880453062800) (lf 12765696388745191374874) (lf 1138728) (lf 5903651732698609958920))) (node (node (node (lf 1409359877) (lf 1044928581433901068) (lf 1409359877) (lf 1409359877)) (lf 3691421747) (lf 3014736) (lf 13690830900)) (node (node (lf 1433735) (lf 7305658335394219212826) (lf 1433735) (lf 1433735)) (lf 55530505183301) (lf 3440925) (lf 900819985864507432)) (node (node (lf 18143888236557) (lf 936849889374634032) (lf 18143888236557) (lf 18143888236557)) (lf 114362968260748) (lf 3318163) (lf 8412724213885960978504)) (node (lf 55528894308389) (lf 53332555735073) (lf 15436177510) (lf 1044925282630533128))) (node (node (node (lf 188423) (lf 7969714097152671875092) (lf 188423) (lf 188423)) (lf 101717107957927) (lf 7986798679) (lf 112162668904506)) (node (node (lf 14026940557) (lf 828753601907441700) (lf 14026940557) (lf 14026940557)) (lf 40136939708425) (lf 3522861) (lf 900825483422728236)) (node (node (lf 846763051944411276) (lf 127556637884486) (lf 846763051944411276) (lf 846763051944411276)) (lf 123709085524113) (lf 3391851) (lf 127555160940592)) (node (lf 819750800901554310) (lf 15369789635) (lf 128652189450292) (lf 891813890416492552))) (node (node (node (lf 109960357789828) (lf 5903651740395191353366) (lf 109960357789828) (lf 109960357789828)) (lf 102816283967642) (lf 3195139) (lf 128656283091016)) (node (node (lf 12013723795) (lf 936849888569327652) (lf 12013723795) (lf 12013723795)) (lf 128107132035209) (lf 3522881) (lf 981890277923356724)) (node (lf 53330676293661) (lf 1769620) (lf 3252619) (lf 5534689829625983565832)) (node (lf 1053937981793255562) (lf 1892455) (lf 10469408796) (lf 5534689831825006821388)))) (node (node (node (node (lf 1597573) (lf 7305604284502109274124) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 15906726059) (lf 15704342568)) (node (node (lf 253969) (lf 1044943975268007958) (lf 253969) (lf 253969)) (lf 106115489988768) (lf 3178773) (lf 981870486713860124)) (node (node (lf 85232590831888008332066826) (lf 972878685722574886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535388921925) (lf 3211601) (lf 8043681241621995257920)) (node (lf 12013838499) (lf 120410617757850) (lf 12214919222) (lf 720650711733633032))) (node (node (node (lf 2483134469) (lf 891789696731480076) (lf 2483134469) (lf 2483134469)) (lf 12550856883) (lf 958547) (lf 15301640244)) (node (node (lf 1140957193) (lf 7305658338692754096160) (lf 1140957193) (lf 1140957193)) (lf 47834058006599) (lf 3244321) (lf 109956934729768)) (node (node (lf 10478164982626875768844) (lf 936845484885573680) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 5436465223) (lf 3490145) (lf 8486511200076538052698)) (node (lf 125355399856260) (lf 12986944727638820388896) (lf 105562176487464) (lf 7305658325498614562824))) (node (node (node (lf 1237127) (lf 7969741118750436147220) (lf 1237127) (lf 1237127)) (lf 101167352037526) (lf 1900760) (lf 125356808634426)) (node (node (lf 11879587985) (lf 7969741127546529169444) (lf 11879587985) (lf 11879587985)) (lf 48933703852101) (lf 3391797) (lf 1008916274136809516)) (node (node (lf 2214846487) (lf 118753161936958) (lf 2214846487) (lf 2214846487)) (lf 123159329734800) (lf 3285391) (lf 936857581996605510)) (node (lf 8486322024707295297670) (lf 8634112179769926238370) (lf 981886982677020730) (lf 972852292208803848))) (node (node (node (lf 352267) (lf 7305604289999667413014) (lf 352267) (lf 352267)) (lf 35738356244535) (lf 3178761) (lf 125358016593996)) (node (node (lf 1220629) (lf 7674737337554715590692) (lf 1220629) (lf 1220629)) (lf 1044953874766045320) (lf 3227973) (lf 1026930672914726964)) (node (lf 10625756967207516225552) (lf 1777753) (lf 3375485) (lf 666607516205088776)) (node (lf 24741897609229) (lf 15638257891) (lf 109961632350236) (lf 6124985642184786214924))))) (node (node (node (node (node (lf 286725) (lf 666609715228344332) (lf 286725) (lf 286725)) (lf 3288719403) (lf 15504007335) (lf 360488)) (node (node (lf 1663115) (lf 6493992586751244533782) (lf 1663115) (lf 1663115)) (lf 1581121) (lf 3326217) (lf 15704342614)) (node (node (lf 85771907383428) (lf 828755801064947750) (lf 85771907383428) (lf 85771907383428)) (lf 99739700883462732043010058) (lf 3260743) (lf 900819986804178998)) (node (lf 123705863938193) (lf 15101272265) (lf 3506557) (lf 6051207670890045292552))) (node (node (node (lf 1597579) (lf 7969714092754625363980) (lf 1597579) (lf 1597579)) (lf 91880723694654925561987088) (lf 15906726093) (lf 704556)) (node (node (lf 1187979) (lf 7305631313796454940698) (lf 1187979) (lf 1187979)) (lf 5033730115) (lf 3227927) (lf 900805693153017884)) (node (node (lf 6862900449933387776138) (lf 7674737338654227218470) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535388872717) (lf 3178841) (lf 8412634141893413404744)) (node (lf 12013887651) (lf 6510321693) (lf 13422911560) (lf 828752500516749320))) (node (node (node (lf 10000343173) (lf 828747003763834900) (lf 10000343173) (lf 10000343173)) (lf 837769598262853778) (lf 111830139851395718072385586) (lf 12214517814)) (node (node (lf 3288473609) (lf 891800691847757856) (lf 3288473609) (lf 3288473609)) (lf 109964519030918) (lf 3408169) (lf 1026940568519524392)) (node (node (lf 103914386186381) (lf 7969930285327948841008) (lf 103914386186381) (lf 103914386186381)) (lf 5436448841) (lf 3424613) (lf 891800695404544032)) (node (lf 56627600613411) (lf 123709555343520) (lf 119856096297004) (lf 828759097586614280))) (node (node (node (lf 40134926016521) (lf 891794094777991188) (lf 40134926016521) (lf 40134926016521)) (lf 34638576050203) (lf 1007707) (lf 119859653066816)) (node (node (lf 1812111379) (lf 1044928583044513828) (lf 1812111379) (lf 1812111379)) (lf 119311039013063) (lf 3244351) (lf 1035947767908483116)) (node (node (lf 10805829787) (lf 972888576092618820) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 3482023) (lf 127557308473424)) (node (lf 1333091880732508196) (lf 128108474425509) (lf 981896878281670732) (lf 127552476184584)))) (node (node (node (node (lf 286739) (lf 7969660049559096819724) (lf 286739) (lf 286739)) (lf 4228243495) (lf 15638257893) (lf 13422362664)) (node (node (lf 81000833945388945089052676) (lf 7305703369191469744150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 175926222913568) (lf 3260685) (lf 128657491050586)) (node (node (lf 86871553228934) (lf 7969786164642314584102) (lf 86871553228934) (lf 86871553228934)) (lf 129207314784459) (lf 3162443) (lf 7379562422871689527354)) (node (lf 1008911880453079196) (lf 1794139) (lf 10470088732) (lf 675614715459846152))) (node (node (node (lf 7158066364012550996100) (lf 828753600296828940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105564995960976) (lf 1925295) (lf 12482723892)) (node (node (lf 1302667) (lf 7969732114849716273178) (lf 1302667) (lf 1302667)) (lf 15235342531) (lf 3162395) (lf 119852807585832)) (node (node (lf 8043618172539877081226) (lf 7674638261661448142890) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 130305886871693) (lf 3391835) (lf 8412697192288196706376)) (node (lf 55528894275619) (lf 1794207) (lf 15033491552) (lf 7453223270889304653832))) (node (node (node (lf 11074183301) (lf 828750302298767380) (lf 11074183301) (lf 11074183301)) (lf 1387172460461588500) (lf 15168323762) (lf 128655075131446)) (node (node (lf 9731940489) (lf 7969885240535582031904) (lf 9731940489) (lf 9731940489)) (lf 1646665) (lf 3391789) (lf 119852807651372)) (node (node (lf 720662262378037388) (lf 118759604551748) (lf 720662262378037388) (lf 720662262378037388)) (lf 123709085556937) (lf 3408231) (lf 127554489901094)) (node (lf 88859811084653856798556166) (lf 6913024035) (lf 112159514787892) (lf 7969786148149640167432))) (node (node (node (lf 9740205152083120300038) (lf 7969930269934786052116) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 103366643826858) (lf 1941693) (lf 123158724870216)) (node (node (lf 12013707411) (lf 7453277329477995986980) (lf 12013707411) (lf 12013707411)) (lf 128106595147913) (lf 3408193) (lf 1008906378532012084)) (node (node (lf 1302683) (lf 1044949476047454278) (lf 1302683) (lf 1302683)) (lf 1769682) (lf 3424627) (lf 630578719186059272)) (node (lf 129205167055019) (lf 127558718603428) (lf 1053962168901124186) (lf 7969903241739952013320)))) (node (node (node (node (lf 1138821) (lf 6125012663782550487052) (lf 1138821) (lf 1138821)) (lf 11745452199) (lf 1925227) (lf 15033172008)) (node (node (lf 702640716170477700) (lf 972859988790247446) (lf 702640716170477700) (lf 702640716170477700)) (lf 106115288670369) (lf 3244303) (lf 126459138850916)) (node (node (lf 50031738724379) (lf 891813892429758502) (lf 50031738724379) (lf 50031738724379)) (lf 1053962173263995018) (lf 3440973) (lf 8634058113476532584506)) (node (lf 2617548835) (lf 14698569931) (lf 425991) (lf 6125012661583527231496))) (node (node (node (lf 2483101701) (lf 7305703363693911605260) (lf 2483101701) (lf 2483101701)) (lf 3959857203) (lf 3014704) (lf 704564)) (node (node (lf 1433759) (lf 7969741122048971030554) (lf 1433759) (lf 1433759)) (lf 11953832472922519257092) (lf 3522845) (lf 900822184887795752)) (node (node (lf 15944730714125) (lf 127555698294832) (lf 15944730714125) (lf 15944730714125)) (lf 129756131049612) (lf 3408225) (lf 8486511190180933402696)) (node (lf 55528894341157) (lf 53332287299617) (lf 9060057128) (lf 6272640657369000624136))) (node (node (node (lf 319495) (lf 828753600833699860) (lf 319495) (lf 319495)) (lf 101717107859607) (lf 7986798647) (lf 12482953274)) (node (node (lf 10805715081) (lf 747687702258040868) (lf 10805715081) (lf 10805715081)) (lf 48933703852103) (lf 3244337) (lf 981890277923356716)) (node (node (lf 846764701413179532) (lf 972891881070067792) (lf 846764701413179532) (lf 846764701413179532)) (lf 123159329734856) (lf 3441003) (lf 108864000188486)) (node (lf 1035923583015338118) (lf 15369789603) (lf 837769595577647158) (lf 936849886690279432))) (node (node (node (lf 109960827576454) (lf 6051225692985136201750) (lf 109960827576454) (lf 109960827576454)) (lf 12953559227) (lf 3318163) (lf 13690912844)) (node (node (lf 14161207443) (lf 127555698196516) (lf 14161207443) (lf 14161207443)) (lf 128107668906121) (lf 3547567) (lf 918844280247222324)) (node (lf 10625612834976808796176) (lf 48934106488855) (lf 3449251) (lf 5682263782215928414216)) (node (lf 1053944579064422538) (lf 1612353544697692230) (lf 100066027552796) (lf 5682263784414951669772)))) (node (node (node (node (lf 1204359) (lf 7969687071156861091852) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 15772442827) (lf 426028)) (node (node (lf 647185) (lf 6125039693076896153626) (lf 647185) (lf 647185)) (lf 106115221553312) (lf 3195157) (lf 981870486713892892)) (node (node (lf 102815008792731) (lf 127555698212902) (lf 102815008792731) (lf 102815008792731)) (lf 44535388921869) (lf 3244369) (lf 8265042170506912530496)) (node (lf 15235063971) (lf 6510321755) (lf 12214951990) (lf 7969714090555602108424))) (node (node (node (lf 4630618117) (lf 972854491232108556) (lf 4630618117) (lf 4630618117)) (lf 12282388643) (lf 1007715) (lf 15435874356)) (node (node (lf 2214731789) (lf 7674593220167616217120) (lf 2214731789) (lf 2214731789)) (lf 56630687899719) (lf 3277089) (lf 981894675969933352)) (node (node (lf 88521223397525) (lf 972874282441408560) (lf 88521223397525) (lf 88521223397525)) (lf 5302214727) (lf 3514795) (lf 8486529214475047567450)) (node (lf 125355399856260) (lf 15101272273) (lf 119856096297000) (lf 7453232278088559411208))) (node (node (node (lf 1368199) (lf 101165002424340) (lf 1368199) (lf 1368199)) (lf 100617260679318) (lf 1900728) (lf 126456320278586)) (node (node (lf 14027071633) (lf 1044926384021225508) (lf 14027071633) (lf 14027071633)) (lf 44535120437257) (lf 3424565) (lf 1026930672914726956)) (node (node (lf 4228128799) (lf 972886377069330494) (lf 4228128799) (lf 4228128799)) (lf 123159329702032) (lf 3375473) (lf 936857582399258694)) (node (lf 26940786663461) (lf 1876069) (lf 1008908580441292858) (lf 891787497708224520))) (node (node (node (lf 614411) (lf 1044919786011836438) (lf 614411) (lf 614411)) (lf 35738356244511) (lf 3211529) (lf 14630469718)) (node (node (lf 10182836931262867980292) (lf 7969885242734605287460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1663051) (lf 3342661) (lf 125351037157428)) (node (lf 106113677910173) (lf 53332287348809) (lf 3391869) (lf 7305577260705321746440)) (node (lf 26941055082509) (lf 15638257863) (lf 119857237147676) (lf 6272559594774731063308))))) (node (node (node (node (node (lf 155659) (lf 7305577262904345001996) (lf 155659) (lf 155659)) (lf 3288719399) (lf 127008828350631) (lf 426024)) (node (node (lf 1155085) (lf 6494001593950499291158) (lf 1155085) (lf 1155085)) (lf 35738356162593) (lf 3178765) (lf 123159932829786)) (node (node (lf 10256632915856606773254) (lf 828759099599880230) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 99740291179273090748661770) (lf 3293511) (lf 8043681236124437119030)) (node (lf 123708011454621) (lf 1843417) (lf 3539325) (lf 6124994647185017716744))) (node (node (node (lf 1335443) (lf 6493992581253686394892) (lf 1335443) (lf 1335443)) (lf 105564995960976) (lf 15906676941) (lf 14630469676)) (node (node (lf 1187975) (lf 7969714100451206758426) (lf 1187975) (lf 1187975)) (lf 5033746499) (lf 3277079) (lf 8265042150715703230492)) (node (node (lf 8043492070650799079562) (lf 7969885243834116915238) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12249052440094493409292) (lf 3277145) (lf 8486421118188385828936)) (node (lf 15235113123) (lf 6241755165) (lf 1106006) (lf 738665109840494600))) (node (node (node (lf 11074084997) (lf 693635711039127572) (lf 11074084997) (lf 11074084997)) (lf 1387172460461703204) (lf 1859795) (lf 119858981978166)) (node (node (lf 5435957257) (lf 936836688792551456) (lf 5435957257) (lf 5435957257)) (lf 1035937878814244998) (lf 3424553) (lf 1035947767908483112)) (node (node (lf 88521223348365) (lf 1044949474571059248) (lf 88521223348365) (lf 88521223348365)) (lf 6510223437) (lf 3457381) (lf 127554355683364)) (node (lf 56628003282983) (lf 6913040483) (lf 123154631229484) (lf 792708305771692040))) (node (node (node (lf 9740061023700435124228) (lf 936830091722784788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11585104751532957909034) (lf 1007675) (lf 125357211287616)) (node (node (lf 1812127763) (lf 828759099465662500) (lf 1812127763) (lf 1812127763)) (lf 128107132035271) (lf 3309887) (lf 1035953265466703916)) (node (node (lf 10805829783) (lf 972891874627551300) (lf 10805829783) (lf 10805829783)) (lf 1728659) (lf 3506545) (lf 5460866824533992112136)) (node (lf 1333091880732491784) (lf 130307766132901) (lf 1008918476045942860) (lf 7674737322161552801800)))) (node (node (node (node (lf 548883) (lf 1044916486805815308) (lf 548883) (lf 548883)) (lf 11879702699) (lf 15638257865) (lf 13690830888)) (node (node (lf 81000834017446539126980612) (lf 891813891356016662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115557171377) (lf 3326221) (lf 125359358771296)) (node (node (lf 100065692762246) (lf 1044931881713664038) (lf 100065692762246) (lf 100065692762246)) (lf 129207314768067) (lf 3195211) (lf 900822185827434554)) (node (lf 8265006124671624773776) (lf 51133398212635) (lf 10470121500) (lf 7674521149379438624776))) (node (node (node (lf 1089541) (lf 7305658327697637818380) (lf 1089541) (lf 1089541)) (lf 105564995960976) (lf 1892527) (lf 12885426228)) (node (node (lf 1433739) (lf 828753601236353050) (lf 1433739) (lf 1433739)) (lf 14161633475) (lf 3195163) (lf 109955995041832)) (node (node (lf 1286173) (lf 1044931881982099498) (lf 1286173) (lf 1286173)) (lf 130306155323533) (lf 3440987) (lf 8486484168583169130568)) (node (lf 29140078370853) (lf 15034171550) (lf 15301927012) (lf 7674584199774221926408))) (node (node (node (lf 1105927) (lf 720657308803399700) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 958565) (lf 105565599039546)) (node (node (lf 10805715085) (lf 1044943975939096608) (lf 10805715085) (lf 10805715085)) (lf 44535120453701) (lf 3440941) (lf 1026920777309929516)) (node (node (lf 846764701413228692) (lf 936857586492899398) (lf 846764701413228692) (lf 846764701413228692)) (lf 114912724066449) (lf 3424615) (lf 891809491094913072)) (node (lf 88859811120685952352403462) (lf 15504023779) (lf 123154631229492) (lf 1044931879700398088))) (node (node (node (lf 79174032212100) (lf 1044949472692011028) (lf 79174032212100) (lf 79174032212100)) (lf 103366643826842) (lf 1933500) (lf 125357748158536)) (node (node (lf 14161191059) (lf 7969786163542802956324) (lf 14161191059) (lf 14161191059)) (lf 128107668971721) (lf 3440961) (lf 1026920777309929524)) (node (node (lf 1302679) (lf 1044953874094030918) (lf 1302679) (lf 1302679)) (lf 14497235092) (lf 3506547) (lf 7305541231908302716936)) (node (lf 129205167022243) (lf 129757741858980) (lf 1053965467436007520) (lf 7969930263337716285448)))) (node (node (node (node (lf 1204357) (lf 828747003226963980) (lf 1204357) (lf 1204357)) (lf 1433771) (lf 1630370142498865226) (lf 15301640232)) (node (node (lf 7526974222789667537028) (lf 7674737329858134196246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 106115490054320) (lf 3260687) (lf 128658162139236)) (node (node (lf 50031738707987) (lf 909828290939273254) (lf 50031738707987) (lf 50031738707987)) (lf 1053962173196812426) (lf 3457357) (lf 7527172407557188288576)) (node (lf 11208532131) (lf 14698569883) (lf 1105972) (lf 693629113566707720))) (node (node (node (lf 4630585349) (lf 1044931879968833548) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 24696717360) (lf 14630469684)) (node (node (lf 783713206245867654) (lf 7969732118148251156512) (lf 783713206245867654) (lf 783713206245867654)) (lf 97926681079912863791333380) (lf 3178785) (lf 981890277923356712)) (node (node (lf 18143888187405) (lf 891809487940730928) (lf 18143888187405) (lf 18143888187405)) (lf 129756332400780) (lf 3440993) (lf 8486484170782192386124)) (node (lf 11074289796) (lf 1585320401323098192) (lf 9328558120) (lf 828753600028393480))) (node (node (node (lf 581639) (lf 747678906567671828) (lf 581639) (lf 581639)) (lf 101167352135846) (lf 7986667575) (lf 119859250413626)) (node (node (lf 11879456905) (lf 7305658340891777351716) (lf 11879456905) (lf 11879456905)) (lf 44535120453641) (lf 3309873) (lf 109956934729772)) (node (node (lf 1302559) (lf 127557308973136) (lf 1302559) (lf 1302559)) (lf 1008921229187940496) (lf 3457387) (lf 114361558327376)) (node (lf 1035927981061849222) (lf 15772442819) (lf 981884783653765174) (lf 972878683709308936))) (node (node (node (lf 106507) (lf 6125012669280108625942) (lf 106507) (lf 106507)) (lf 12685107357) (lf 3482023) (lf 119860458373196)) (node (node (lf 12013756563) (lf 891802890871013412) (lf 12013756563) (lf 12013756563)) (lf 972891882211819656) (lf 3178821) (lf 109956934729780)) (node (lf 10625756950164884652048) (lf 47834326425623) (lf 3187075) (lf 5903624711100845686792)) (node (lf 26941055131685) (lf 1612353544697692198) (lf 102265050841116) (lf 5903624713299868942348)))) (node (node (node (node (lf 1335431) (lf 828750301761896460) (lf 1335431) (lf 1335431)) (lf 3288703017) (lf 15772246187) (lf 12482723884)) (node (node (lf 647199) (lf 828750302701420570) (lf 647199) (lf 647199)) (lf 869298094524989600) (lf 3227925) (lf 981870486713958428)) (node (node (lf 120407060603027) (lf 891803990382641190) (lf 120407060603027) (lf 120407060603027)) (lf 42336231399437) (lf 3342673) (lf 8412616123096857378880)) (node (lf 11476983971) (lf 6241869901) (lf 12483387450) (lf 1044923083607244808))) (node (node (node (lf 4630683653) (lf 7969885229540465754124) (lf 4630683653) (lf 4630683653)) (lf 12282388627) (lf 1007667) (lf 15704342580)) (node (node (lf 3288473613) (lf 7305703374689027883040) (lf 3288473613) (lf 3288473613)) (lf 98530627489893313900199942) (lf 3162407) (lf 1026930672914726952)) (node (node (lf 88521223397517) (lf 7674737344151785357360) (lf 88521223397517) (lf 88521223397517)) (lf 1712209) (lf 3539297) (lf 8634103167064992415834)) (node (lf 125355399856260) (lf 15101272225) (lf 123154631229480) (lf 7674593206973476683784))) (node (node (node (lf 1630343) (lf 891813891221798932) (lf 1630343) (lf 1630343)) (lf 12953526455) (lf 1769656) (lf 128655343566906)) (node (node (lf 14027202705) (lf 765702100767555620) (lf 14027202705) (lf 14027202705)) (lf 48933166948361) (lf 3473717) (lf 125351037157420)) (node (node (lf 2080595991) (lf 936857579513495620) (lf 2080595991) (lf 2080595991)) (lf 1728595) (lf 3408241) (lf 972886379418288198)) (node (lf 22542605918217) (lf 1603345245797105732) (lf 900825487919087680) (lf 909801896486141960))) (node (node (node (lf 1155211) (lf 720658407912374294) (lf 1155211) (lf 1155211)) (lf 96111964126363120197550110) (lf 3227913) (lf 15033172054)) (node (node (lf 1243008891726479364) (lf 1044943976207532068) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 50033081294923) (lf 3162439) (lf 1026940568519524404)) (node (lf 123705863954589) (lf 1549291054346977352) (lf 3416479) (lf 7674512142180183867400)) (node (lf 1351106279510458404) (lf 15638257831) (lf 123155772080156) (lf 6493920523659648335884))))))
set_option maxRecDepth 524288 in
private def p16605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c2c4848a9333122c24f80fe851711ac279828a8b1311fc033458781aa161602281928b07160429d83b68aff03741ab457d80ee26fa0e0c055038115e605e89da8aef031c502457581ca278a2b9c04d133115960ad89fc800b056c002455b867628022abc077140509a623382688a9f01340db406b80a201aa033c05100cd01a6028806880db0144036441988c6106220bc463082d0e462328390823301e408c41cb80aa072a047c077011d046e03c811a8587015c16142c180ae0b02045c07701150c1e03e8306857f015c15f41cf80aa073a0e6c055039904260298108820f014c083430580fa0c12046c0770119092e228824a84931144124424d88a20932123c451048d0e4e232839287c7113c1f143df889e0f7a1f0c44f07c101be02d806e8a8b15d42a7450b8aea142a263c575098d14f62ba85448a2715fc2be450d8afe144a266c57f0999127e2b9849e892315dc24840118aee004227ac5770a1913ce27a84f289c313d427044d389ea134a265c4f5099512d627a84b48a7714f429d45238a7a148a2a8c5650aad145e2b285168a8f15942a344718b1211c22a5c5890aa114a62c4854a89d313a4294451f89d2147a27ec4e909f9149e2ad8526897b156c25e44f98af213e2235c58708d516062c2846a8afb15f423545718b0611aa2b7c58108d511162b884448ad715bc22244718ad61112008c4710021274e073805313a5287e0ac8a1e93cb11444f249a9810626a24d0c0831341262e06e898a813301fc04c41d380ba074a189c0850625075e02e81d683ab01740ea41d980ba07620f8c08303e107ce04181f283eb020c0fa411380b6044a03ac05900e9025e03f8096821b016c086407180b201c24bec08112f9049e0408126824b0204092412b810204aa163c05f058d0b2602f82c894470aa4162498d81b226320edc05d03b5127623e8579093a03fa510c42708dd273602d89cc943f01e4072813102310f5e1eb802c943b137c268c56509a1137606284dc8223016c088409580fe025250dc20901920a1c112410b80b6059c0854a198782264250bc043019a064a50ac049020914ce0b483bf03150b2e02f82ca89cf14cc27344ad8aee12b2509c077017e07f401d808a9303020c4c04a11808e263a4ecc0df016d26fe4ec808e8217042c00b89be941f02dc010810c941b084c1174a0b89fe11ea504c56909ea13cc14649f186320d62287c9f102f5135e2bc850e862b021418a40a38146135c0844a0780ba084405b4a0585ba0d2a001c2510005280e018808e9403014416b82c093ff0f0c1ae49fd80a204224e8c47f0a39124624880a2838307040e649cb809a041226ac05103be00d403344c388fe1352002c0c303c2081c001c051000614cc26181cb001a00144e5400380a2120c25480028963129425844738022028c4e8847293f703a44fc410f80b6043a4fcc05b02de04324fbc05b01d227da27dc57309f527de0b3810c8a1313a428449d993b2028a249c4930145278e0198051018604c403489e301f9278602689e093eb11fc24549f3843a0a324f8c4a50975123e28f84e9091d132626f8565099127be05480b100dd27b602d80e9021d14b62bf852c93d70b9c1ac49e984460a2224cc4990145138e2288235049111e6144847909c5279e0c3829a93cb08d412349c3819e270a4f1c49d0af211f24f0c197036d09a6228823504d1267e023899e898315cc26049df897611fe2b9847e89bb01540f089de84d3091c26e826893bf00cc03344898af212224e4c445139215024eec187053d276e0ac8133014602344ecc4910aee121a24ac4950145140e2b985028007019c0018106931b011c4c6406f808a01ba4ebc085016d125e24b80a2894b15cc25244d7894a15cc24a4497892e129c083447588ea135a4e1c07f028e270a250c5770941275603389c58146271423d49d382be041a25fc577097d12be2bc84ae89ff15dc27f49d18af2124a4e7c4b702ed04a60408128939b03a408549cb820e019c250857708f527262c4856a862f021418b49c788ea130a2a9c57f0aa5070626180a308ea12620dcc1b9003207024e2c5770921270e024809480e701640394563886a11de23b85629383006c01581b68af715ec23549bf81aa01ba4dec33f066104b6040812c89bb137427141a38342068c22649bb871226e6207845a936f024419b44db8afe136a4dac36306d926ce22982bd06f126c61b1836e935f097c22f44eb833600b223cc47909d513762c484d8833b11ac0ce84dc8adb061c1e2452f888a14bc2ba856c8a43162429049ad84de09c412081f2935715d426e43db804e00a41ed49a9842a07ca4d3c427066126961c3845a934710941868330934306640f8499f80b20bd4039499d85520c424cdc08505520c5a4ccc105004e06f24cbc0a9075d129e2ad84a6932b113c1f1899388d615140cec5750b01066e0cd819d08990b1602f82c4932305a41d7498f81aa064e02c806e831b064c054818c931b0164179807093170f041ae498981b608b24c3c0db130b0a541174311810a0c424c1c27908dd14ae1c8846b0a5616242bd4981842e07d22a1c57f0a8525fe23584d10aca160a4bec0f9024d25ee1b28367005925e6110843884cf119c11c827b04cd076e0cf821503b525de1ce897588ca0d841c84973844207fa4b8c1c903c9) (ReplayFast.packedGroup 6 0x27f4437477f8ee60b343bf881305a60b5c433477f8ee60b6416b877f10c21164436477f80ba016c1de885b10820dbc225886304ba220a3b9c1bd00b2016c3b98a0f0f020ef43bd877e941f0dd42d349998a0a140c2538495000e0422452c3b103791f0e13c81048b37166c3e1457980f215e243bc3c707bd208e10680029037136c126479385a6252a3bbc13710ed1dd63ba88a5026a208a3bac1370262206a3b5c2a706091da63b487770ece04cc3ba47698ed21dac09a87928ed304dc098876890ef266404645ad93661f4a0dec877037a0e242d64a0b806e01a44f3c2b709f211f22d6c5ad0b451dee02f877b05ae0b74432477b80be01643be82cf0ef526ce16b82dd1291251e12f845c925b07742c8492b837a16b61a485ac9213088c146488186ea2202474c2a31415238602f805d00b21eec46bc8d703c6242246fc1dd03be1f3246aca7711a30bfc12348b385460ad243ec2a30f9d06f60de8877816221164da83ae8f9f11f427c82b48b3707743e741bd8b2221dc22c83891166097c02e8013003e166c409887d037a211449581c90b6122ce053859106ba02cc053805d116624ac0f08227128d22ce02c87f0913b09d414d487d80ba01643f8892b03be240a43bc0b3014e017402c845d10fa0bbc43b488384a2166a43ec0b3014e017402c835d10ef24643ea859103c208ac499487583c2077c473484d83c21642422c05f00ba20561e7840a8a47114c29189b29027029c1ae47a78166029c115479785ea01d23c1c01903a5070610381c08bdf111c22581a88bdb05ac08645eb85460b4415f45d9808617622f4c4fb0a21179e1cb812c8bcb068c0e945dd84ee11ba158c2b10899176e1cc899c8bb3033403845d7809a0fba20ec41d0aa30ac418945318aa214c22eac05b141d008e02e81d5004602da2e9c04500e51746209845a8b9f0e241b645cd8886092a2e5c2b307bd172623689e68b8f268450245c5861a0cd228bc0890ae2145c193415388a2054a2e1c7b712260b4c48a45c18712104a2dfc549099607922dec53d0ac116ce01085b30b6f0e1c22f45b3815a22a41d745ab869a0f122d4c84d108a04cc400459d870a0db2180c3e105ff151c26f424984660922089c27900fe0204089426985fe0c042394153833a2792089c18702a1008608980af014a021400a80830046064c0e9802104f2210c14a818704d2054c2e585b7036e17042ce81b10ba228142e981eb08de173c0528083084e17341ad8347043e24b22cec0830b55054e13c8843030e0a5403f808108a222a4237815301f616742e185c50b8e119c271839d033916761198451002a008c0db824909be13844d585470b3a11942d4846a8b57204c2d5826511aa1e9c0f088e88b57237c441825111a116a60428083073e0e742ee85bf0bce06bc21288130bde0e3c0f588e08b3b11442ed85bd0bd2119c0d7856f0746179421384250bd617b42c7c3c907c109a62ea85c90bb2114411a82690492138423388a9113a175a134c07f010203ec0a94021815e008c0e981130b1e16744548021002a04140528193015a16642cf85930b5604542d485b30f2e22cc1348387031620522d9c593014a00540c98023010221dc3c181c903be16cc43a887d081a06f2459c0a5002a064c01280810f2e09a445a8375116622ae16583fd08b509a612881df04d11e5e040879504a21e5a454c0850102292a44ec39d08d5210e03f808102a1204e03f80830102204c45481f91155044e05680210225205603f8081113a210c09b8814951f15c423b84328ac7158c2b84a618ae2151c1ef49f594c210622abc03100d227d42ab4a8d88ee15c2412c1351049069e10a819f03a906960d281a708992a2e0cb81d49513012411840db81b62a1e0b480b6950b0c7418d88049507098422f4a8181ba033c405411982be039c08c45818a7616024dfc2df137d29fe07180e70fe929f61978a6c8147014c051423181a20262114c231015608a2277c9ab09dd29ee11d826c94f30af44b64a77878e0f8253ac5290a8129ce075812494e3111c1f449a1842e2682537c57108ee10e2536c0d3013129ae11984e1048d29a61b1837094cf061c14c4a658a6a0eda531c10306e106161ea83d3005905fe0c2817f016d29862a8857094bf09d42374a5d833207ca0e6c4950012073252dc07f019e02da52cc017036d28b62368330944b05d4512808a89330374516427f84120a1c24c84e704fd295e05f831f007a023a505c03705a60b045058068927324f44a082df127124f616982d9127929561cb897c94a7022c5128176940b108c5024a5185e201d2527c0df04550f5e1ec83d6949b0e341d74403805203b407782cb08061132525c36307350ab615682ab08990a4e118829308dd29264c78167002e0432523c12f012929160b3810c94870bac0384a4181be08ba51fc13302e928f6026854f1477009c0824a39851e11ba51bc03105ba0c940348a3593ea0232519c425084128c61e883e8945f084c115428184ca0a02516c3c1031d28ae1328161023128a61da834a944f0a8c15f4a25891212e2502c3d1084101b617083b500da277c0bb4a038062019a500c3250119273e24889ce93fb0ef41ae44b1821212c408d49e3809202520dfc19b037d1276019849c93b70a8c160456b884a11ba291c5230ad526fe24e80688b13)) (q (ReplayFast.packedGroup 6 0x75a2c5c1f71435162610b841f086116063c08825114d159616b85ba82f700c40bd44dd8b7a10d207cc0f90bcd06ee0cc81ba893b05b45394305854a0c6c182422787fa0b1a0e6c19f135105ee05d85888163235c0f0822680bf03543cb405b81ae1e5a027c07300360b12020c04f008205ec02f82d900b60b4c44a405f80b601643c882d10f19013e49583bd008205ec02d878f05a60b5c449404182f6017c058849d05a613740de8041077e1df2020c17b093a0b4c16b84dd00ba2484020804f039a1e9c49d44dd837a0ef4058449d837a02c424e817b00b211641de883c838306540e044d58b020eea15dc399024d0a3e05e8a24839b056c06180e309ba0784103847b08fe128425f8565057a0aec0e640b1816205ec3b682d705b2135424e83c50b160a3c4a2458b80ba213449444d58b4e01043b6817b0ede162c16982d900ba013c15d89230f4e232449e80c302b613523c0c137026220723b7c3c10163010407d80b113620eba3b6c76d141e05ea3b6c17b0eda0aec2d3476d80b201043b6879d00ba1f043b782510fb51dbe2c5815b00b2038c05980a7009e1dbc24b80c904561f323b7c05d00b21f0410687da8edb05ec02c876d059a1dba3bfc0fb06e51dc6225825c893b127402c817b0ee221023bdc2cf0fa11dc616680a706ba016402d849d0f1605ec50783bd0fad12760bd82d705a60b644a6877b02f60b4c16b877f129505ee16680a700be1f4c0bd849d0ee226cc4ff894e8ee31f4c02f849d02f60b343b8876f8782204a24ec17b0fa6017c166849d0ede1f842dd449d82f61f4c020805f0f02116424e479b84420a323c0c0fb059a1f841b945bb92c60b744b6449d8f6a1e6a0bdc05f02f612743d388be893b1f4c0bd805f00ba213445d417b8fa6017c02d817b0b761e9c24e815b111e225c170889908b2226a24ec7d30082017c02e805b0f02249444b893f093a13723c0c7d30082030c019805f00ba016c1a48177097611fc24f87ed09ba1e0444547ed80be016c446878181c603fa24ec0e3093916ee0208137025e017c053805b002616ec04a88108b7704bc020813700be029c02e80130b76025441745bb82b6010409787d3026e030c02f886d0f4e20d42dd81e1000620e22ddc05f040e083449b44d589ba081c4e2417b859a029c02f805b02f6056c0ac887b09aa1e041d4835c89ab010407d82cd0efe11bc41d87ed02aa16320bdc2cd014e05ec1ae422783be23aa0bdc7d30082030c019817b097611fc03380b3014e017c009801f045606dc2dd88e109aa23aa0bdc3b10fa6010406180b3014e017c0bb817b026e0a144348839050e089c41a483b80be01043e98869026e20ec16f83bd107d21ae09b886a90db029c009809490d702f40464869814e004c52347d38fa6016402f87ea8fa7010407d87d306e51dde01c80bd0eed1f4e02c805f08b21f4a433c3e910cb111c1b848418fa20b3c3ea483d8fca0b3c3f847ed814e0cbc1ac478f80b601643c682cf0f1d00161288004811f07f404747e18786204a3efc3cf07d11e06058801d025a09dc09347738ee61f4c16f89488ee70b6416887d08ee31dc416c82d712a91dc64a882e1129d1dbe4b182df12dd0a3e05980a7130901063d38773037a1e0402087710ede0b64169805d00b60a3c4648895124624f4061815b03c2081c001895a8f870bfc1f1476f8f860b6416982cd0166029c02e805b009e007c2378895124624f41e08841018a081c464835912ca056c18c8425065e0cf40f9883d0ede24c23e1c2d905a61e8616b89668ee31e04020805f0ee21e843dac2df05c2257a3d0c05f0f3725ac16e89608ee301043c0805f0ee206f43b983c1119a030c02e8927114a007c3cd84d50a9e23f23cdc05b00be22641e088cd02b6030c0598481097a05ec1428a4112820a1c4ae477180820b7c0de8781078202cc053805f118a1dc411589388ee3017c02d889100ba247c002825112b11dbe01888648b77086c0f088e080831e0402f8059008216ec3f487e705b61f722ddc0590b761db63f782cf0fc516ee02c85b585aa0b443f0428f803a004c0a4810480831e0402f805b00b201043e9878b141e1f5a020c2cd014e01041ac422d85a21f22020c1bd0ee61e04452886706320f0416680b3014e017c02d8059009e007c11687e90f221e743d887e302b60104147846f1082109419787ed045607cc3b8833d0f9a1ed405e87a10af90a3e02c87b100ba1f04059828f0f9a07743b685bb044216d23b6c01d00261f0a116c867078202cc02f8059045a1eac3b6846f0ede1f24147c28f14811dbe02e805f00b224b43dd476d80b2017c3d5805d0f7602cc053801f084a0cbc11581f30ede1f243d081dd0b6908b616680b3014e017402d805905a21ee43c6879b0f521f940ca815b045a11bc4208427065e1f7c209822b0eda01f419e83f30f8e02f40e0c1dd038108b602c805b0f1a056c3d480b3014e007c434812f029609e413b822d03e21db43e380bd0f4200ec5294869803a004c0824867803e153a3dac05d00b2081c10287b48f4307e40fe87a090cb07e42be48638242218611d826e9083029c19483588f030e1c0de477d918a0b5c463477b877a252a3b9c77300be1df43bd88688efb016402f87730efa1dfc1de886b05be21923bfc2cd10251dce16680a70ee60b5c16c877f10e2) (ReplayFast.packedGroup 6 0x1c56061817488131194233871480572984204802b0595155e05d85568147028c4cc800f057d2ae6528859a956f185430581730be12ad607b8124956703640384ab185ae0b3c3f2484781ae01d226ac3a309a90cd621383348b031604423481780fe02040f84531870a0dca181c3030a620e42133c1eb04cd02b605688a9070e0eba3bac775102d02be05784308fb70e943ed4a47826605da51bc0830102282613a827093cf0e241b94245805600a4122486590ca29621b4c02906d22a7c1cd46a18d420e941d08722921f020c0428a0491f70e644c842478886091a46ec4ff09ed228e0b18a0e913f031c277485389922822425c275109521461198455039221ec1fb884f8a521362425ca53148d21260d8858e893b12741cd47af8f5e0b6447d43e9884e0fa2377c0d50315166e377859b0f651bbe37781e103be23c2377c8dd03c6243a367c46d02a1089655281e3044917a615283070bd20ada021c043146d11e623c86cf0ddd208621383f088f304dc377406b806e0a9418f89e7017601aa133c26704f611e240cc819026a04c44104819903204dc4514817902e201a423c80d109604cc429481f908e04cc427481790a204cc42446ef903e04c440b46cf826a227a364c6c90dde06bc36746c9836606c43644aa5806a2a92557c1a303a92ab63e1824a811700c40454aab81ce042212bc25702092aa6073811a83e309e40a841a5834a07c2553c19f07fe0752261c38d024d0896261822490f3057443c4aa583c6019a551c37507012a860188068953f05b40924a9d82de0442287c15b0a1e041a528c0d914a108560cf821503a52a6e15482ca94530b545144a99861a0e6a54bc21903b11546223855107350f7e1a282b3086616f41ef4a958716116a4d6c27704e2020c2ee842513592a4e0d181d6944b00cc07281310186046c512806895230cec1ba85ea94e703541e24a6b867a0a9c15f49bf806626fa4efc0c302ea277c0344a6585a625a2530c4091391296621383ee807702fc01d45c5884a1712134c07d04d1125e029849684ff057413f429381a60a4a4ccc053133113be16e803700d1138e27784e280e301140384a53852e292e10980da8b93084c2e44a4784ea0a6219ac07f010a0cd251bc0cd01312896257847c91c709e40c38154882f07ac0ff43218642105a40ec39d103920c61b28370841f083c0fb81fd1061083e41481f911c505ee0f1817a83eb083c0fa40c1807a030250dc02714b1283e0718108855f0abc1884875888e0fba132c2650c111f1601980688f4b1f143d2887511a528260d781e4940306bc4f249c581ea11323e2c9c50f89272610c81d4938b078c0ee87b6926b1f6449a89bd83c224723e2c90710ea1f1212bc0ed01de113211fc23f04ad1526111834514dd0ca6194846e899f06d42a484cf03fd26ae18b8332917f0d941b6401f935209dc2378429136206dc13b88bf107209b410b801f135526c6225836c93570d440bfc17f078926a61c381b6803f007c0f94993871626e22d5c38b0b55261e4e48a76907309dc08e826e8edb085c136435186a202da2bdc12104dd152e110897907660a322a4c9ab0ed9123e247834a8a27113c289857b1072157c2a5843503ee1062265c549099625c24c2c26108b925de29e8a7689ab0d1c26a4419879210624b3c1b312cd25be0d8860692cf210417f858e92cb08cc468c1b511a2163a4aec56f135614f44adc24708860f824acca090871255606a815492970f2c4a4c45503920fda158c2b1062d14c6298841686030c0412349458242292a49fc2ad059524f62278838927708642f244f188ee13c249bc2fd137924c6110821f0d6d24b610f84348ac708842b1492b844229ba476c2230d59238611084348abb14a42ae48d7879e0fb2464c3cf0899024e213801b01262262463c21f14dd168e10f81fe808301042d148c5805a09b245fc08104dd22ee1e58418914f18c41be8634912b02040418270805b0904121802c836f09dc0db88a9024222523bec3a30ef906de13b81b6914b0d244bc489b87460e7433b4899862e0cd244bc33501a60d720dbc991075e210c0b681b6912b26b410b8270912705b41d74891868e223e1d18582911b0e24445c41108b5207640e89769107060c14d487b835e091a0dbc0b51359066e0cd81b690e3109c3ef483f835e210225ac1b5107d12ce25984b5135611ac21f824a8d4726ac2e646a18d420e74351476f93561dbc125486f86020932436c363009a0dc2435c23b089921a611d8272838307043fd486185fe0932426c1730c712106119824685630abc158483f94d611aa270c4e1049520f613a8860907706cc53b483988c60f2441ac99307c120be0b9868e904b25ec1b6481d8a5a2992409c2330495204606e835c8fdb0f1c53047df881a1f7a3ccc4590f3113be277828c8fc30af41fa47db82e6135228bc3a70a2d1f4e05e8a5280db031c036456581aa01d2047c33f0ac900ee01d808e8183030450047d1818228da182c33906091f2e0b682ba8f6b00e443547ad8426261a2f6c0f10bd912660b484988f2309d4137478f82da03e23c6c16d14a91e2e10b80b68f031e043d681e111d91e060ee81df0f951df61a383b68edf03ec1b8476d86e203ec12645e7832e074a14fc1b307c1086e0b8821b053d16ee0d88a76842308440ec45a7832e))) (q (q (ReplayFast.packedGroup 6 0x260058767000600943f980df1016058c05c8051042a1ff4542847f04c9000602a800b0ece00040f181e1020e1fe40cb87fa8003000c05c800b0ece00943f9880302c6000441187fa800301540058767000200d43fc8197000602ac0e94001804a1fcc401816300161d9c02880030172275402a8803004a1fcc00180ab00f6000400487fd00ba1fe40cc810700ce11ec25f81250bce1fea092c2510395041e00180ab00161d9c0f081d30ff5019e00180b90016019c3b3405d80aa00943f9880300161d9c0f1805d0ff609442dc405d8bd60156401805500ba1fea051c3bf11f5017602e807b0ffa203c1ff81a680bb093c01287f302c6000c05c800b0ece01442488495096e129402e80250fe6058c00180b900161d9c0288475001a202c54080df0fee1ffc4e9828704fe1fd4092871480bb002c007876680ab093c01287f31006058c00180b900161d9c028882303c21ffc06f880b000f271c00180df101600943f980b900161d9c0038055020d000e051805d0ff6081c131800b0ece078401280031005042e51b8020814728bc3ff405d901e003402e400b901e002c403805985da089c00d807280170894405810b0fee07044048475001a002c03c87f50f960e643f7812c8017042c3fb80250fe6089440581a100b21ffc553800b101a0bd419d815b00a6125428180a30c1a07544cf87fb03ba1fe2051c225157a202a005c33b02b60b541ba819f0016028a0cfc2d5033d016642382251016042c3fb82ed100e070402c8808844b0bcc0b2419f82b60dd40cf41db86760b3c4ed41d5867601d403980ab100a006416782a303aa0fcc160400f9002093c12a87f3001e200a001c7f302c6000a04ec3d107dd017610c83ff0045009623a822e800b1fdc3b3800500ba1e9c3ff4005804a0034002806184262762012c025010a2024407833d0506201a02ec05d090500163fb87670ffe125c00680b7000a1fec0308803050e1d9c24b809d0142179c40787f907fe08940ed8ac2892f0864241c7fb000b0014401447586ce0dc2203c40708991016202844c84e70734139428385ce0b12030c7f702b6093c05c80a50ffe0864006806101c2200c28382870506203c27283ff08fe2a2c3d6400f82c6014c0d0826508f611fc27f84a1020e003c01588070676156c54283f30fc509960d089c4845f00340864059810a201c402821300b226243fb4059801a084c02c87670676068411783f311d108be19d8057034216243fe880300f6057410584ee839f030c034419f93320afa0b2c0d900e900360b2880b0342067c3fd816f02da1fcc40187f504a200343b389d300ab129c24089c4801b0594405800d06722024241880700aa20341758a2280ab067c3fd81651016200c0b787f304a205a43fb816d14fe06841da80550a1d0036401816510160684132800d08e9015605480b5050a0a1c11787fe801b067c3fd805502ca202c0d08a4102ae083424a84c104a2073c0068496948301e40b687f489df125423f84ee938f125423f89c589de20120d0c0c701960682132c3f30906201c13287671582120c164880684cb09940cf898f8ff608344014265900a0594405819f0ff601540ab803709de099423d81c90942124403c80070fea041c0b587f28907120c23a458b859e289a241c16510160cec0cf87fb02ae05a43fb80cb02da200c3fa8a7f041a09444e24165901e05943b382f3015201d20b2c80302ca11d60b787f282cb067c3fd8251016a120c0b287f7000a11d2241c19f0ff609441068157016a12a4273848303c21ffc52082850505120e0cf87fb02ae02d441180c508eb293c3ff4265833e1fec02a815713aa01e43fa816b0006200a131c0c9018a06863fb810b0ecd05960b38165131e1fca0cfc1a1015200640c9819e834302d413181d4833f200c3b38197154a067c3fe81a108ea1fdc0b287f504e6099223ac19f0ffa1d9c0cb8aa50ff200d40618067090611d42c589c6954b1fe40f189c7938e1ffa524c2ab06e1281e1728a22938f02a451749c580f2125a4c7c9d30fe91eb655287f88bd7085403d87fc8a0f08243ff80df140d065619c82a5060d042e40789c5100e1eb402f880d02160cec40582f31315042e402898f0ff62a9c52485eb157e141c3f989c70216093c50881950ff127161768564832b06540e581dd0f5b20043d687fe81e703cc4e2426387fe203a02cc05901ae02da092c263025e0492562c15d04121242542c07b04161252530ca8106760ce440385199012298454d41c18a3207043ff4519950a201406b80cb0672016c0c9880d002e28a428e8503152227e43f941c18382056c0ac87f30bda1fd20e0caa700ae01f419c80cb0926135c24885190382032c19c880d150a28a20e0c33900fa0bd44cf87f90382201c56283b100ea20140548ac7949a0c120e0c2c907e610040e04aa78406081410387fd154e1fea562c519157a0cec542834a958707dc3fe4ac185da203a55fc98f0ff6081c06a805f101a201450880750ff20bcc0ca81dd10162a4428389c7157e072a4c7c21907fe075400c898e957f0944401498993120a544004a49957e29243f94abf86ea20341df8a6913212af6167880495770e644cd4a6187fa203a001c0030fe51fbe13b81548fc7069c3fe47a18fde1e843f147ef859e0b4c3f7440988c610222d4c4790b51) (ReplayFast.packedGroup 6 0x85e1c3806d0bba09dc10b871f003e10a41798a82842f0e1c22f806d0bba09dc10b801f08520bcc130421787560e1c03682770bc6085c0bf89b10ed905fe1a8817e842f01b436e83a90e5a178c1c385dd005a10a4392842d0df60e7c0bf8451067e24aa0cec30d128901b6337806d033a1bc438e86d3036a1c3411a85df005a054c1ce83a30e361c5c1b18a63042e2344390419d8cde18c4138837b06e603ec311819d027509c6337806d0ca218c4227827104fa19a413f839d0b4a188c335822106c6133c53181eb042e19ca13fc02d02a606d4311427d805a0e8c1a3892b0c4509c636d8221036a06e411483eb11e1085e54c830d084a047e08f83d7042d01b633083ab09060e1c337812f0b5e0eb40dc82290b42112c31885b106e603ec2e98623033a08840da855f04e21e8c271827f12f209f403645b18d6a1b440d98223029a09fa2d7c9a50cde18c40dc82290c460fae11081b507d516861c3836c875b0e1c5414245848a07da041c17f07560eb2009c013010513ae00984ea83f7004c0fd40e1802603822a8c01313ad01860098060830b004c0c2452b80262092234c013118910d60098a4a86a3004c1a840db8026036a20dc01314b50eb600989d8816f004c05b430f802625ea179c41b14f505fe009817e803f0bcc00f4289878e114c4c3427185120534276425184f215aa09dc55f11c1048e20d8270805b0eb453483ad075203ec128802d02460134024852b013a171431184690275048e12883ad075200b421a80fb06c611a4121844d020a048c29583d11532188c09dc6610bf619bc334866d0c6202240da81730275090e1218104805b004c1d683a911520d8c21a84630242251408081030b721544226802d061e19ca2a8c8a90aa20f5e00983d689e31e6c27888e0875b1194335425184a2004c23284630e6210d451b843d109610ac12f86f90e5e1af438388510db1094621a8275072e0eb4295858d0856097c54981110b4209c41cc8a05082606e43ac87410e8e1d3412886c90d65168620d846e8b1b004c3d0452b88c619ca1ddc469077510d62338650837b1194295407f802601fc41240f381e60432059c2d31241029e1e587e0808309e44ee4013808206f421a80b3014e004c115858d0b2f061c0034013825e004a00ec78111b2242c0f187bc8027007400981050a611646211846e83bf077c4434435808206f454a80410fba16bc2c885a1081e16c411183c7086a157c2a1829f0b2d1f760de804111160e2c02047db84ee218a123c54309b6091c14f409b813601a23e6c3c709ba0f823d6c38908bd08b63e3822d0f991e9e0f187c084d7113c3f641a5889a09ac0d247a184ea22540fd408f811e1fc4532896c8f231124225893b0815085e21082170349023e0478ab10fd51bb611c82350dd90fae473845911dd0f56213886687a70f4c4e083ee872b0f540cb83ea855f0e54157428f82660a3a270c4110a310c0e1cf83cb0605089e22881b309c2089a0b1c79102be056c0b188a08f231e440ac816110fd1e4643c88728f170ef41aa408381061e2a3b5c0a906b91d9e13a826c899327e412e4205845224ca03dc07b040a1252259c4c903cd04ee22884b302751c561b381048d9b0db42238a588a470df41b0852288db11b419b45eb82da04a22f3c347087117361a487da851702ec501427b84f60a2a106c20d04162412283c1590a0d16e617981b686d30564512430986120da22dac2791105007e1ee801e8b5b0cf43b54195863606522c5c33b0b15160e06f8a0c8ab702ec55041a1828e0682178c2f1156514662118a308a27118c289450f8732224a275c04d09d5141e05e8a4689df057c555408b83f2022a272c217083e297202ec05d0f420b642da405d80ba139416f82db0fcd13964af82e10fb9017602e8960898b16b44a744c1876e24dc1c8417b82f610e21ddc3bb0a7211dc4bc44bf86922a3a1cbc44b072e1e4225bc389136912c61c389ae892f097c0334483870e043407480f506dd11d61e3894880bb01744b54445881a251a17fc1b511a9092e1f082ff049507be04483a712fe08020d4c1ef0351092e11a824a87f3218453b42f3884a1772156c17312b109fe26281e50386097204ec423013909960d9826388a225720cec1b5033905360da854309b6256a07cc155029a09dc07c422f82b605da113c3c708a611120ccc39d06fa160a005c3d1001a109c04e85c50332012c005420787fe2a5a0fdca53053107de15682c483ab03944df41cb82a201240a741c183d622ea0d0c0cf012f012404b419f836621ba023c04700e506762a184db0b9a0f82092c6ff0d621b342dd8700820f00a400d810481c302145434003800620dc41581f71065028615e83f880cf09e4533405d8f420b743f440558bda096201ac0df06b900960ce883e801f039c258400d861a28ca005c0950156034c4d181f28013034c04a400784f20a6a002c0451485000e001892f03f623c2001c1fd03f22392000c001131e00040508003014a002c3b3800d1006082428387ff1016003c00440018006000453080010016001c00180e1004a1fcc0058004800f000400388070006037c40583390a31001e01287f30006002c19d880b15020012000c0250fe6000c05c800b0ece0144401816300021ffc06f880b006a1fec1288006806b00043ff80551006)) (q (ReplayFast.packedGroup 6 0x1b5c215872b0e1e1aec20bc21f082d1d8e36b86bb081a1d8c38c86f7035e1c1441f84df09a2168c0f4821f079e10ac39584170e1e1d9c3c882c513820fb23b1c2851309105e0d78417143a280235ec6bd0f5e0b8416a87aa8e9b1e8c47582d911dd101610c8aaf080a0ffc12987908e37015c03e833d0929091612282c48493252c42782488c430ff416441e386720c6c2bb41e1806e01a444f80c31179077e10f82230c4102c60ef80b103c2077438d83750f0d07863d583750f0902c605881e303c222020efc74d06ea22140ef87888ec301d403980ab0f05180e333874d05a21f1a2fac6030be91d6603a822514e51d4603a80d914e51d3638d88ea8e8f08f4163474186d60bda39ac40d08b9182e30282210c151a9e1c489ae8cf319e43534213842607ee13c81fa8e670d8c436819a8e631d8c547471f88ee24b225aca8d1259065e0cb89c881f303e41b843db836624f212cc6f50c0a06cc30e423d820e2922013c027047a0962109c71f0862084c25a829c821b03cc1ed810c80ab08ec02a883c846309e4118455d88ce118c32f44e38aba138a36dc5c50db6268a004c04b00111cbe17e881c8abb157405347158be20e8430946f5836a25ba12dc44f04b51b461a786d08d470af43b043d991ba22ca0cec36d0e2a0dca08fc42506c606741868a63023e2a6212dc56f0d461bd2120c1b30362187211fc23f04b604b20d4c24107b206a203fc04900fd0a2622782888a471194291472d82ae0eba2f3c21f0bcd09be13b8a7a824708ec091826e8af702c438d87aa85e7111c2bd8370853321d41b6425b85e607c211fc18704f20a6209cc13914d1085e11f89f904b507c60c381f1042d1c9e1d18a6e8b2f1bc42cb4139820e04e2392c1a704d90be604782f900050fd602283f48e430fd42e945b18b6228b238fc0b508611c76487870c8e3702c43dd81dd0f911be613786f912f91c3621680b68e130844003470794ee29d423a45af870a16ba156c2230559177e53485de872b108c0eb820707290fd62c383f503251c0e4bb856e8d53006404a43e1857a0f8233cc349068a1aa2210c9a1084109664fc82588003206440f80008cdb19e433646fb88ca119c32b46f9816a07cc13643df87920f7a1fac35307890f861e383f514ea0f8237ac44f10691b4616582f68d6b1b4435a46f1878a037c1ac46dd85be1da2301c1c90c051b0e1a483450d851b6e048835c8cdb19a41a3866c8cf30d241a286788d831b043db46d986da0cd418746018ee61802369c7bb05a21ee2368c6d10f7e0b7c49046d185c20b6c3dc46c1922a0b5c48c46bf8d7e237c3d881e111dd1afe48687a711b51af63d8890105ae23f235ac7c112460b7449446af8d6a1f02059c0b30d5d1ad649182d3124d1ace05580b503151abe3df87b9059e1eea059c0b305ba0b5c48f40b381662492333c37b05be0b6449c81e311ed131626286670f261f52337c35500b91806300894c8ccf26cc3bd4213842610c2300c7d705a625422f1c79f0f321e722efc865084e20c444c804b012a034c18b89a68bbb18cc1cf8636824327cc10e81af024116c654d82f68b5f0dcc4da836d069a0d941e289c3135506ee02681ba8b4b06cc42045a180ea17642e989548aff0ecc484457b820604040c244e3869210ca267c84d0be5132e300882f0ccd022e05d808a86df032c1b744c1873a1302234c46313e9015612f8054833311940cc40c981922b121b7c33b1451054e23381528627225423440a788a6029a09cc313027107c60c388e301d607c2087c10f13da0d9c1b743d7884e0f5a25ac0ab031512760d786ba890702d41d74155809601340aa425d8862086412e43eb81e609721ebca7106d90bce00b80988533072c04c81f0846305f414c422b86ae15fc06f829c82730d8c24e412b81d604aa091c5ed04b9048609c82008107132c2dd406d83d61062001c06d00060e941d0866d075219aa006c1e9001901b6337802d0c1a099431840038bf601b40018a370242048c00385d1042610ac04181b6824726d40c3827e824301b4001827908de0e1c2dc819f000e084c214822b024602a409083ae833f060c0be899100260484504400380da067c1288003135e188c179823084fb060c0be8271885e02da001c06d033e0e1c001827103e2143c1998035000d09c6036819f0122000c13c827084631afc35786b50d8208d44684003846201b40cf810306d606fc31182790306270c4c580ad066610d407081fb085e11642c48002846301b413c8231029e1e3c1b8423180da0e1c0be83d706e1067e036827d033e0db4118878f03e10bce33786310c86259c339419f80da0e1c179837b04f203ec237802d085210ac0cf866f0cda113c448419f8e4a1bd435c8727078e067a118c2f304fa040c0368231000d09f6036818702fa09f442243d786c60eba13ec06d030e05c41bd827c85e701b413c837105e60eb63c7814e85e701b41b8836306e60e1c13fc17d075d09f6016866f0cda19a422784d484e328bc14d4217825a07c2036c06d042e09c438f86d304fa1c0c38e85b90e2e0e8c227802d096a1bc213ec277047620e42bd83ae84e301b410b85b90bba09dc21482f304e2113c318827f04fa19a213fc6db0e1206d411988d508561cd2138c21700da16e41aa802d0dba1ccc392822107460d1c49582290ea1) (ReplayFast.packedGroup 6 0x245400287b6819b033403489190cea0d1c33f40cd922601a448c80c3059a01dc48a82a3019a033c3db80370f9e227a067c03b0b0903364898077122a00ec1918325063620b40d08049012e22e40978141115e03340c987b6819b05643a4889f08f612b44fd888906ee06f455440c9913e0c6c15287ce818701a4336891880d301a401d835a80d301a40618915117e0a0c48e40c380d2246c48989b505a20ebc0ab816d02de22bc44480e706ea042425584e9070501a618c82f10f6e244c01b8069018624542e188b309fa12142ad89c31059030e172881080d3244c17887b7007622e4061806906b902e623e84f911660ad448a82a1058901a601b82cd05ca01a443e8914814b161c45c4091820a03bc1b6407b85de247203bc2e9123901ae01d819280b3285c4164053864a123c060403b837601ac48c80a51172056c489807b0f6e078401b847d091200ec0608058807701dc41680a511720244457813110aa012401d80ed00a60412048c913037601ac052807b0f6e078423d84f500a600ec48c80a901ee049c3e580c880ef244c0dd806b014a01ec3db81e108f613d402988b900762464054813300ee22bc48b80f7024e0e34182407b80a6029445c803b01520334416807b026604dc4578855156a0114121407b80d62464066882d1226030424684bd01ae241c05288b902b602e40ba40539226029445c815b037601ac48c80b9025e014c457807b01ae0334483882d0d9e00f419280c1136e123425e8911053a0a1c10485e102f21c5c2bc83b50676246c175891480f704bc48980a51172056c0dd806b12321edc01b87d100b3277c41680d10d76241a029c12f122600ec05288b902b6112422581bb00d6246405c80ab00a61edc02881e10fa211fc41680d10d72024448381a50bb6241448b833900f5014e09789130076029445c815b089201ac48c80b90152035c0668907105a00f419280c100b2123425e8911050e08240bc834101e6014c2be4077826e01da052c913014a02ac06d89070152106c41680d50f6e00ec22581bb00d6246405c8325019e22bc3e88557026a07f442a88d301da013427581bf05420f7450540cf815202ac20d882d00d6246419280a501b6241c06a87b7037601642ab40c9871a032202cc03b0892112c05581f900b10326182891680b30694482403b922600ec48d80590f6e032441680cf117201ac48c83b503761ae40f084850a3e078c48b82a91446065616583fd05f50326489828b014a02ac06488b901b6241c02c87b7037601ac48c855b0aae11ec0fe81f909ea234c4828a5d082a107c0ca891685170c640358919063a245c157841c8193244c02c87b70076246c01881bb039e121428f847d091201ac48c83b501520c9406081e30f6a0a2a03bc2bb10a9016603b891500b2247203bc03b1236244c06a88b9019a20b40dd806b12320c9401e836f0a3a13ec459403b8bda245436b882d089a244c02b806b12320cec192891101aa22e406b890700ee0324243803b12391bde0e682b6889b1b5c2f686f71229107620e844c8def20b43db806b123206ec489855b08fa13e4018832511651b5e2f689130d73033c45c80cd0f6e01ac48c89150676015c0dd80b9015600dc474806907e611ec23f84f50862244420a815d150a0654482841f122d17b648e82e903ed124e18d891280a7014c444428b90aa0aec48b41bb923a06ec0358919122a0b3c48940d982b6124a01dc03b133e234a035c0b901a6036441687b7006201ac03485c301be241c06c87b701a620b4035828b137a00c405c806903770b34310406b81b201ac2e182cd0117188448e406b81ba22e40ad8481097a037445c80d3105a037c48380b900d6215409b817480d711f424480d90f6e034c41680dd1172037c48380a900d60aec509808b03750aee0978133115e03ac15d44e58f9622ba230c557007607e40ddc8d309ca2412035c47d091203643db80d3105a037c48389170bda245423082e7126a244c18f8a5700d600ec0fc83dd11a606ec4824461922e17b423089148bdb11ec06c87b700a2034c416807701ba22e406f8907067a17b2230c6b90c42118235cc0d901ba22e4069882d01be0cfc05c80a506f6056c37b88550dae0b943828917122618841628403063e24d400d8003030a1ae2382c0dd1172056c50386d68def120425e847d09121d243a581370f6a223c0bb46d7922a120425e80d90f6e014406e88b901a620b406f890701721b5c19e8917077a143c48888af050e28fa36bc47b00ee17b20bac1750d770a1c48845ed819224420adc15902b606c645785ed1111020e10f81b1010508de22c8940832305a40c8421d835e08742af8569099a136c279820110f609344f982370eed1a9606189ce893b0ffc0cb40b181621afa188c399062109ce1c5834d05f5006600c8a3a830b06141f441fb84f228820a6c25f03f5048e37b82730e321274382814d0d4a048c38746a58d761b5c269ca010e3e137a091c2750245127636b814d0e521aec205c21f0392214c41f42738d7609cc0f48451005a1b5c24e84b511c2157c2b484cd09b613cc41f89e502421c14387826f0d4909ce36b849d12e6134c2b488e0824708ec3928122839b0f74001414d839a000a09dc14d0275073620686f70ec60f3c215872b047607dc464840b039a09cc137878c8e57)))) (q (q (q (ReplayFast.packedGroup 6 0x2472021c07b1226004448b8037122a0cf448c80cb0636247417a87b7113e23a423d847f07e613d4182838d0e5a02e201bc077011500460028855010e014445c8011105a04dc0388a07002220b402888b9000a215409b8071122600fc0438069063229443db85c301990046008891500a222e4043800510aa288c01b82cd05d62a6c45787b706d20e34215899a8023014445c80110656246418c800510aa244c3a4874b008622bc03c80e502b204c4033806b0076080c488820d083e1aa40f9406b800a215402888b9008622bc098815901ca01e4008832b12320c6448987490e96053c13b80671222083420f898080cf0b3c19d82a300ae032c01f8491092a11cc4e7849b09ee140c1d980fd056e076c0d68702808700441968043028a11ba021c03b01290046035891900a222e4043800510aa01bc0088915133a288c2ed838d05d622bc1b487b68023004402187b6802301ac48c833b12260a8c02b806f00a222e4065800510aa00fc17e87490e96227c474847b09fe12b42c5845300ce0ec41d9850f115e01e40728159026215d408d8a1f002225d41b08235079a14ba033c06b1232244c44f8481097a0cec02b80511172032c042800510aa00ec03380b70406027c04b88ae813f01e40ac81310d4901be48982cd059e288c48a406b80d2021a028c087007601bc4168051065601aa028c0871232014448a8077144501661c6831680a3244c02c87b7113e11fc06380510146222404f8167115e01e405281611221029619d80850076125410180b681470cec043891300b21edc44f847f018e014401d83bf0a1e0384457820300f2057c24a405980b201be043800510aa028c457813500e2294403782cd1446170a037c005010e215405188af026a01c452887b7122600fc066831900dd028e0518086813f03c4522409987820d6a04ac7cb002e025204bc31100360262043c00506e501c648c800510aa00e448980c10916127c07f800510aa038c07281b080df001442a88af026a1edc05d803b12261f440ea8919123601ae1e1835a80d300ec1de835a80cf001442a816f02d205b444488b9115e04c4117405385d601d201ec89f13a2078a01bca9b08562aea007c2e712390016002805308062452002c913001e246c01d8005059a0b7c0614005800a019c457803d006e1edc0228104806f22e4489800500d20ec401b8481097a141c50a882c807b244c002806900760f0448c80970b0e1edc01e89e31059019e00780050f1a0db201bc037039d014e489800f1236001403483b105a20db4077805311120dd4551852509fe128453584ef09ca245a029c00f06da03bc4fc403d801e246c170855b090a147c24084bd08fa122405d800500d20ec41a58339122e1f2c0428461115e241c28384351171003e4898069001e0ef448c400f807a014c01d85850f6e003c19c80d680a700ec2c287b7122a014c48c833b001e244a029c3bd00d100f61c28068801f001403483b1012e227c4e88576800b01a41d8812f000a20b40248147028222e445781591226003c48c80cb02ee12ec23f889f00d61eda007c005105a052c007832f08dd003e002882d009200ec04c40059226001405d80bd014a1eda002c12f00d20ec401d800f123627ec444803d05e200140388919122a0b3419d8052807b00f409783b100761edc3e88919078622e411784bb097211fc244855b011a170c48e831913d5003e01d800f1112019c03788af00d20ec416f855b090212f428389f71171019e007888901d204bc01d816b0286019c48a82d1010e0c6418f89170aa20e64096831503da29ec4e64087807a00ec066806f80de1eda033c13d117200f409780690762021c18c8066810f04f445c803d025e01a41d8808700cf023424684bd02b605da007c03d025e01a41d8800f06ea2454033813d117208bc25c8489011a0c64043c31f0bb6245a033c03d010e04bc03483b1115e057c073806706320234243848d095a12f408d822f071a22e40a483c10ad6266c1994067915e039c0af806900ce00f409783b10e921d2c04f808d0916121c24684a5095a12f44e9811b023208bc1c6899d122e198c1c7827a813f0c7c48b83a91339003e0348067007a04bc0678505091a027c046891506320c7c48b899d071a176c457815f001d033e09780690762129c25e84ef045e22bc09e88b8813f0a8c168803d07622a4416182bf14d624641f9809f122e0f0445c87d30b06241c0fc8589120903362ad80bb1469025e01d8319064a025c41640c380e21eda05cc2a70e360c1c1018415086101a606d87b700d2246405c891b019e033448a8913136a030c44f84850a3e078c06b40db819e00ec03840cd8172246c034891905aa033c0668122819f02e448d806912320b3448e8913136a03b448a80cd019e036c41640ed85da1edc44f84850a3e030c0f1891707fa2a6a06dc0b9136a244c48e82cd123601a448c80db122a0bb43db889f0902149c061838081b7244c16680b9123601a448c82b90b160bdc282852707020ed445c8169028e1bba067c58b007a0c941ec40cd86ea27ec44440c3876a264445c40b980d2246401d89130172033418c80c30b0a1eda061c0cf006e227c23e84f9116601dc48a40b981720c6406140b980d2246448980cf007601c43db80370172227a06bca23122d033e01d82cf05ba) (ReplayFast.packedGroup 6 0x22fc1b9836707560134082814b02fe10b444c403d8c6a00cc318803b0c76109c31c8349114e138c21c863f0abe159c01e852d0a7600fc31b40338066018e01d863a806700cc44689a500c618c41aa866d0c6a0b2453c863c80c72234035403784c22a5c0e48036806718cc0198063082218c41a2840d0c7a181c31a8453014215142b08437043e1872031c40d0c7a181c0e181c90c56018c12f821680c7103420886310c5e01e42b08545013a18f431f80a70c6900ce31984110c620d14206863d0c0e06ac1f2806f0c5e00cc03c855f0ac215a429684c709e607944b881e70386071c0e2862b00ca018c038862d121227a40ae873308ce18cc2ca86370bba2a3c21d83910726045c134407190d608ec3b880f5099101be1f38a5f0c0e103431e84110c62011c037862b03920f9c0cb8071070e0d5416480b280e318b431886b506aa260c1d485f30c6e17ac08a879511620b7c45a406f935e097c164878b098901ae20689a50c6221c41e7840d06aa0fb4023808f13820b12034c40d08b500ee2cc806900d601f4040803b070e01c41d5842d02fd00ee1c3862f007600cc037403b88ca00ea037c44f08d629bc279833f051a05c41e2406b8c7201bc54186390c5e0dec035812f00ee0e24319866d0c621df415983a30a6a14dc29c85430a1a142c23b83e3064e0b8c452817a80d7113c03586390be618bc267837b069217341dd861c80ef0204215863d0c7201bc317844f0ad601dc31682770be6133c0c68a8306f60e2431887470c6a173415e874480ef0204215863d0c7201bc315862f08ce08e454183c7089e16641bd83890c6218d429185cd00ed020631f862f0c3a088426e88490c0d00f62e2836314d200f454c407d80fa18f431989930c620ea431b85dd08ca113c31785490c0d01f6227861d075218dc2ee86f508ca1c0a03cc345006610e2034c60700f218f4034825f0c5611d42a685430b761872034c0690f5a18c203cc069137618c2034c3dd0b3201e431e860700d218cc30e821f00f618e41a484390abe150c424842b0c7d01ee217838700a60f141d5835080f30f7431a845300220f82038c5f3074200ea037c599076201bc31f807107460e941ce863300ef17cc08f863680e30ec4317844f0c3a158c30e862f0442119423386370c5a1f6c0c684cf04521d0a037c41500de18e431683c9089e01dc3178071083211a42ac855309e6157c2a5861c80ef18b42cc814d0be60e94234807183d61872037c6390c7e118c22783dd036e17cc1d2856f0a7a00442c7406980de181c31d80550c56004403482b30c6226ec383863c80df181c037862b0c76187400880710c6226ec31e821f039216fc53b4071802218740dc806f0b320b340388639070e26943ac84130756087c2178053048a02dc3a680df078901c631d82b30c5a119c1d1899480df0c6412f86a7096208ac3188639037200441a188f280d70e24318406980d218f44dd842b0c620f7c31f406988ea29d443b4067809a024202bc1d9034e21a2008c2590021014e0c4818104e101261f4833505e5010e0a881cb14f900fe1b084c0807b01240758141020900ee1d486368073072400240338446181a014c0470139009622880248027114425a40118c5218ec0d78616801f10fc43d4005922600dc166800510aa00a43db80330026004448b80c9001e246201bc03d0072246448980290f6e00dc45c803b05be27fc48d403d8072246400982c50036001442a80290f6e00dc45c803d0f8a156c062882d0086241a01ec011122e00f448982a5000a215401487b7006611f427c86f6807b00e448c803b13e100e6008891712260a9401487b7018e0b7418d81cd141500a604380130076014a009c0371172004c0b382170221004e48a8037117200ec444803f00260dd448d8533025e285c4168a5100e1004e48a8011122e222401e806700ae128c26b85ad071a12a42738489095e29ac01b88b9007605a40098905007201a4488806b115e049c2f58017005209d4189406b84160a140af8280807304bc01c806b115d00e609780371172001442a8081027e10d44168907007202fc046406b806e22e40b4803b00262414002885501c628ac4884069806e22e40b4803b031e12641df891905aa246a02bc889000a015c42a4067800a215428284a700af228c488403f800a21543db8033007a22240088917122a0a9c19e80371172244c2e1803f06ea246c1df8057123228641c685ad0a2213ec15b83dd123a0bbc0014057806e22e40b48011122e227c23d84f5158d00f601b88b900760c6401e8099123100fe01f8a270a0a142425384850136283a028c3c106ad010e53e8292807b00442498916806f021c01b8043007a015c02880690d81015e021803b13f901460028855026e01c201ec03b00a2010c01e835c80a3004448b8037122a0cf41538043122600f402880670582015c03e891901960c6c06c83f3000a215401f8011122e080c218841500060f742f4403d9226010c0088917006e245419e800510aa0ec41de891901960c6c01e834b0f6e146c24487b500d3176441640678086004448b8037122a0a9c19e85010a06147402883b1077a2464065831b0695014627c800510aa00fc00889170076014448c835706321bda028c4f906361bda021c0431226004448b83b1077a246401e87b705ea)) (q (ReplayFast.packedGroup 6 0x89c1e58696810706bc0d986c90dd209243734045911a0dcc4dd88bf008a1b4404140b38c920fe432540838372019c4d7801903ae27b400f8a2f059602c203cc58506e501b60fa800680cf007c1b9806d0106116c2068573081e174c08380fb0066048c4d78067013e1914340823300f20b4c16f82c511f9019e041845b00661034033409f8f621ea416882c50f55020e4d78083111a027a022c0450339020e01986450d06020c34040a787ce104a052c00d0bea000436e8580813f0b244d786450d0607243bf8a97024601c42e9816510b2216c16d885680ef174c1b9406d88b601dc036840f0d0501de22d89af00ee09444c18427013d019e0d98066813f00cc32286250d0225943424077824601b44d78683081a00cc322867500ee1a02036c06d135e19142058624812f22540104083839211541e3829f0a8214a41fb406d88b626bc1f98a97135e1bac0e483f300da104437e89af0dd6020c365406d84f2048c2d082c900e100e6036803880e31abc36982df05b2247a036c211052d01ae11e82c480cf06bc36f401d8d7e15ec058837f0a4a13fc535801c80af166c00f403d83921c2a01dc1dd0f5100b6218889d015602340c54029927208b2005c067005200340058659075200cc01d8653007a00b432d403b8cae1bec1cf809e8053002c32c83a90cae02844c9838b0cb6197432a83610052025c32940298b5e15ac1b9834d07ea16c2005c0670016157402b85f7074a12fc006888d0cb6007c005865f00ae17dc1d2806c8017002c22d83890016015c2fb83a5001a146432d844f00d612fc32986fb08560c2416286550d461972005c00b00e2196c21183d100ae00ea005c0290ca601c432d8411001a0d2402b837b0016195c04e86550e5e171a014c0710cb61044006834907620c641aa802908b21d5c053402980e2196c20880290149029e02b85f700e2196c208800d07620c641aa8349081a19741d284bf0caa0b2415e875a814b0ec4038865b08220c641aa800d0692007c206865d00ae17dc22f82ad0c9e097c320820703921ad2038c071003e103c32e80a5096e1bea052c44f00ae17dc1d282410e0501c622780570bee0e9400684bf001a10ac32a82c90cba0df415e875f08b21d52035c00d089e015c2fb806b0c3d01b61ed803280af1954038800d069201b432e82bd0592015c32f806707620294329835507461d7425f40a5801a0d241d881990db6195a038c06d0cba015c32f80710ca60944270864f0cb6187c0198221012706d43e6407180da1974446865b003e187c2dd85bd0bcd01b602b842b0cbd015e03680570cb901b6036865b081a118c1d8888d001a0d24024865306aa0e8c398406d8c3e00dc2a1855f00da26ec006406d869210e410f801e80af015c32b839d00e201b432d407180ae195c32a8361082a167c2718303001a194c20888210126286c0c2405780ae1952036c5130c3d015e02b888d09c6003202bc61f0cb6114c01981b506c6173c1f0800c806f212400f402d84b200341c389a506e622fc3ac80fb058a017440d833f0abe10ca006c06d0ce600b401b803308a2029432180550ca208d4311800307a2108c00f846f035e21ec10f827902a6137c2fd84d103de0e842d18669001a19aa01bc05700da19cc2158671049e00dc00f4057806601b433986430c46029c00183d10856007c02b84d30ca1015e13b842d10d601c43c68056814f01b43398591000501b60368643014b007c311892d0abe136c41f803280db007c311821f005a24b42af84cd09b6154c001806d0ce21034222866104521d4c2b18033035e21ec10e820108860c82036c623003e24b42b484f30abe154c266802d038222ec32881e900aa08ec330826d006609dc22885fb0242158a00fc0a3003e183c1d1839f0c2a0ea4309401f814600cc04d861700da0ea438a801f0c0a00443048235060223441e3861b08561862036c0a30066026c30b85930c2a0e941ce85f10c2616e41b186090c0a004408f82350c361dbc2aa806c814700cc04d8617014610fc231861b0856181417f8618814700cc04d86170022098a04dc08b013602861c5888a813700cc228808b0752184c04d860f073e1194306809f868a2a3a04dc08b007b0e1c366836d06e616dc4fd803d13c21dc41304099882216ac4108a1104e5022e308888d0c1a18541a4803308a206643098733011622343068615069200cc22881990c261ccc30c84e3013a186a04bc39f08ca113c1358571037a11dc18d8432806300c4066405181ba014204ac44b0df102460228720811b061c0cf408b881a235a044c40d1349021e1a38726810b09e42da829b02d209c2040c1df0c1501f625989e480f306cc5564077856606cc3e185a480df233c46582d30f3d01ae04483a7068a0acc28b8327087a145429e85ca80cf114401940658df600cc032867f0d0e196434886ed06c20a22032c6fb1136096a01fc68f0cb619ec1d18152807b0f5c366842703f60f9401dc3730bae0242019c033007a00ec31d81fb007e0dec366806380ce0dca01fc03d006600ec31d861d0c0e087c21387df0c7a18d44468631057a0b2452f862d08ce07ec2f9803f0c720e941a484bf0eb600d43a7403f870e16dc51c8940807b00f44468062807b00ec31d8033084e1f7c31e8a210c5e16643038223007a0e1c1d4829906da) (ReplayFast.packedGroup 6 0xe240ca8740801f00fc3328077002a007c010803700861a1c1d18063001a0d0c01986470632003c1aa84590eca0094313400f801e09e401080390e6a1a2a01bc015070e00da020c4c5001900de00780370b7219da01bc677001e07ec12880370dfe1c44362873f082e1b8a010c063001a003c033827900aa097c118802107e601dc510804106aa168416484c4808309e4510804100da07c2010c00f00ce251c12f801506f6015413c80771442103439b87010e2611442338021092e1cea03bc0370d1101b6068823e80cf199401fc03f006501460d98050807f0a143138037007e191c541822100ce1a34215868b0816007a033c627001e105413389a9001500fe01f809b0d8900fe03f8067035e08840078687114a157c26684db03fe28040f4826f0015004e1a2800c801f01fc01f8077001e1aac370808709e1003e03b800f074a17f2007c07b001e05cc0338349007e0ee429f84f300da0a32007c4db0d3e1a6c34e800f002501ee03383490a6a157c03d817312f21a7203dc06706920ee203bc067007e1c8c35083490d6e01dc2af806d086d01de01f86f308a2136c36a800f118d00fe01f805784be085c042807a807f00541c38687002a00fc006837b006617f432383a501460d241db853509b620fc31340518446091c13284ed0abe15fc21c403987e600e2016ca3d07a9000e00a83890006005402a858d077e0a540b48057075e02341cb86b300d6179413a801508de163422c802d102a10a2001c01507121594001801500ee0efc02b80af0425000e0018015077e01dc0b4829504be116454b80510b36026a028c733075d000e03b8015007e0b2402880030aca020c047408b8d861832042c3ff128d01de00a816900ae022c1388435010a01da045c0ad002901de1df8139132d015e215808b002a05a403b8055146e163454b84350e1a116406a805680ef022c04986a700ed024e0b48015011616cc54b84350e1a0354049845900af06e402b4093802a022c2e0845c8117025c270890f086a108c1e8809308de0a4403d8991072a1ccc3d2808a812f06040c4871c8043008426a4095809a066a049c04707dd024612a86008113288420940878cca05cc343408388b2131203fc0370d1202240218067059a0b242db86650cfa1a2c15e822900ce184c11182cd00fe0dec3a889390f9101fe11b894280f7097c01340378066189c01b813b0cc900de00a83870d0e00dc10f8612806f019c1a481b50872157c2a1803714ee1a34215868a80f30ffc10b4077928e10ac2094027804e272410b4067801a018e44683891376005403186f30d62088c033406387120054031806d926223b436a406387120054332888d1376018c372813b0e79018e26e888d1376018c41d868880c7018c356406789ba0492031c6c501261b1a025c04b00c5019613c80b5023a22740a78151135a2a22031c32b14d9014e1d4831480870e1c00a403f87120052017c3ff1391008610d8086802b00844da801504fe00ba00ac04308b6008400a803f13720d5403b8052807f00bc1b9810304f2210c295804301f626d403189af004200543848067035200440198065007d019e0178021036e018c017836d06e6040c13c88430a5626bc384806d0bdd010e010836d111a005403b836500860032031c1b9005e116c1f3898280a7000c1fe805c808701a4163866e805f00841b68363132e28bc010836d06c6120c4d7802f03a600641b9402f80420db41b1899706ca0d9c03d8067115626bc54e801f00f202c2010c45f004201dc03389af021e007c0178295052211bc021806905922a5c05880a71349010e4d7802108be00bc22d8291012e014c209402f878a008400a83590156019c4d7810f00ee00bc03586f1003e010c03481d900c602c203dc9cb06e5010e010801500ce26bc0878077005e01ac378801f037202c4103845a805f061c01080150b2d008644681b900f600bc0108067135e2a744c9801f00fe010c058407f935e0dcc384801903ad01ee0108045878a08944d2404380420f141a98a2e805f00bc155859c804322341b9818708be0a544d78067153a264c00f8091020e00642b981d7005e02c200ac03308be008400a85ab052215ac2d740158042010c022819d002a116c03d8412808700840c3856d04f2044c4c1804302da17241a8404580421b340dc8a1b084e260c22f89cb135e109c52f8099008e01a416485a7003e28841488a9f078a002400680a500e100be4dc82ca8043020c1b9801900421b6402686cc8043020c1b98573008a004445f8077135e27b400c802f136a0082017c01f00ce117c4d782950d66074c16280b08043117c006801900ce26bc4f68077117e007c1428095004204ac1b6830f00fe027c01782c50d7a00d4058874d0cce085445b88ad1052083c0b1828e816702ac1ae4095803209d42b5809506d9020e1b9806704f228841288045003e020c059800306fa1a3c4b386928167020c07d85b900ce09e45108251008a01dc00f81b90006004422b87b11026137c26c800b0a8e02cc31484170d2d02ce290824b07c611041698378810703ec13c8a2104a2007c4d786c9049a137c2a386490b1e1932022c01f00ce26bc44689bb06e60db44da80fb06be011412885b90812020c059845108ae08cc40984df09b2151c23880b70d2a163c34c40b78466))) (q (q (ReplayFast.packedGroup 5 0x43ba80650ed1003620981b9002223d2001c0150712003402d80150712003c010800d00de116400180430b1a0b2402b8413008201a454b8077084e20443b5800506e2177c4328053003e111c210804b08f217d2007c00d00de005422c80030712010c0838019058e272402080350a9e01b2006c0150712003c2e98a51009e011c1b8844707da004447c8903001a23fa007c043002a0e240018947001e09d4018806b06aa00b40dc8011007d012644b8354801f000c00a8389001e01ac003400f802a0e240218811002a0e24021800f006a227201fc07b0f65003e00a8947071200c400a83890006010c3b58355065229340118021001e03ac0384003802a0e24021827900fa251c2d08003007e1dac018c245000f00c40038968806301743f2800d0fd5001e4b680650fe1000e0018817006201840034031809200541c482790b4201f44a3804300620be4122842b036d01264c18817002a01f413c804308460bcc1f681b702aa066c1b583ac800700541c4827900fe168403e89470086060c085827d00060b241ae804905f1017602e806312c501fe22e807d84f200541c4804300de01f4044835480fb00541c482790b42116403782c9008101ee47f806511f1019e4a98935006a019a03bc88d06a901c654f800e80df103c00a804308b201bc01a898b053901be207801508b2016c1fe804080db1e9400f405b802a11642b2805b0539019e03387d880d321743bc806510bd019e0318956801b0b3c006406585a60032031c2d70019017616e800c80ab0d240064053871a04a2007c39b001d0116186800e807f05f4032402d884e00b41f8403b815203e201bc8c308b22332014c06f0019008e1b1800e804329a4007401d870e116c00e8621003a26e44d8893e803b007c00a822908be09841d5803b0052116c1d880390042003420889b9069a0d4c0118037085a0434029801c806f00341a983ab076217542a8801c804727240e880228043117c00a826108b60b34010809104a600dc209809d04b900ee02285650b0e14c2014c1b9005200ec01c8a11078900a622d898d002a06e411480a1001a270403482c7010200a201dc06901420b2201cc05d05ee003201bc3fb07fe0faa018c00d08260b24047402180e21afc2bd86030cce0b4401d400b8712005454183891372002c2e783670896279c00c89c90991002e44680210d4e0d341a782cd13ce173c0dc812f04520c642dc8191006e052c019801f00160044040807d0062209a01bc46f065e1e3c3674021896e0082012c42707a5008601085cf0712112c1588333142e26e449f82f68043109419b8a17084a0cc418589e70b9e) (ReplayFast.packedGroup 4 0xd5400c8003152e0012000c5b700021174006804b004a0024163804080131dac1ae8049015610c452680448007004c0298055007a1ce2000c00308be285c000845d00be00ec3cb400388be0e242e940018b6e006c000845f0b6e00dc1c4800301560764164800900a2010400a8035007e1e9449a804d07ca095a004c45f0002000c05581d9000a0e2416480a90b6e00dc00f80570bea019c209886506e201a4020800914aa11e2001c0010b6e117c1c480311062000a018c45f0712041c001c2c7008d00062db80030e6a006c00087350372007c51787a48003006c028801f08be0e2441882c5006602a401b8021008200541b8846501a6010c52a8001006217fa028c01b08be00dc1c481070ae60b140208015006a1e9401f401b88be00dc1c485d90ba601d40398a51001e02a400b801b0032130c2d48051066611b42b580588007117c1c487610005011e1ae80408007117c2db838900ae21c40018401008200d4008c1b90022011c473405788be0e241aa866d0031014e04583550031014602a867880630144018404f84a6101a025c4270825000e0018984808f000c04040438006132a01fc003156d00de001818c8063000c2fc402d80060982014c003045100660018081040900561bd802908b200dc2f180651181003e2e980208003)) (q (ReplayFast.packedGroup 2 0x400480208003000400e80b3006a007c22c836b000e025455c400780022abc027800680070004006801f08b2000c16281f704a62704014859a801b003c03a80a9001300745264007880a0002002c02d0001000e000803908b2001a000c45d000201e4013400180021cd401480108003117c1c485b70002) (q (ReplayFast.packedGroup 1 0x2600080170339001e000845b003a00bc10c83ff093a068c218802b0006008c04e80090ba202a44f7874100160d6a001c37300030e2400e80030ed6) (ReplayFast.packedGroup 0 0x140018009020200041b6800700150026000800700120db4005c44b0991))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16605 : (runProg 6 (evenMask 217) (s16605,get4 s16605 0) p16605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h95 h98 h106 h107 h110 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s16605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6891 u28 28),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1102 u30 30) u54 54),Z2649,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z7202,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1577 u63 63),Z3355,(R (R (R Z4870 u12 12) u76 76) u107 107)⟩,⟨⟨(R u106 Z473 106),Z7557,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1876,Z3644,(R Z5392 u90 90)⟩,⟨Z794,(R (R Z2264 u12 12) u42 42),Z3876,Z6744⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6938 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 Z1197 56),(R Z2770 u125 125),(R (R (R Z4771 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z316 7),(R Z7298 u95 95),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1659,Z3422,Z4983⟩,⟨⟨Z635,(R Z7607 u98 98),Z635,Z635⟩,Z1933,Z3716,Z5594⟩,⟨(R u65 Z851 65),(R u62 Z2358 62),(R (R Z3998 u12 12) u76 76),Z6794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1279 121),(R u57 Z2945 57),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),(R (R Z7445 u28 28) u98 98),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1788,Z3501,(R Z5134 u84 84)⟩,⟨⟨Z683,Z7714,Z683,Z683⟩,(R u56 Z2038 56),Z3775,(R Z6227 u52 52)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u111 Z2489 111),(R (R Z4192 u86 86) u90 90),Z6814⟩⟩,⟨⟨⟨Z141,(R Z7132 u28 28),Z141,Z141⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u124 (R (R Z3121 u122 122) u123 123) 124),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨Z386,Z7506,Z386,Z386⟩,Z1836,Z3570,(R Z5285 u86 86)⟩,⟨⟨(R u7 Z719 7),(R Z7799 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2095 57),Z3828,(R Z6647 u52 52)⟩,⟨Z976,(R (R Z2582 u52 52) u54 54),Z4425,(R Z6858 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6895,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1137 7),(R u119 Z2658 119),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨Z267,(R Z7217 u28 28),Z267,Z267⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3373,(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),Z7581,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1902,Z3651,Z5447⟩,⟨Z804,(R u124 (R u106 Z2282 106) 124),Z3881,Z6753⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z2821 u86 86) u120 120),(R (R (R Z4778 u12 12) u76 76) u86 86)⟩,⟨⟨(R u71 Z320 71),Z7308,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1698 65),Z3428,Z5005⟩,⟨⟨Z649,Z7623,Z649,Z649⟩,Z1953,Z3732,(R Z5675 u107 107)⟩,⟨Z859,(R u127 (R u111 Z2430 111) 127),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z6798 u98 98)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7061,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1311 u28 28) u30 30),(R u121 Z2962 121),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z7464 u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1816 u103 103) u107 107),Z3512,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨Z690,(R (R Z7741 u28 28) u98 98),Z690,Z690⟩,(R u56 Z2047 56),Z3783,(R Z6409 u28 28)⟩,⟨Z926,(R u57 Z2512 57),(R Z4256 u90 90),Z6832⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7153,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1470 u30 30),(R u62 Z3182 62),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z7513 u95 95),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1852,Z3613,(R Z5299 u86 86)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z7810 u52 52) u98 98),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,(R u121 Z2126 121),Z3832,Z6715⟩,⟨Z1023,(R (R Z2607 u98 98) u122 122),Z4624,Z6865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6910,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1161 71),(R u124 Z2706 124),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107)⟩,⟨⟨Z288,(R Z7265 u98 98),Z288,Z288⟩,Z1644,Z3382,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z7588 u28 28) u95 95),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R Z1919 u103 103),Z3665,Z5560⟩,⟨(R Z809 u76 76),(R Z2316 u47 47),(R (R (R Z3978 u12 12) u76 76) u84 84),Z6760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6978,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R u119 (R Z2874 u103 103) 119) u120 120),(R (R (R Z4787 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z327 71),(R Z7324 u98 98),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1704 65),Z3445,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z653,(R Z7663 u98 98),Z653,Z653⟩,(R (R Z1971 u98 98) u110 110),Z3738,Z5683⟩,⟨Z877,Z2454,(R (R Z4030 u12 12) u76 76),Z6802⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1358,(R u62 (R u57 Z2972 57) 62),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),Z7489,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1820,Z3531,(R Z5223 u86 86)⟩,⟨⟨(R Z702 u110 110),(R Z7750 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,Z2071,Z3801,Z6513⟩,⟨Z954,(R u121 Z2538 121),(R Z4292 u90 90),(R (R Z6840 u28 28) u98 98)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7168 u52 52),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1497 u95 95) u125 125),Z3317,(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z7520 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1862,Z3617,(R Z5340 u90 90)⟩,⟨Z758,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z3841,Z6727⟩,⟨(R Z1070 u86 86),(R (R Z2612 u98 98) u122 122),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z6876 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6924 u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u119 (R u71 Z1174 71) 119),(R (R Z2741 u54 54) u55 55),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z296 u86 86),Z7274,(R Z296 u86 86),(R Z296 u86 86)⟩,(R (R Z1655 u95 95) u128 128),Z3388,(R (R Z4894 u12 12) u76 76)⟩,⟨⟨Z620,(R Z7592 u28 28),Z620,Z620⟩,Z1924,Z3689,(R Z5589 u107 107)⟩,⟨(R u65 Z843 65),(R u111 Z2336 111),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7002 u95 95),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1248 57),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R (R Z4792 u12 12) u76 76) u90 90)⟩,⟨⟨Z334,(R Z7413 u28 28),Z334,Z334⟩,Z1765,Z3470,(R Z5127 u84 84)⟩,⟨⟨Z667,(R Z7705 u98 98),Z667,Z667⟩,(R u7 Z1981 7),Z3761,Z5733⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z2478 u47 47) u64 64),(R Z4131 u84 84),(R Z6810 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1390 u95 95) u123 123),(R u124 Z3117 124),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u71 Z367 71),Z7495,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1827,Z3563,(R Z5250 u86 86)⟩,⟨⟨(R u7 Z707 7),(R (R Z7769 u95 95) u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z2079 u103 103) u120 120),Z3809,(R (R Z6595 u52 52) u95 95)⟩,⟨(R Z968 u84 84),(R u121 Z2551 121),Z4344,(R (R Z6846 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7179 u95 95),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1542 126),Z3341,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),(R (R Z7544 u52 52) u98 98),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1867 u98 98),Z3633,(R Z5355 u90 90)⟩,⟨Z782,(R Z2210 u47 47),Z3868,(R Z6738 u28 28)⟩,⟨Z1079,(R (R Z2638 u52 52) u55 55),(R (R Z4738 u12 12) u76 76),Z6887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6892 u95 95),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u119 Z2651 119),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z7203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1578 u63 63),Z3357,(R (R (R Z4871 u12 12) u76 76) u107 107)⟩,⟨⟨(R u106 Z484 106),(R Z7559 u52 52),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1879,Z3645,Z5431⟩,⟨Z798,(R (R (R Z2266 u12 12) u42 42) u60 60),Z3877,Z6748⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1200 56),(R u126 Z2803 126),(R (R (R Z4772 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z317 7),(R Z7299 u98 98),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u1 Z1663 1),Z3424,Z4984⟩,⟨⟨Z644,(R Z7608 u98 98),Z644,Z644⟩,Z1935,Z3722,Z5625⟩,⟨(R u65 Z853 65),(R u62 Z2362 62),(R (R Z4002 u12 12) u76 76),Z6795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7055,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1280 121),(R u57 Z2946 57),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u7 Z339 7),(R Z7446 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1789,Z3505,(R Z5141 u84 84)⟩,⟨⟨Z684,(R Z7716 u52 52),Z684,Z684⟩,Z2041,Z3776,Z6307⟩,⟨Z917,Z2498,(R Z4200 u86 86),(R Z6816 u52 52)⟩⟩,⟨⟨⟨Z157,(R Z7141 u95 95),Z157,Z157⟩,Z1447,(R u62 (R u57 Z3129 57) 62),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z7508,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1844 u52 52),Z3589,(R Z5286 u86 86)⟩,⟨⟨(R u7 Z722 7),(R (R Z7801 u52 52) u98 98),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 (R u106 Z2115 106) 121),Z3829,(R Z6681 u52 52)⟩,⟨Z982,(R (R Z2586 u52 52) u54 54),Z4492,(R Z6859 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6896,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1143 7),(R Z2663 u123 123),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨Z268,Z7220,Z268,Z268⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3375,(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R Z540 u76 76),Z7582,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1903,Z3654,Z5457⟩,⟨(R Z806 u76 76),(R u124 Z2285 124),(R (R Z3895 u12 12) u76 76),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6957 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1231 u84 84) u86 86) u120 120),(R u127 (R u119 Z2862 119) 127),(R (R (R Z4784 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z321 71),Z7309,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1700 65),Z3430,Z5029⟩,⟨⟨Z650,(R Z7625 u52 52),Z650,Z650⟩,Z1954,Z3733,(R Z5676 u107 107)⟩,⟨Z864,(R u127 (R u111 Z2437 111) 127),(R (R Z4020 u12 12) u76 76),Z6799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7064,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1312 u28 28),(R u121 Z2963 121),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u7 Z343 7),(R (R Z7466 u52 52) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1817 u103 103) u107 107),Z3515,(R (R (R Z5199 u86 86) u90 90) u107 107)⟩,⟨⟨Z695,(R (R Z7743 u28 28) u98 98),Z695,Z695⟩,Z2052,Z3784,(R Z6411 u28 28)⟩,⟨Z938,(R u57 Z2518 57),(R Z4260 u90 90),Z6833⟩⟩,⟨⟨⟨Z164,Z7154,Z164,Z164⟩,Z1490,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),Z7515,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1853,Z3614,(R (R Z5318 u90 90) u107 107)⟩,⟨⟨(R u71 Z742 71),Z7823,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u106 Z2166 106),Z3833,Z6716⟩,⟨Z1032,(R Z2608 u122 122),Z4628,(R Z6867 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6918,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u119 (R u71 Z1165 71) 119),(R (R Z2715 u84 84) u120 120),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z291,(R Z7267 u98 98),Z291,Z291⟩,Z1646,Z3384,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R Z545 u107 107),(R (R Z7589 u28 28) u98 98),(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1920 u103 103),Z3672,Z5561⟩,⟨(R Z810 u76 76),(R Z2318 u47 47),(R (R (R Z3980 u12 12) u76 76) u84 84),Z6764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6980 u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1239 57),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R (R Z4788 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z328 71),Z7325,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1724,Z3454,(R Z5090 u84 84)⟩,⟨⟨Z654,(R Z7692 u28 28),Z654,Z654⟩,(R (R Z1972 u98 98) u110 110),Z3756,Z5687⟩,⟨Z879,Z2469,(R (R Z4032 u12 12) u76 76),(R Z6804 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1369,(R u57 Z3032 57),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R u71 Z364 71),(R Z7491 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1822,Z3534,(R Z5235 u86 86)⟩,⟨⟨(R Z703 u110 110),(R (R Z7752 u28 28) u52 52),(R Z703 u110 110),(R Z703 u110 110)⟩,Z2074,Z3803,(R Z6525 u52 52)⟩,⟨(R Z964 u84 84),(R u121 Z2541 121),(R Z4300 u90 90),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z7173,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R Z1499 u95 95) u125 125),Z3319,(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),(R Z7526 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1863,Z3619,(R Z5344 u90 90)⟩,⟨Z774,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z3854,Z6731⟩,⟨(R Z1072 u86 86),Z2613,(R (R (R Z4735 u12 12) u76 76) u90 90),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u119 Z2749 119),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z304 7),(R Z7276 u52 52),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1656 u95 95) u128 128),Z3412,(R Z4913 u84 84)⟩,⟨⟨Z621,(R Z7593 u28 28),Z621,Z621⟩,Z1925,Z3690,Z5590⟩,⟨(R u65 Z845 65),(R (R Z2346 u110 110) u125 125),(R (R Z3990 u12 12) u76 76),(R Z6785 u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7009 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1274 121),(R u57 Z2936 57),(R (R (R Z4793 u12 12) u76 76) u90 90)⟩,⟨⟨(R u7 Z335 7),Z7416,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1770,Z3471,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R Z678 u30 30),(R Z7707 u98 98),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u7 Z1984 7),Z3762,Z5818⟩,⟨(R (R Z913 u84 84) u86 86),(R Z2480 u64 64),(R Z4138 u84 84),Z6811⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1392 u95 95) u123 123),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R u71 Z368 71),Z7497,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1829,Z3564,(R Z5251 u86 86)⟩,⟨⟨(R u7 Z710 7),(R (R Z7772 u95 95) u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2080 u103 103) u120 120),Z3823,Z6633⟩,⟨Z969,Z2556,Z4392,(R Z6852 u95 95)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7181,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1554,Z3351,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z440,Z7547,Z440,Z440⟩,(R Z1870 u98 98),Z3635,(R Z5357 u90 90)⟩,⟨(R Z783 u12 12),Z2242,Z3873,(R Z6740 u98 98)⟩,⟨Z1082,(R u119 Z2640 119),(R (R Z4739 u12 12) u76 76),Z6888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6893 u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),(R u119 Z2652 119),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z7204,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1606,Z3359,(R (R (R Z4872 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7568 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1893,Z3647,(R Z5445 u107 107)⟩,⟨Z799,(R u106 Z2279 106),Z3878,Z6750⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6942,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1203,(R u126 Z2806 126),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107)⟩,⟨⟨(R u71 Z318 71),Z7300,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u1 Z1666 1),Z3425,(R Z4993 u107 107)⟩,⟨⟨Z646,Z7613,Z646,Z646⟩,Z1937,Z3725,Z5657⟩,⟨(R u65 Z854 65),(R u62 Z2364 62),(R (R Z4004 u12 12) u76 76),(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7058 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1282 u90 90),(R u57 Z2948 57),(R (R (R Z4804 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z7461 u98 98),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1813 u103 103) u107 107),Z3509,(R Z5166 u84 84)⟩,⟨⟨Z686,Z7723,Z686,Z686⟩,(R u56 Z2042 56),Z3778,Z6323⟩,⟨Z921,(R (R Z2506 u110 110) u128 128),(R Z4224 u86 86),(R Z6829 u28 28)⟩⟩,⟨⟨⟨Z160,(R Z7145 u98 98),Z160,Z160⟩,Z1461,(R u62 (R u57 Z3130 57) 62),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z7510 u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1849,Z3609,(R Z5287 u86 86)⟩,⟨⟨(R u71 Z733 71),(R Z7804 u98 98),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u121 (R u106 Z2117 106) 121),Z3830,(R Z6683 u52 52)⟩,⟨(R (R Z992 u28 28) u52 52),Z2590,Z4524,(R (R Z6861 u52 52) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6897,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1146 7),(R u124 Z2694 124),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨Z269,Z7241,Z269,Z269⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3376,(R (R Z4879 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z7584,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1905,Z3661,Z5509⟩,⟨(R Z807 u76 76),Z2295,(R (R Z3974 u12 12) u76 76),(R Z6756 u98 98)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6961 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1232 u86 86) u120 120),(R u127 (R u119 Z2866 119) 127),(R (R (R Z4785 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z324 71),Z7316,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1701 65),Z3441,(R (R Z5065 u84 84) u86 86)⟩,⟨⟨Z651,Z7638,Z651,Z651⟩,Z1960,Z3735,Z5681⟩,⟨Z873,(R u127 (R u111 Z2443 111) 127),(R (R Z4022 u12 12) u76 76),Z6800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7072 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1314 u28 28) u30 30),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R u71 Z361 71),Z7470,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1818,Z3528,(R (R Z5200 u86 86) u90 90)⟩,⟨⟨(R Z700 u110 110),(R (R Z7744 u28 28) u98 98),(R Z700 u110 110),(R Z700 u110 110)⟩,Z2067,Z3786,(R Z6443 u52 52)⟩,⟨Z940,(R u57 Z2522 57),(R Z4272 u90 90),Z6835⟩⟩,⟨⟨⟨(R Z166 u12 12),Z7163,(R Z166 u12 12),(R Z166 u12 12)⟩,(R (R Z1495 u95 95) u125 125),(R u126 Z3208 126),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z7516,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1854,Z3615,(R Z5320 u90 90)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z7825 u52 52),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z3837,(R Z6723 u98 98)⟩,⟨Z1064,(R (R Z2610 u98 98) u122 122),Z4636,Z6870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6919,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1167 71),Z2719,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z294 u86 86),(R Z7268 u98 98),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1649,Z3385,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z609,(R Z7590 u28 28),Z609,Z609⟩,(R Z1921 u103 103),Z3674,Z5562⟩,⟨(R u1 Z814 1),(R u111 Z2332 111),(R (R (R Z3985 u12 12) u76 76) u90 90),Z6766⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6985,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1242 57),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107)⟩,⟨⟨(R u71 Z330 71),Z7328,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1734 u42 42),Z3458,(R Z5103 u84 84)⟩,⟨⟨Z657,(R (R Z7695 u28 28) u52 52),Z657,Z657⟩,(R (R Z1975 u98 98) u110 110),Z3759,Z5688⟩,⟨Z882,Z2472,(R (R Z4122 u84 84) u86 86),Z6806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7097 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1375,(R u57 Z3033 57),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z365 71),(R Z7492 u95 95),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1823,Z3547,(R Z5239 u86 86)⟩,⟨⟨(R Z704 u110 110),(R Z7759 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R Z2077 u103 103) u120 120),Z3805,(R Z6543 u28 28)⟩,⟨(R Z966 u84 84),(R u121 Z2542 121),Z4316,(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z7174,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u126 Z1530 126),Z3326,(R (R (R Z4850 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z428 65),(R (R Z7529 u28 28) u52 52),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1864,Z3620,(R Z5352 u90 90)⟩,⟨(R Z779 u12 12),Z2198,Z3861,Z6732⟩,⟨(R Z1073 u86 86),(R (R Z2634 u52 52) u55 55),(R (R Z4736 u12 12) u76 76),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u119 Z2757 119),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90)⟩,⟨⟨(R u7 Z306 7),Z7294,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1657 u95 95) u128 128),Z3413,(R Z4929 u86 86)⟩,⟨⟨Z628,(R (R Z7595 u28 28) u52 52),Z628,Z628⟩,Z1928,Z3691,Z5591⟩,⟨(R u65 Z847 65),(R u62 Z2351 62),(R (R Z3992 u12 12) u76 76),Z6789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7012 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1276 121),(R u57 Z2942 57),(R (R (R Z4794 u12 12) u76 76) u90 90)⟩,⟨⟨(R u7 Z336 7),Z7418,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1773,Z3472,(R Z5130 u84 84)⟩,⟨⟨Z679,(R Z7708 u98 98),Z679,Z679⟩,(R u7 Z1990 7),Z3763,Z5823⟩,⟨(R (R Z914 u84 84) u90 90),(R u111 Z2485 111),(R Z4160 u84 84),Z6812⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7129 u28 28) u98 98),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1393 u95 95) u123 123),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u71 Z369 71),(R Z7499 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1831,Z3566,(R Z5252 u86 86)⟩,⟨⟨(R u7 Z713 7),(R Z7778 u95 95),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2081 u103 103) u120 120),Z3826,Z6635⟩,⟨Z971,Z2560,Z4396,(R Z6856 u98 98)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7186 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1556,Z3352,(R (R (R Z4868 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z461 u12 12),Z7548,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1871,Z3641,(R (R Z5384 u90 90) u107 107)⟩,⟨Z787,Z2247,Z3874,Z6741⟩,⟨Z1088,(R u119 Z2645 119),(R (R Z4743 u12 12) u76 76),Z6889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6894,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1135 7),Z2655,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩,⟨⟨Z247,Z7216,Z247,Z247⟩,Z1614,Z3372,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R Z7578 u28 28),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1894,Z3649,Z5446⟩,⟨Z800,(R u124 (R u106 Z2280 106) 124),Z3879,Z6751⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1229 u84 84) u86 86),(R u126 Z2815 126),(R (R (R Z4776 u12 12) u76 76) u86 86)⟩,⟨⟨(R u71 Z319 71),Z7303,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u1 Z1672 1),Z3427,Z4995⟩,⟨⟨Z647,Z7614,Z647,Z647⟩,(R Z1950 u54 54),Z3729,Z5658⟩,⟨(R u65 Z856 65),(R u62 Z2368 62),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z6797 u95 95)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7060 u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1310 u28 28) u30 30),(R u121 Z2961 121),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),(R Z7463 u98 98),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1815 u107 107),Z3510,(R Z5167 u84 84)⟩,⟨⟨Z689,(R Z7725 u52 52),Z689,Z689⟩,(R u56 Z2044 56),Z3780,(R Z6395 u52 52)⟩,⟨Z924,(R u57 Z2509 57),(R Z4228 u86 86),(R Z6831 u98 98)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7147 u98 98),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1469 u30 30),(R u62 (R u57 Z3131 57) 62),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z7512 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1850,Z3611,(R Z5298 u86 86)⟩,⟨⟨(R u71 Z736 71),(R Z7808 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u121 (R u106 Z2119 106) 121),Z3831,Z6713⟩,⟨(R (R Z996 u28 28) u52 52),Z2599,Z4528,Z6864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6899 u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1158 71),(R u124 Z2700 124),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨Z270,(R Z7250 u28 28),Z270,Z270⟩,Z1643,Z3380,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z7586 u52 52),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1914,Z3663,(R Z5523 u107 107)⟩,⟨Z808,Z2304,(R (R Z3976 u12 12) u76 76),Z6759⟩⟩,⟨⟨⟨Z35,Z6964,Z35,Z35⟩,(R (R Z1233 u84 84) u120 120),(R u127 (R u119 Z2869 119) 127),(R (R (R Z4786 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z325 71),(R Z7322 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u65 Z1703 65),Z3443,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z652,(R Z7641 u52 52),Z652,Z652⟩,Z1966,Z3737,Z5682⟩,⟨Z875,(R u111 (R (R Z2449 u103 103) u107 107) 111),(R (R Z4026 u12 12) u76 76),Z6801⟩⟩,⟨⟨⟨Z88,(R Z7074 u98 98),Z88,Z88⟩,Z1341,(R u62 (R u57 Z2970 57) 62),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z7472 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1819,Z3530,(R Z5216 u86 86)⟩,⟨⟨(R Z701 u110 110),(R Z7749 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,Z2069,Z3787,Z6505⟩,⟨Z943,(R u121 Z2535 121),(R Z4288 u90 90),(R Z6837 u52 52)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z7165 u52 52),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1496 u95 95) u125 125),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z7518,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1861,Z3616,(R Z5321 u90 90)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z7828 u52 52),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3840,Z6724⟩,⟨Z1067,(R (R Z2611 u98 98) u122 122),Z4660,Z6874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6922 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u119 (R u71 Z1171 71) 119),(R (R Z2740 u54 54) u55 55),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z295,Z7273,Z295,Z295⟩,(R (R Z1654 u95 95) u128 128),Z3386,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨Z618,(R Z7591 u28 28),Z618,Z618⟩,(R Z1923 u103 103),Z3675,Z5587⟩,⟨(R u65 Z840 65),(R u111 Z2334 111),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z6770 u95 95)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6990 u52 52),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R (R (R Z4791 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z7407,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,Z1735,Z3469,(R Z5119 u84 84)⟩,⟨⟨Z663,(R Z7698 u95 95),Z663,Z663⟩,(R (R Z1976 u98 98) u110 110),Z3760,Z5727⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z2475 u47 47) u64 64),(R (R Z4128 u84 84) u90 90),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7099 u98 98),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1389 u95 95) u123 123),(R u57 Z3034 57),(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R u71 Z366 71),Z7494,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1825,Z3550,(R (R Z5249 u86 86) u107 107)⟩,⟨⟨Z705,(R (R Z7761 u28 28) u52 52),Z705,Z705⟩,(R Z2078 u103 103),Z3806,(R Z6551 u28 28)⟩,⟨(R Z967 u84 84),(R u121 Z2550 121),Z4340,(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7175,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1536 126),Z3335,(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z7539 u98 98),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1866 u98 98),Z3632,(R (R Z5354 u90 90) u107 107)⟩,⟨(R Z780 u12 12),Z2204,Z3866,Z6733⟩,⟨Z1077,(R (R Z2635 u52 52) u55 55),(R (R Z4737 u12 12) u76 76),Z6886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6936 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1195 56),(R u119 Z2761 119),(R (R (R Z4770 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z315 7),(R Z7297 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1658 u128 128),Z3415,(R Z4944 u90 90)⟩,⟨⟨Z632,(R Z7605 u98 98),Z632,Z632⟩,Z1931,Z3696,Z5592⟩,⟨(R u65 Z849 65),(R u62 Z2356 62),(R (R Z3996 u12 12) u76 76),(R Z6791 u52 52)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7018,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1277 121),(R u57 Z2944 57),(R (R (R Z4795 u12 12) u76 76) u90 90)⟩,⟨⟨(R u7 Z337 7),Z7437,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1787,Z3498,(R Z5132 u84 84)⟩,⟨⟨Z680,Z7713,Z680,Z680⟩,Z2030,Z3764,Z5824⟩,⟨(R (R Z915 u86 86) u90 90),(R u111 Z2487 111),(R Z4164 u84 84),Z6813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7130 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u124 Z1427 124),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z7503 u95 95),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1833,Z3568,(R (R Z5279 u86 86) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7798 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2083,Z3827,Z6639⟩,⟨Z973,(R (R Z2581 u52 52) u54 54),Z4424,(R Z6857 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7193 u95 95),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1574,Z3353,(R (R (R Z4869 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z7550 u52 52),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1873,Z3642,(R Z5391 u90 90)⟩,⟨Z788,(R (R Z2263 u42 42) u60 60),Z3875,Z6743⟩,⟨(R (R Z1098 u30 30) u54 54),(R u119 Z2646 119),(R (R Z4744 u12 12) u76 76),Z6890⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16605 ok16605)
