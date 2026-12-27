import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s26205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426183) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 15435874390) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6241787973) (lf 855785093665898508) (lf 6241787973) (lf 6241787973)) (lf 206716307161176)) (node (node (lf 900799099506311300) (lf 109958276907019) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1026920777310191670) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 7305676349792728727578) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3490073)) (node (node (lf 5570207763) (lf 954868679756480536) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 1035944469373567060) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 891820485338775620) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 10537361549) (lf 8412616103305648078876) (lf 10537361549) (lf 10537361549)) (node (lf 1026930679425286276) (lf 7305586267904576503816) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13503516619794991923246) (lf 3219847))) (node (node (node (lf 1597573) (lf 16643981323) (lf 1597573) (lf 1597573)) (node (lf 95669055742090) (lf 8412535047308448284716) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 7969669061156398088212) (lf 7449731143) (lf 7449731143)) (lf 16376496316)) (node (node (lf 6346382602072256233604) (lf 136348502523990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 417827) (lf 109958276907066) (lf 417827) (lf 417827)) (node (lf 48934106603545) (lf 891813892429758502) (lf 48934106603545) (lf 48934106603545)) (lf 3195179)) (node (node (lf 1677893637) (lf 125351037157400) (lf 1677893637) (lf 1677893637)) (node (lf 140200551833759) (lf 134702523547656) (lf 140200551833759) (lf 140200551833759)) (lf 1892455) (lf 3539285)) (node (node (lf 1302679) (lf 105564659515436) (lf 1302679) (lf 1302679)) (node (lf 927851487757353094) (lf 7305766411889671651336) (lf 927851487757353094) (lf 927851487757353094)) (lf 15973843120) (lf 136348502523915))) (node (node (node (lf 1409392645) (lf 1144008872681259052) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 7822320301741961707564) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712335) (lf 7969876226739257507860) (lf 1712335) (lf 1712335)) (lf 3293443)) (node (node (lf 1302673) (lf 1026906483658555416) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 9150485886046581620800) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005339) (lf 972878686393663536) (lf 14967005339) (lf 14967005339)) (lf 3375413)) (node (node (lf 47832447000599) (lf 10469851164) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557171377) (lf 134702926594110) (lf 106115557171377) (lf 106115557171377)) (lf 1108016365720846534) (lf 3457381)) (node (node (lf 2617548835) (lf 12214681654) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 972852293282758664) (lf 48933703852101) (lf 48933703852101)) (lf 2007267) (lf 9060401176))) (node (node (node (lf 188423) (lf 116557561364538) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 900819985864540214) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 999900282413105174) (lf 48933972369429) (lf 48933972369429)) (lf 3162383)) (node (node (lf 3288473609) (lf 17046683672) (lf 3288473609) (lf 3288473609)) (node (lf 12886417590) (lf 8486457146985404858440) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 972886383511928902) (lf 1827023) (lf 1827023)) (lf 3244351)) (node (node (lf 1261056275853246472) (lf 954848888547131420) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235375299) (lf 134704133898320) (lf 15235375299) (lf 15235375299)) (lf 109412288167125515646877738) (lf 3260783)) (node (node (lf 3020201989) (lf 136352327729216) (lf 3020201989) (lf 3020201989)) (node (lf 119311039013061) (lf 666609717644263436) (lf 119311039013061) (lf 119311039013061)) (lf 8121147447) (lf 864776894657298443)))) (node (node (node (node (lf 548869) (lf 13422878792) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 126459138850916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285802479628) (lf 936849886958714892) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 136905708437688)) (node (node (lf 1138699) (lf 116557292945492) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 1144014369366655030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 7010510435711887654948) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 12013707411) (lf 1116998268757737496) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 1026937270387376212) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 972885278631592004) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391821)) (node (node (lf 10537312397) (lf 8486457122796149047324) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 6272586614173472079880) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 3441021))) (node (node (node (lf 1204363) (lf 94561892663307) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 954857684640153644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 828753600833699860) (lf 14966989007) (lf 14966989007)) (lf 14093884496544902529086)) (node (node (lf 774704907278172292) (lf 1117018059967332363) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 1026937269984591930) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 999900283486847014) (lf 66526426865737) (lf 66526426865737)) (lf 3326251)) (node (node (lf 83418980732527781374738436) (lf 139646433148952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1144019871287591070) (lf 1103500665089097736) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 56631493189671) (lf 3277145)) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 8191237149027105013768) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007735) (lf 1105944))) (node (node (node (lf 9463472261) (lf 954863185621057590) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 954857684774584364) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712273) (lf 891794097059708948) (lf 1712273) (lf 1712273)) (lf 3514795)) (node (node (lf 1433739) (lf 1144000075715018776) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 8486457142587358347328) (lf 105015642841255) (lf 105015642841255)) (node (lf 14899822746) (lf 891809490222497840) (lf 14899822746) (lf 14899822746)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194305118384) (lf 134704134553680) (lf 869299194305118384) (lf 869299194305118384)) (lf 1108016365720617126) (lf 3457383)) (node (node (lf 11476967587) (lf 14227767354) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 6051198665889813790732) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 126452897726488))) (node (node (node (lf 1237127) (lf 136348502523962) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 8412580088802280210486) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076821) (lf 855766399552307222) (lf 51133264076821) (lf 51133264076821)) (lf 3293455)) (node (node (lf 1187981) (lf 1116987273641295896) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 1026930672914841672) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114587295) (lf 111063023288394) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 10404224882845061103626) (lf 85769020981276) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042054213) (lf 7305541231908302716936) (lf 55531042054213) (lf 55531042054213)) (lf 893035) (lf 3482023)) (node (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211819716) (lf 7969669056758351577100) (lf 972891882211819716) (lf 972891882211819716)) (lf 7986798679) (lf 85771235803164)))) (node (node (node (node (lf 286739) (lf 1106006) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 15435907174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 7969885229540465754124) (lf 5436465227) (lf 5436465227)) (lf 1007723)) (node (node (lf 614411) (lf 116555346771979) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 900825483422728250) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 855785095276511268) (lf 65426780905495) (lf 65426780905495)) (lf 3522845)) (node (node (lf 14161207443) (lf 1117002666804314136) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 1144039658134208598) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134568226422340206628) (lf 8191327255104513048646) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244369)) (node (node (lf 1302559) (lf 1026906483659030556) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 7305676339897124077576) (lf 56630687948871) (lf 56630687948871)) (lf 17114718383) (lf 3359103))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 94565114003500) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 882806691967041556) (lf 16040714443) (lf 16040714443)) (lf 140204243271870)) (node (node (lf 253963) (lf 139647305891946) (lf 253963) (lf 253963)) (node (lf 20669825044) (lf 125351439925306) (lf 20669825044) (lf 20669825044)) (node (lf 12691760790363645214744) (lf 891803992664358950) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457325)) (node (node (lf 954848892909928580) (lf 100066027552796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 134702523580428) (lf 175926223028272) (lf 175926223028272)) (lf 108203214782563847118798886) (lf 3277151)) (node (node (lf 14966841503) (lf 139649520484396) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 8191246156226359771144) (lf 57729259987013) (lf 57729259987013)) (lf 1007715) (lf 100064618266648))) (node (node (node (lf 10000375941) (lf 1035927979182309430) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 9150539918246993887276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 999880488116797460) (lf 5839151123) (lf 5839151123)) (lf 3211529)) (node (node (lf 1695879) (lf 12885426200) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 1026926274868330560) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 936853188446388286) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 100065692762246) (lf 9150359765465805717532) (lf 100065692762246) (lf 100065692762246)) (node (lf 5033746499) (lf 134706147819630) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 3359083)) (node (node (lf 12013854883) (lf 16643981370) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 828743704692031500) (lf 57729796874249) (lf 57729796874249)) (lf 1728691) (lf 136348770959384))) (node (node (node (lf 40133852209157) (lf 105560230330379) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702699) (lf 8412616117599299239990) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429731860) (lf 7969903249436533407766) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3277077)) (node (node (lf 11879456905) (lf 1026920777309929496) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 1144024264971305032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827025) (lf 1071978769453793374) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 711654513434574986) (lf 7822284264148849655836) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 828743704423596040) (lf 125907571876035) (lf 125907571876035)) (lf 892973) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 139651399532616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211803272) (lf 828752500785184780) (lf 972891882211803272) (lf 972891882211803272)) (lf 16712130791) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 15435874315) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 139654620758136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 5682272796012252938260) (lf 5302214727) (lf 5302214727)) (lf 208915397443676)) (node (node (lf 1663115) (lf 1144030862041055243) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 954873077803057210) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215052822) (lf 828755801064947750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227943)) (node (node (lf 1220629) (lf 1035944469373550616) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 1117018059967381604) (lf 140200686117047) (lf 140200686117047)) (node (lf 1099008066820260004) (lf 999917871512141912) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391829)) (node (node (lf 4228112407) (lf 9371972895929856196636) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 936849886690279432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040960177) (lf 3539327))) (node (node (node (lf 872488965) (lf 94565113888779) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 999900282278887444) (lf 1712209) (lf 1712209)) (lf 3187075)) (node (node (lf 647215) (lf 819740897712504856) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 1144050653250650170) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 1071957877793341482) (lf 136903762026697) (lf 136903762026697)) (lf 3211569)) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575613) (lf 134702523695130) (lf 12953575613) (lf 12953575613)) (lf 135805726941383) (lf 3514795)) (node (node (lf 1581213) (lf 116560447045686) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 7969930263337716285448) (lf 44535120453641) (lf 44535120453641)) (lf 811059) (lf 109960491499544))) (node (node (node (lf 13221666949) (lf 1144014369970962486) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1026915280154820652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 7600842271574581133446) (lf 15301640216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 1144019866924957760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312102153994270) (lf 909834889216999492) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3440955)) (node (node (lf 48929945346069) (lf 8412535038512355262492) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 134703328591940) (lf 15235326147) (lf 15235326147)) (lf 59930564976683) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 12885606464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 7453151215494289850380) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 774704900767711243))) (node (node (node (lf 9740205138888510980100) (lf 109960223178824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 954863182332723254) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 6272631660065350516762) (lf 119311307530389) (lf 119311307530389)) (lf 3277079)) (node (node (lf 14027202705) (lf 116553870163992) (lf 14027202705) (lf 14027202705)) (node (lf 12953559213) (lf 1035937872572366920) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 891817186803892286) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 1279072873654468628) (lf 864776897476165660) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125907571875973) (lf 7969660047360073564168) (lf 125907571875973) (lf 125907571875973)) (lf 1957999) (lf 3473785)) (node (node (lf 1368103) (lf 14227947604) (lf 1368103) (lf 1368103)) (node (lf 5436432453) (lf 828755799320117260) (lf 5436432453) (lf 5436432453)) (lf 16577781943) (lf 11543863340))))) (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 868438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383245) (lf 882806691430170636) (lf 5436383245) (lf 5436383245)) (lf 206716307046488)) (node (node (lf 900799099506311300) (lf 1117002667811340360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 1035927976699150390) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 7674611231267590848538) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162395)) (node (node (lf 1812127763) (lf 105558888153112) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 116555346788436) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 7969930296323065118788) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 12684861595) (lf 9150485866255372320796) (lf 12684861595) (lf 12684861595)) (node (lf 8412670170696942895236) (lf 7674521149379438624776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538449985582) (lf 3375485))) (node (node (node (lf 1204359) (lf 16644137080) (lf 1204359) (lf 1204359)) (node (lf 94569476931722) (lf 9371765739143089799212) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 828752501322055700) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 702640716170477700) (lf 139647037456470) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 417811) (lf 1117002666804314170) (lf 417811) (lf 417811)) (node (lf 66526426882121) (lf 909828290939273254) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 5704458261) (lf 126450683002904) (lf 5704458261) (lf 5704458261)) (node (lf 864796144030826654) (lf 1103489669972656136) (lf 864796144030826654) (lf 864796144030826654)) (lf 61029942616135) (lf 3359063)) (node (node (lf 1564831) (lf 109962706092076) (lf 1564831) (lf 1564831)) (node (lf 8486430125394151096454) (lf 7305793433487435923464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857723101360) (lf 85770966892568))) (node (node (node (lf 2483200005) (lf 100064618299446) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 900814489246040108) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 7674737328758622568468) (lf 1712329) (lf 1712329)) (lf 3318163)) (node (node (lf 1433745) (lf 1035913683047514136) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 9371846814931498893376) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966939803) (lf 101166881767472) (lf 14966939803) (lf 14966939803)) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 136349911810076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559225) (lf 134703329247300) (lf 12953559225) (lf 12953559225)) (lf 1108016365720846502) (lf 3506533)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 999873891047030792) (lf 57729796874309) (lf 57729796874309)) (lf 2007251) (lf 9328836632))) (node (node (node (lf 319495) (lf 5771837451) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 101165136936982) (lf 51132995625029) (lf 51132995625029)) (lf 3211535)) (node (node (lf 5435957257) (lf 900814488306286616) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 954873079279550536) (lf 136352328261814) (lf 136352328261814)) (node (lf 2089183) (lf 108864000032838) (lf 2089183) (lf 2089183)) (lf 3277119)) (node (node (lf 1269787) (lf 85767678803996) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 134704670769240) (lf 1613893) (lf 1613893)) (lf 109412288176132714901618730) (lf 3285391)) (node (node (lf 6778363941) (lf 139650862661696) (lf 6778363941) (lf 6778363941)) (node (lf 114912455598217) (lf 8781316788803793485836) (lf 114912455598217) (lf 114912455598217)) (lf 8523800679) (lf 954848891969896476)))) (node (node (node (node (lf 155659) (lf 14228185172) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 15301689444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285399777292) (lf 101164465848332) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1121531563521802424)) (node (node (lf 106507) (lf 116557561380948) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 1026920777712959542) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 7453250307880231714852) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 14161191059) (lf 954873077803057176) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 9371972926716181774420) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 7969930297422576746566) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 12684861589) (lf 954848890023739420) (lf 12684861589) (lf 12684861589)) (node (lf 56629748359235) (lf 828753600028393480) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055) (lf 3473789))) (node (node (node (lf 1335435) (lf 900814488306286603) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 94563771826220) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 828755799856988180) (lf 16040730831) (lf 16040730831)) (lf 14093884496544902398014)) (node (node (lf 139275) (lf 1144039658134208523) (lf 139275) (lf 139275)) (node (lf 20669939748) (lf 1035944469373550650) (lf 20669939748) (lf 20669939748)) (node (lf 48933972287513) (lf 101166210678822) (lf 48933972287513) (lf 48933972287513)) (lf 3375405)) (node (node (lf 117108525670547) (lf 1144039658134208536) (lf 117108525670547) (lf 117108525670547)) (node (lf 9371810785588483047582) (lf 134699302060040) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 61029808136231) (lf 3342681)) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 882780300735184904) (lf 1646665) (lf 1646665)) (lf 974947) (lf 1138712))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 8412670155297269645356) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 7674755343157132083220) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 1695883) (lf 11543085080) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 954868681233039424) (lf 105015642841239) (lf 105015642841239)) (node (lf 14094516378) (lf 882809992917844030) (lf 14094516378) (lf 14094516378)) (lf 3522869)) (node (node (lf 100615985488019) (lf 774704903586414620) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 134704671424600) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 3228009)) (node (node (lf 12013838499) (lf 15301640250) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 6124985642184786214924) (lf 57729259970569) (lf 57729259970569)) (lf 2023603) (lf 7113736203))) (node (node (node (lf 1368199) (lf 136347495383051) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 9150449851752004452406) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7674737329858134196246) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 11879456909) (lf 900819985864507416) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 1035937872303800392) (lf 16644571321) (lf 16644571321)) (node (lf 17114587295) (lf 972891881070067792) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 87421711769747) (lf 1116978477548388380) (lf 87421711769747) (lf 87421711769747)) (node (lf 6778691653) (lf 630578721601978376) (lf 6778691653) (lf 6778691653)) (lf 7315742765) (lf 3359091)) (node (node (lf 125905692565637) (lf 126457259802696) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 6272586616372495335436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986798647) (lf 1026906483658555403)))) (node (node (node (node (lf 548883) (lf 1138774) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7674755338759085572108) (lf 5436465223) (lf 5436465223)) (lf 1007675)) (node (node (lf 1155211) (lf 116557561544788) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 105560230330426) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 101166076461092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309861)) (node (node (lf 12013756563) (lf 1144024264971190296) (lf 12013756563) (lf 12013756563)) (node (lf 96114251527134608588390430) (lf 126450951569494) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134550210374361710628) (lf 972886378143219782) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342673)) (node (node (lf 2080595991) (lf 85769021210652) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7305703361494888349704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452495) (lf 3383707))) (node (node (node (lf 1597603) (lf 94567328825388) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 1116987273641410604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 891813891221798932) (lf 14966972615) (lf 14966972615)) (lf 140204243140798)) (node (node (lf 647179) (lf 1144050653854679160) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 1144039658134208570) (lf 1499191) (lf 1499191)) (node (lf 103972048106303450790821912) (lf 7969786166841337839658) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3506477)) (node (node (lf 116558702747794) (lf 10469457948) (lf 116558702747794) (lf 116558702747794)) (node (lf 21475369022) (lf 1103472078591655956) (lf 21475369022) (lf 21475369022)) (lf 131407143526599) (lf 3293535)) (node (node (lf 1302685) (lf 12214288438) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 891787499989942280) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 100064886702104))) (node (node (node (lf 11074117765) (lf 100064887128118) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 9371900847131911159852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470386349580669698066) (lf 828753600967917590) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3227913)) (node (node (lf 1433759) (lf 13422362648) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 1116998268757917760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 972881985465417790) (lf 761885) (lf 761885)) (lf 3522871)) (node (node (lf 100066162565254) (lf 9371720694350722990108) (lf 100066162565254) (lf 100066162565254)) (node (lf 13356277955) (lf 1103490773510832196) (lf 13356277955) (lf 13356277955)) (lf 13282196222757368004680) (lf 3391851)) (node (node (lf 15235080355) (lf 17046683706) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 7010429357724455305228) (lf 57730333745161) (lf 57730333745161)) (lf 1108019663920054450) (lf 139647037456408))) (node (node (node (lf 40133852274697) (lf 1144019866924613643) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 8486403093894271664182) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 7969930271034297679894) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162391)) (node (node (lf 14026940553) (lf 100062672109592) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 1026930673317609544) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777873) (lf 130854232637544) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 7010429355525432049672) (lf 125908377182403) (lf 125908377182403)) (lf 1941733) (lf 3408249)) (node (node (lf 125355399856260) (lf 14227783764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (lf 16712130743) (lf 1144000075715018763)))) (node (node (node (node (lf 1138821) (lf 868363) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 7379517379178834346028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 6272568606372032331796) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 1155085) (lf 1144030862913814612) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 109956934729786) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 828759099599880230) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 1946329107) (lf 116555346771992) (lf 1946329107) (lf 1946329107)) (node (lf 140200686117039) (lf 1144039658134257764) (lf 140200686117039) (lf 140200686117039)) (lf 1099004218327990436) (lf 3424597)) (node (node (lf 6375596055) (lf 1144000075715657756) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 972878683709308936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040730801) (lf 9059893259))) (node (node (node (lf 1409359877) (lf 94567328989228) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 8486367059599694495788) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513254010252492816) (lf 101165002719252) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 900805692213133336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 7822320312737077985344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 7674701312056231444522) (lf 16711885001) (lf 16711885001)) (lf 3244337)) (node (node (lf 1237015) (lf 10469687324) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 134702523777060) (lf 106115691389105) (lf 106115691389105)) (lf 135805726941351) (lf 3375461)) (node (node (lf 1581201) (lf 12214517814) (lf 1581201) (lf 1581201)) (node (lf 57730333745223) (lf 8191291192222633558024) (lf 57730333745223) (lf 57730333745223)) (lf 679987) (lf 116557292929048))) (node (node (node (lf 13221798021) (lf 1144014370239397942) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9371972904725949218860) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 891813891356016662) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 1187857) (lf 15435874328) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9372062987713613070400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576329145188204574) (lf 936856486981271620) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3473723)) (node (node (lf 48929945346057) (lf 8486322014807327686684) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 1103496271203270726) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 3539307)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 7674512144379207122956) (lf 119311039013063) (lf 119311039013063)) (lf 8523817079) (lf 774704907143184412))) (node (node (node (lf 9740205143286557491204) (lf 109960491614280) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226795) (lf 8412670160794827784246) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 7453223280784909303834) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 1204243) (lf 5771837464) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 9150620998433449492552) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 7674737355146901635140) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 10478164980977407000588) (lf 9371810766343270563868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182341) (lf 8191020976244990836744) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 3506553)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432397) (lf 7453250294686092181516) (lf 5436432397) (lf 5436432397)) (lf 2039929) (lf 12214919222))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 16643981398) (lf 127005875298467) (lf 127005875298467)) (node (lf 6241787917) (lf 891813890684928012) (lf 6241787917) (lf 6241787917)) (lf 136905775325369)) (node (node (lf 109960827576454) (lf 1117002668079775816) (lf 109960827576454) (lf 109960827576454)) (node (lf 8781505959783715651750) (lf 100062672371766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070629994644) (lf 7969885237237047148570) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195163)) (node (node (lf 10134659219) (lf 1026926274868150296) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 1117009263874195540) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 8191291225207982391364) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 103914386186389) (lf 954848888681562140) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 7969669054559328321544) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13503584176538181550126) (lf 3391869))) (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (node (lf 95668988559498) (lf 864785690750566444) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448523) (lf 7231862348601457147924) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 774698310208405636) (lf 139647305891926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 1144024264971190330) (lf 3959873587) (lf 3959873587)) (node (lf 48934106505241) (lf 936849888703545382) (lf 48934106505241) (lf 48934106505241)) (lf 3260715)) (node (node (lf 5704491029) (lf 7114244120) (lf 5704491029) (lf 5704491029)) (node (lf 1144019871287656622) (lf 1103490769484300296) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 61029942616103) (lf 3490135)) (node (node (lf 1826975) (lf 116559775957036) (lf 1826975) (lf 1826975)) (node (lf 1035937878814244998) (lf 7674728314962298044424) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15973613744) (lf 85763786211339))) (node (node (node (lf 4630683653) (lf 100064886734902) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 7969885233938512265236) (lf 14027399313) (lf 14027399313)) (lf 3326211)) (node (node (lf 1695889) (lf 85769020735512) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 954868679890862144) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899888330) (lf 1071957878195994672) (lf 14899888330) (lf 14899888330)) (lf 3424565)) (node (node (lf 84023517438318590189256710) (lf 139648446742556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559217) (lf 134703463465030) (lf 12953559217) (lf 12953559217)) (lf 1071983720075411622) (lf 3539301)) (node (node (lf 2886000675) (lf 12885426234) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (lf 2007219) (lf 125353386082328))) (node (node (node (lf 581639) (lf 125351036928011) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1116992771199549494) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 1071957876451164182) (lf 51132995624981) (lf 51132995624981)) (lf 3244303)) (node (node (lf 5436219409) (lf 954857684640038936) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 9150539933640156676168) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826975) (lf 1071965575314260038) (lf 1826975) (lf 1826975)) (lf 3309887)) (node (node (lf 85231410240267290920763402) (lf 1026906483658801180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5704851525) (lf 5460866824533992112136) (lf 5704851525) (lf 5704851525)) (lf 1941613) (lf 3309935)) (node (node (lf 6778298373) (lf 116561655005256) (lf 6778298373) (lf 6778298373)) (node (lf 119310502109321) (lf 828744804203675660) (lf 119310502109321) (lf 119310502109321)) (lf 8523800663) (lf 954848888546885643)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 136354743648356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802430476) (lf 1071957875780075532) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 136905573990584)) (node (node (lf 221195) (lf 1026937269984591883) (lf 221195) (lf 221195)) (node (lf 1369129474381430800) (lf 9371972910223507357750) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232641470535) (lf 7969759141945038684196) (lf 52232641470535) (lf 52232641470535)) (lf 3440925)) (node (node (lf 10403111059) (lf 109956934729752) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 1035944469642133588) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731139018789) (lf 8191291226307494019142) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 12684861581) (lf 9150539909450900865052) (lf 12684861581) (lf 12684861581)) (node (lf 56630687899719) (lf 7305658325498614562824) (lf 56630687899719) (lf 56630687899719)) (lf 16040911023) (lf 3506557))) (node (node (node (lf 1597579) (lf 954857684640038923) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1026915279751823404) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7969759133148945661972) (lf 13893198023) (lf 13893198023)) (lf 140203773386943)) (node (node (lf 253969) (lf 136347495776267) (lf 253969) (lf 253969)) (node (lf 20669939732) (lf 116555346772026) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865689) (lf 1071957877524906022) (lf 66526426865689) (lf 66526426865689)) (lf 3391789)) (node (node (lf 117108525670533) (lf 139646433312792) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019320927797406) (lf 1103463281961631756) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 65427854647335) (lf 3211615)) (node (node (lf 12819095703) (lf 11543593004) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 7674737322161552801800) (lf 44535120453701) (lf 44535120453701)) (lf 974931) (lf 94560952975371))) (node (node (node (lf 11074084997) (lf 100064886964278) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 8486457131592242069548) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 936830093333495828) (lf 5839167571) (lf 5839167571)) (lf 3383707)) (node (node (lf 1302663) (lf 12214255640) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 122059885199514) (lf 891817192172601406) (lf 122059885199514) (lf 122059885199514)) (lf 3359031)) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 134705074077790) (lf 5033730115) (lf 5033730115)) (lf 57731273498697) (lf 3309929)) (node (node (lf 15235063971) (lf 15435874362) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 6272559594774731063308) (lf 57730333810761) (lf 57730333810761)) (lf 1859795) (lf 9329000472))) (node (node (node (lf 1630343) (lf 139646432919563) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 7822320307239519846454) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 7969885235038023893014) (lf 51132995510293) (lf 51132995510293)) (lf 3178773)) (node (node (lf 14026940557) (lf 954863182198259736) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 109958277021768) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967054545) (lf 114361558171728) (lf 14967054545) (lf 14967054545)) (lf 3440961)) (node (node (lf 10537361555) (lf 1144000075715264540) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 5534689829625983565832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893029) (lf 3391859)) (node (node (lf 94569074278532) (lf 13422641224) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 7453178237092054122508) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986667575) (lf 85769020735499)))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 139653412798566) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 7969903243938975268876) (lf 6376005711) (lf 6376005711)) (lf 1007709)) (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 1116998268757737530) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 1071957877390688292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 14161240211) (lf 116554004594712) (lf 14161240211) (lf 14161240211)) (node (lf 96114251522628260181950494) (lf 1117019159478976598) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134568224772871192612) (lf 999907975907491910) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3277139)) (node (node (lf 4228112411) (lf 1144000075715493916) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 855785093397463048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144045712428351662) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 936849887495585812) (lf 16040714439) (lf 16040714439)) (lf 140203706269886)) (node (node (lf 385055) (lf 10469212184) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 126450951569466) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 855785095679164458) (lf 14564368585) (lf 14564368585)) (lf 3522861)) (node (node (lf 116558232961156) (lf 105563585773596) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369008) (lf 134702523645972) (lf 21475369008) (lf 21475369008)) (lf 131407143526567) (lf 3318163)) (node (node (lf 1581215) (lf 105565330604086) (lf 1581215) (lf 1581215)) (node (lf 48933703852103) (lf 8781541966586139164680) (lf 48933703852103) (lf 48933703852103)) (lf 1007667) (lf 3892510731))) (node (node (node (lf 13221601413) (lf 1116992772206690358) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 94565114232876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 7010510428015306260502) (lf 1745107) (lf 1745107)) (lf 3260681)) (node (node (lf 1695903) (lf 14227767320) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1144019866924793920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 104465953521726) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 819742003734659206) (lf 7379517370382741323804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 1103496271069052996) (lf 13624713411) (lf 13624713411)) (lf 1621353597059760200) (lf 3441003)) (node (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 7231790286609372577804) (lf 114912455614661) (lf 114912455614661)) (lf 2040053) (lf 139647305891864))) (node (node (node (lf 9739988966106397196292) (lf 954873081225707592) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 9150485880549023481910) (lf 12819243183) (lf 12819243183)) (node (lf 12544200348022960848916) (lf 936831192845123606) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3211543)) (node (node (lf 1450129) (lf 1116992771199516696) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957843482) (lf 9150611991234194735176) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14899937488) (lf 7453367415764194721854) (lf 14899937488) (lf 14899937488)) (lf 3162439)) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 7305577260705321746440) (lf 125908377215173) (lf 125908377215173)) (lf 1941677) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 125358553464916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 7969732107153134878732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17114783975) (lf 1144000076588236828)))) (node (node (node (node (lf 1204357) (lf 1138794) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 7822239236948668891180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 828744804740546580) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 3020136461) (lf 126452897726550) (lf 3020136461) (lf 3020136461)) (node (lf 450611) (lf 1026930672914726970) (lf 450611) (lf 450611)) (node (lf 48934106603593) (lf 855785095410728998) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 1946361877) (lf 1117009263874179096) (lf 1946361877) (lf 1946361877)) (node (lf 140200686117023) (lf 9372063008604333998182) (lf 140200686117023) (lf 140200686117023)) (lf 9003074083391570215076) (lf 3473749)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 999900281473581064) (lf 127007486189767) (lf 127007486189767)) (lf 15906513073) (lf 116557292929035))) (node (node (node (lf 2483101701) (lf 1116987273641295883) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 864785693569187884) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 7305793440084505690132) (lf 14027448521) (lf 14027448521)) (lf 3252619)) (node (node (lf 1187979) (lf 954848888546885656) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 900825484362317888) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 8781505956480817807402) (lf 136354006204616) (lf 136354006204616)) (lf 3309873)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575609) (lf 134702523793446) (lf 12953575609) (lf 12953575609)) (lf 131407143297191) (lf 3391845)) (node (node (lf 105563720745104) (lf 125356540198966) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933166964745) (lf 936823496263729160) (lf 48933166964745) (lf 48933166964745)) (lf 13651140118577370775602) (lf 116553869885451))) (node (node (node (lf 1105927) (lf 109955995090955) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1035922479409578028) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 936849887629803542) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 1140957193) (lf 868376) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 954873077937373256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382309134366) (lf 972885284000301124) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3506491)) (node (node (lf 48929945329673) (lf 864776894657544220) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 1103500669249847366) (lf 14161600707) (lf 14161600707)) (lf 109412288176133265261609034) (lf 3162479)) (node (node (lf 3020202019) (lf 126456722931776) (lf 3020202019) (lf 3020202019)) (node (lf 114912455614601) (lf 7969660049559096819724) (lf 114912455614601) (lf 114912455614601)) (lf 8121147495) (lf 819740903416971292))) (node (node (node (lf 9740205143287027277830) (lf 1026930675532202056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 8486457137089800208438) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 828753601236353050) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 1543675923) (lf 125351036928024) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 1117002666804592712) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 7969885260326791331908) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 1279072873654419468) (lf 7822320292945868685340) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026937276696404162) (lf 666607518621007880) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 61030076833871) (lf 3539321)) (node (node (lf 10846928735012479320070) (lf 139652204838996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6241738821) (lf 7969759128750899150860) (lf 6241738821) (lf 6241738821)) (lf 1693419988264484952) (lf 12214255627))))) (node (node (node (node (node (lf 286725) (lf 13422362631) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 17046683734) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689613) (lf 909828289194442764) (lf 6241689613) (lf 6241689613)) (lf 136905708437720)) (node (node (lf 109960827576452) (lf 1144024265575612488) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 1116992771199778870) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 828753601907441700) (lf 52232775721031) (lf 52232775721031)) (lf 3244315)) (node (node (lf 10403094675) (lf 105560230330392) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211743) (lf 1144030862041071700) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 936856481612562500) (lf 15504007331) (lf 15504007331)) (lf 3375437)) (node (node (lf 103914386186381) (lf 8412670146501176623132) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276696404100) (lf 675614717875765256) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 1597575) (lf 819749699509993516) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 900814488306401324) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7969732111551181389844) (lf 14027448519) (lf 14027448519)) (lf 14093884496544902529118)) (node (node (lf 774704907479523466) (lf 125351439925259) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388643) (lf 116554004594746) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 972878685722574886) (lf 66526426882073) (lf 66526426882073)) (lf 3309867)) (node (node (lf 5704425477) (lf 136347495612440) (lf 5704425477) (lf 5704425477)) (node (lf 1144019871287656606) (lf 1103496267042521096) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 57731273252903) (lf 3178841)) (node (node (lf 10671579287) (lf 11543429164) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 7969876220142187741192) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15839396016) (lf 85771235328024))) (node (node (node (lf 4630814725) (lf 900819990092513334) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 9150485875051465343020) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399313) (lf 8191246162823429537812) (lf 14027399313) (lf 14027399313)) (lf 3449251)) (node (node (lf 1302667) (lf 1116978477548142616) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 8412670166292385923136) (lf 135802102669463) (lf 135802102669463)) (node (lf 14899888282) (lf 7674737344151785357360) (lf 14899888282) (lf 14899888282)) (lf 3473717)) (node (node (lf 84023517546408279848181766) (lf 7379472334386467536924) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526449) (lf 134703731900490) (lf 12953526449) (lf 12953526449)) (lf 1108012517094375590) (lf 3359079)) (node (node (lf 11208532131) (lf 13422362682) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 5682263784414951669772) (lf 57730333745221) (lf 57730333745221)) (lf 2023651) (lf 125351036649483))) (node (node (node (lf 1122439) (lf 7114014731) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 7305766419586253045782) (lf 51133264076869) (lf 51133264076869)) (lf 3260687)) (node (node (lf 9731940489) (lf 94563771711512) (lf 9731940489) (lf 9731940489)) (node (lf 16644513974) (lf 9371900862525073948744) (lf 16644513974) (lf 16644513974)) (node (lf 17114587343) (lf 936859785516154954) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 10404098780955983101962) (lf 1035913683047759900) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6778593349) (lf 828739306377019400) (lf 6778593349) (lf 6778593349)) (lf 7315742821) (lf 3342703)) (node (node (lf 10773348923200854310916) (lf 13422477384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311039013001) (lf 7453160222693544607756) (lf 119311039013001) (lf 119311039013001)) (lf 8523800631) (lf 954848892238331932)))) (node (node (node (node (lf 548875) (lf 14228217940) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 139653278580836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 7453367388276404027404) (lf 1695823) (lf 1695823)) (lf 1040507)) (node (node (lf 352267) (lf 1035944471588290644) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 9372062982216054931510) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 7969786163542802956324) (lf 52232641372183) (lf 52232641372183)) (lf 3490077)) (node (node (lf 12013723795) (lf 1026930672914726936) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 1144030862041235540) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206660) (lf 936857581124190278) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3178833)) (node (node (lf 846763051944411276) (lf 9371900838335818137628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687883331) (lf 7674593206973476683784) (lf 56630687883331) (lf 56630687883331)) (lf 17114718415) (lf 3539325))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1035922479140782124) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7969786154746709934100) (lf 14966972619) (lf 14966972619)) (lf 140204243271902)) (node (node (lf 647185) (lf 136348770959466) (lf 647185) (lf 647185)) (node (lf 169328146415636) (lf 125351037157434) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426767385) (lf 7674737338654227218470) (lf 66526426767385) (lf 66526426767385)) (lf 3440941)) (node (node (lf 85771907383428) (lf 94568469331996) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 666609718919331852) (lf 1581121) (lf 1581121)) (lf 108203214782563847118798918) (lf 3244383)) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 7969885227341442498568) (lf 48933166964805) (lf 48933166964805)) (lf 974899) (lf 94567328481304))) (node (node (node (lf 13221568645) (lf 1026920777309929483) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 954857686116761644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 972858890352525332) (lf 5839151171) (lf 5839151171)) (lf 3178761)) (node (node (lf 1433735) (lf 475160) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 9371900858127027437632) (lf 135802505322647) (lf 135802505322647)) (node (lf 761941) (lf 909831590682116158) (lf 761941) (lf 761941)) (lf 3408183)) (node (node (lf 86871553228934) (lf 774704904928591900) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570601027) (lf 16443179112) (lf 5570601027) (lf 5570601027)) (lf 66527500755017) (lf 3342697)) (node (node (lf 11476983971) (lf 868410) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 6493920523659648335884) (lf 48933703852041) (lf 48933703852041)) (lf 1859763) (lf 136348502523928))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 900819986804178998) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429731908) (lf 891795196571336726) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3195157)) (node (node (lf 1187977) (lf 100061329932312) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 1117002666804428872) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827033) (lf 118759604682840) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 10671579283) (lf 7379562406379015110684) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853827) (lf 6272559592575707807752) (lf 117111478853827) (lf 117111478853827)) (lf 7315693613) (lf 3252619)) (node (node (lf 125355869642914) (lf 136352864600136) (lf 125355869642914) (lf 125355869642914)) (node (lf 972891882211819656) (lf 6272631652368769122316) (lf 972891882211819656) (lf 972891882211819656)) (lf 17114800375) (lf 85771235967004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 16643981418) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 936825695286984716) (lf 7449747535) (lf 7449747535)) (lf 893021)) (node (node (lf 1400971) (lf 1144030862645379156) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 1144019866924613690) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 855774096133701668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 1026937269984591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372719) (lf 1144040757645852758) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 972891875701358672) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375445)) (node (node (lf 6375596059) (lf 1026906484061798428) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 891813890416492552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960209) (lf 3441023))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 7822284272944942678060) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 972878684514615316) (lf 16040845519) (lf 16040845519)) (lf 1148553160883421374)) (node (node (lf 647199) (lf 774704900767711256) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 139646433312826) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 101166479114282) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421873) (lf 134702523662358) (lf 106115691421873) (lf 106115691421873)) (lf 127008828350631) (lf 3342687)) (node (node (lf 1286289) (lf 109963377180726) (lf 1286289) (lf 1286289)) (node (lf 57729796874311) (lf 909801898499457032) (lf 57729796874311) (lf 57729796874311)) (lf 811091) (lf 109960223064088))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1116987273641639980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 828755799991205910) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 1695919) (lf 704536) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 9371972915721065496640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 1071961177267748926) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 13745439023113) (lf 7822239228152575868956) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 1103500669115629636) (lf 14161584323) (lf 14161584323)) (lf 13282196222757368004680) (lf 3457387)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 7305577262904345001996) (lf 119310502125765) (lf 119310502125765)) (lf 2007269) (lf 10470121500))) (node (node (node (lf 79791760533807327459983364) (lf 954873081494143048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 9371846809433940754486) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429617172) (lf 972859989864153110) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3227927)) (node (node (lf 1712273) (lf 109955995090968) (lf 1712273) (lf 1712273)) (node (lf 11585104749883086422042) (lf 9371972920119112007752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 7674737351848366751806) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 1279038238836817932) (lf 8486367050803601473564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 7674512142180183867400) (lf 117111478853765) (lf 117111478853765)) (lf 15906676909) (lf 3449251)) (node (node (lf 125355869642884) (lf 126458065109076) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 828753600296828940) (lf 113263322349706) (lf 113263322349706)) (lf 17114783927) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 819749695953223724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 7010438369321756573716) (lf 6375989319) (lf 6375989319)) (lf 1941693)) (node (node (lf 80999653353768227677749252) (lf 9329000534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 483379) (lf 1035937872303685690) (lf 483379) (lf 483379)) (node (lf 66526426882133) (lf 882806693175001126) (lf 66526426882133) (lf 66526426882133)) (lf 3326247)) (node (node (lf 46731190542357) (lf 1144030862041055256) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551833775) (lf 1144050653250650218) (lf 140200551833775) (lf 140200551833775)) (lf 1099008066820014244) (lf 3490133)) (node (node (lf 1302683) (lf 11543199788) (lf 1302683) (lf 1302683)) (node (lf 127007486173379) (lf 101164197412872) (lf 127007486173379) (lf 127007486173379)) (lf 15973843152) (lf 9060401163))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 9371810775139363586092) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448521) (lf 7674728321559367811092) (lf 14027448521) (lf 14027448521)) (lf 3260675)) (node (node (lf 1187975) (lf 85767678558232) (lf 1187975) (lf 1187975)) (node (lf 101717107957911) (lf 8412616123096857378880) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005387) (lf 855785096081817648) (lf 14967005387) (lf 14967005387)) (lf 3326257)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575601) (lf 134702523826218) (lf 12953575601) (lf 12953575601)) (lf 135805189808295) (lf 3424613)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 8191327221019652587528) (lf 57729259986953) (lf 57729259986953)) (lf 2023669) (lf 116557561364504))) (node (node (node (lf 73735) (lf 116553870163979) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1144008871808679980) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 972878684648833046) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 5435957261) (lf 16643981336) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 8412670170690432434248) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382309134366) (lf 936857586492899398) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522875)) (node (node (lf 1261056275853262868) (lf 900805692213379100) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15235342531) (lf 134703462809670) (lf 15235342531) (lf 15235342531)) (lf 109412288176133265261609002) (lf 3244399)) (node (node (lf 6778298403) (lf 12885770304) (lf 6778298403) (lf 6778298403)) (node (lf 119310502125705) (lf 8191020978444014092300) (lf 119310502125705) (lf 119310502125705)) (lf 8121147479) (lf 85765799510027))) (node (node (node (lf 79174032212100) (lf 1035937874518523976) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 9150539923744552026166) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 7231889373497756303386) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3408153)) (node (node (lf 1812111379) (lf 900825483422728216) (lf 1812111379) (lf 1812111379)) (node (lf 105565801250972) (lf 1026937269984608340) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504023779) (lf 8191246189211708604484) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 10537361557) (lf 900805693153017884) (lf 10537361557) (lf 10537361557)) (node (lf 954873085387358340) (lf 828744803935240200) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826438324303) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 15301640278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730061) (lf 7969786150348663422988) (lf 5033730061) (lf 5033730061)) (lf 206716307161192) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p26205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199e3b1873109b502ee33380ba9b7301240338db89cdb01346a44d67809a359a735c0491acd39a607c842701b1399e07c8e658852036203fc025003e01fa6cdc14d003a366a043c04f010d398e06c8029029d19c63b186709cc303d406c4e5f81ea394a72ecdbf0c9d1c3e1a8870e8d2b1a5405d4dad84ca36b2699c4d31a65396e37b87018f021c0272cc09704e20362330c05f017619843bf864f00f2001c0fb4e57852a03626e7c0bb1b9e051272ac2cd0659394e035827301b1393e0ca808d1c9d394615a8db69c9f040c726c2b51bd5392e28581f08cd302ec33487350eca1612720c0e108323902723c41100be0d447234e4980be391e1dc83949c8b038420f85271c81199605d86650ca601e2335c66b0175390e31283148e1f156c1fa46f58e1e1bd2720c3bf0c7b017c31e4e3f8cc202ea71ec3d1087507de0fb81fe8edb1e1c3b685bc9c770c144d9470f8efe1c3c21d4e3980be00f403a4e378ca61aea71ac05f007e0f2c03b4dd78c4a16126dbc05f1bae1cd434e81fd0022001c6db4dd780be195c33d8dd68d2b1a5410043138c4a0c4a371c7630dc51a9e39a86a69c6704147174e3184ee1652710c1c91c41054603481509c5f01a40d7814e9c5701a40828e2a9c5b01a4715c1a1029d1bfe37386fe9c5337dc713cd931be1198e33180ba9b7b0bb405d8dbd02c938961a382ea9c4709dc2cf4e03812e380a19ace050669388604b82350445371e0e38dc69c3f17ec1734e1b80be037470d4e1d8bf60baa70dc09f00ee194c32e4e198206050a10bc2ed042d385e17582d69b4b01ac6d24e1584ea0ca2709c08f042d384618283309b2f066c0cc8d9705e6383e3ca86d78f0e1b5a706cdf7053e3652705c34705ad38261a382d4874301b421383530741381e0758245053138163ba86ec9c07073c13c8224918b231408e81231315231648d81251189190639a86409c0309cc1044dff8bfe37f630c87730f0e1e126fdc0670096366a6fcc069020a0542324c6490e3d36961398da49bef176c2ff4d8b8cee1a8a36acd8b0da91dd63bb87749beb19a405d47198f0e1c626f9c29f05592ac62a58ab09be30a7c1554def854a0c4417940a181d202823c8c7930f22365a337c66f0f0219426f6c42b01b137a614f8de88d331dbc34c46538ede194a0a9c06902a5376e0318dda9bd7018405d8dcf029137a61558d8305e5379e3c986d49bcb0aac6f1cd930bfd029604980a49bc31a8435c828a9bbf012c0404ddb807601d232dc7810cb537366d4828a9a6716f430c8d330ed519363268d969b931e0435046959b9a1a62321c0631bb518e634a869d0c72190c32786fd1b911be633280ba8c7b02ec33086650c7218f432786f91b93372403c4ddd8ede1be26edc1c503fd37661a8848f0735375e03a80050285375607b85a28d731e0435c4dd38132374621280d88cef1dbc33b4dcf8cee37363b786648d7b190c35e4dcb89e2168a6e4c009072902860498189014119ce3bf86729b4f01d405d8da70c9d371e13f806b05820822344c7630d11371604980a29b6736cc34a4dc38326050a6e0c77f0d291a163c086849b7f1dfc37a4dbd8d0a1e043314dbb81820a626dcc0e700fd19e633c87630d3536de0a180751b6b19cc6d9c77f0c9d36c63c0866e9b5f190c34e47538f0e1d4a0fbc69d0176190c33441ef83de007c0fb4dad838a07f26d5c2891b5302ec35b8da78efe1982050c051014136960e382089b4711f409a4da180da0d4c1d24d9f8042367601981ec9a73013c69c464d8f2219343c1c7830c31366e077807e9a53176c6944327886613d2192c32701a60c92369c5890c61192e32586d29b07360c36a41d183a2074c2e946078baa12e43034d9988e21c7c30086498c921dea6cbc5db0d8935fe6bf86d49b2b0ab46c9c7730d871e1c3614d918ee618026c7c5f30baa0b7c3044d8d8be6175416f860a8397072c01a462b8bce18aa6c5c64d0dd20cca6c4c3330572361e37486cd8f261b32362c60f0c55191e36283330c8e1bb26c2c7911b071e4c36041cd855a18640e686c49b03050415c471b8eee1c6a340c6490d0135fe3c987709afb03d414c4d7b8baa181a6bcc4931aef1c5c391c7930e45142628485d29aeb1a346b9c7770d890a4614b829101b1142601780310a11087613d821c9ae309e410f4d6f893a35b6226846e9ad70074018837e9ad3072411e821c9acf019c078807e9acb35945dc83b7175d35966af8bbd07762eb2000c0070002097c0ff8d6385161a543bf86b69ac30be43104d5f879a0ed45d94d5d80da0e82040c06701de02026adc009000a000420983b509160e4c0a28d598df6355e3b186789aab032c06880349aa7186439f81cd8eee1e220e5c1cb039a174a6a8c06d085a0e826a7c06701ee0f9c0404d4d81de06840de4d4b886e03626a4c0ef1a8f019c03f4d4581de350e03383e50101183625d860c9a8317543064d3f80ce03c40414d3d884e01b41ea8353074534ee033842707ba0e8a69cc06701e60f8c0404d37884e0f741d04d358c320cc43c287870dd534ce3c987829a6309f41104d2f8bfe1444696c7730e7b1e1c39e4d2b8a7a346a21ec43d088a0362694c5ff0c52349e3b88d258f261e42691c5df094e1802690c5e10c01116622b84590069347e2d782aa9a3b184c152830305e1346e0e782790421) (q (ReplayFast.packedGroup 6 0x3c9679086d91ae637ca791c5bb0559366624f8d989e4302340478f048e0f1d443834f1f86c611fa78ec5db0c013c6e13d83289e33140c28080349e2f11542624e57851e395a78ac5910b1e06ca789c59101b13c467028332836706dc0d980d882f704940bd4f0f8d6a08ca786c49f1e053c2e18083328d17379c3454f098c3216a43004f079bfa17f2782c29f05ed3bfe048808f1dfd3c0e6fe86009e031dd43004eff89f6158277ec0630dfa37746d786f9001a07fa77dc091083a1ce277cc09301d2036277bc01d03d93bd61a983d71ab93bce02a8dc49de30bb418a4eef86a20efc776c3951cba01e2775c1a51ccb03dc732477f80c2123c3bf8d5902913ba62eb81f29dcf00fc07083cb00f13b9608681509dc7066415a81429dc3041c0cf817f02e13b7e0b8811509893b7602a80a487cf0f9c0424edb8b32188229cc48902910afe1ed8151057e3a82299c5330a72174a76cc0f51db10b1e30f859e857f0afc163835f86be0d742e94dbd811e099c6de4db39b6607fa70cc2b51c3219e40fe4ed980a239a20c6c18d0b390d161a286209daf09240524ed59a92068400e814e9da7163c3174ed184ea03d419f82989d9f36cc0fe4ecd8c9e105439c4ecb80d206b406c4ec98566054a763c3cf00ee3b1632c8ec38e2610ea760c01d1a8d3a2e13281c5011e018c37c86991d153afe13b82989cdf01a47374ebd81a606f275dc4f90a293ae613486f88b3b16743104eb78032371275ac0511b893ac607580531d613ace17e857504ad399e13a81b11ccd3ac612280a49a9706c46a54eaf86960e4a756c05b06fd39de0d680691ced0b3e267861885970b3c16585d29d5710cc1d44ea984be14942c04d4b8506352a753c433074d3a961a984331ab93a8e14f82f09d43109c6ae424d828a355c31f424b849a092c3104e9f9bce1e0a74ec3531ab93a6e39c866b0c9e1bfc03c8e9980120e4a74bc5d50c413a5630f85a69d27097c2928d639ac607fa2abc1ff0d2e1a7c37986ff0e9e0db41cb849f0aad3a4624781489d1f11ac0944e7f9cfe0c8a338c6710c7d3a361a983a89d1707f4744c2b306453a1e29083a89d0b014c6e24e838b7a1b02740c04d1a8d39fe141862e9cfb0d2c1ca4e7b867a0b82734c1891b89393e0248dc49c93110c2d34e458506094e21a80d8849f094c30f824e9c8318b4141832a9c7f03a4052479384ba1e4a70dc32f064537be07680a49bd318646f0c6ef066537660c6862086b30d641ab85d29baf065c39c4d9780a609340524d5f8d9a1b02694c25d0452070c3c9cde104311e3e0258d4685b719146b98df0814701440c480a285a70b4c2e582da8f1b108c6eb41f780c607da34ac0630d291e2e0488e408f13097c72247878326365a31cc0650c71085e04782168e1f0244387478184d6393a3bfc41b1bb11936307864c8eef022c70d476f8c1e34a23b5c06d1cd11da62098e488ecf184c6f447658c2637ba315c60f0c551d8e1e78d5e8c1b1754306407980be01e203ac05f00e901ee02f807a80ef017c03b407d80be01f22b1c6110ac5158630885608abf18442af455d8c2215720b2c08d02c907f603181fc8433023c10c4167811a059a0b4c08d02d10e5e0328396872b01941ca409f8116027a1c9c06507250e6e032839a873301941cc420380c6080a0ffc06303fd08060318200829301840a4414580c205120a3c061028d050e03081428437023c10d43f581220fd2313c60f0c4d0bc630982f085ef184c17b42f58c260bd2179c61305e518a630786288da31ddc368473f8eee1cfa3aec7870ed51c263c387088d5b1e1c356474b8ede1d2a39cc77f1c7d1bc63bf875c8ddf1bc437746df8de21b7a365c6f10d951ad637886b48d231bc434847258e721c9238fc7390e3d1c3639c870c8d1f1ce434747578ed21d5a3a4c7690e911c2e3b4870a8e831da43a045bd8f2616f23a8c7930ea11d1e3c987468dcf1b9c3b3474f8dce1d3a39bc6e70e6d1cae373872a8e271b9c38947358e6a1d923a6c7350e991a4e39a869288a71d8c22947318ec61cc2394c7630e5118ee3c0863a8de71e0437946198f1e18623c2c78d0c311dae3c286188e2b1e2c30c46458f1218622dec76b0b79114e38a8452802f191400b463f8c7e005a31dc63b002d36b60318dac9b87040c0308dc29c0301ac7004d71812e35c210ec097043935a604b8d689a6f01b469b40a9812602a228cc5d70a3134ae0358d2a841301ac10443f781320fda108c06b04210836035820c841701ac105420f80d6083a112c0970449087e04b821e8443025c1104223812e088a240c5d909010e8e03683a282ab01a40aa408580ce0212053c093014d053e034814e8a2f175c28b451f8bae147a28dc5d70a3514762eb851c890b1764242447f8bb211fa241c5d90905020e03380828c131754304460b8baa182a0b8c09502e10e9603683a4874f01b41d34e798be235ea6a8c35b1aa134fe0268d3e9a8b013c6a24d1b80d6346a73bc2831bd91ac63b486b09bb703846ed4e7585f209426cdc1a102a51ae603481a11b351a8635c86a09c33065403182b51c31028e04980e901450ea603683a88dcb1cd43724705833236da34ec6e70e091a0e3bf86828c83005c320869c9ce700c41c24e71812a06ac733414d80d60684161814c9cdf068406c41f1838e07c2698c0971a61) (ReplayFast.packedGroup 6 0x80c33c81489fc7008c00c81349fc3055c62e4fdf824622227eec6ef0f3131d636182ac8fc70efc63a47a38fc61e8a7e0cfc11be53f6e3e487b7071a1f023fdc7a9102205043fd4fd980da01ac2c485489faf01b403584ff0a8d3eee30e8fba9f8b007c1044fbd84be07da31cc63903fd3eb60d3814e9e8b0d2c1d783929d3f0704739c26d03fd398e21a83a29cab09fc72a4e43818a030c31685949b6717dc3184d7783a20822639c19d04de390a638c1930206052262bc061033637d2615c265040530660cc81488d5307140ff8c190d3d086610c86a918331b9c2c04bf988620d841fb4be982c60fcc26448b18ea21b02457c8af1182048c4c348af823a049448b47a38f4604943dd47e3823a048c3f1489f80d2398a44dc06b041600ac06c48938ee61cf42874857894e05045f48c7307f631c2429c5ef1af521462c485f50c5d212e2ee85fc906f15b441b48419f960ab241fc4fb0a1d16b62d685af1f8920ee2fb83190c6520de1b385510a1d20ce22a84f109e6131c7708f3a905f068c7b748278bb617f23fac4ff0a2d1c5628c851700b63d12385c571013a1c54385840c8fdf0dc41bc80348fd3007473947db86120cca3e6c05501511ebe5c58c9f076632823d3cc991946156c65647859f72032a326cdb300f1032e3ff8c190f0a06e432687a710661ebc30580cb10751ebe3ed8099012a12dc41787af089a35dc26a84c88197032c06480c70be217bc41b8595065a21042bd831119ad1e9e60c81b91f7a1f343f487ef042a025c3d3814118ad1f3660c88270fea085404c8095113e211426484cb112613542258d770f99209e1888845013202545b984c90996229444d84d5089635dc3ea47f58192031c04b8cb516e60cb23f8c4d1023e3f1a326c1b90c9a306441f87f1013a1fd410a88ae8feb024c04b8bf88da717d436947e78132025426447dd8bde18223ebc5f10c111e1632687d710ad1c9604c80950992132c2e484ef0c1519363098099012a209c0dc864d1f5a1f74422884b09a22dcc26484cb109a216c26a844b0b9217342ef849f0f0a1e0c3ae87251a4a1dcc24986270bfa0e2429185790a822142326c845104e30640dc87e70c9a1fd426982a503ae0c445b9889a8feb08542b582a5012600a400d809709a23a7c5fc8175026230aa326c893104e06e43f38099012a13442b88b73099222c4429864c8fcf1f9c15284cf0fde075c1888b730fe9222e2678f028c9b135432647858c261dec3c28d211f59209e7de8827108a1ebc15280290036025c04a882f026a048c15686c10d9a222c4194fd582463f4e1568fd18d961df43004fcf8126006c04b802b03e6095a7e6c4b508fd3f2e3a086c69f730be4049809705263ee27e4c29d023a0ab27dfc29d0559360627d851098331f5c1734b738132025427184c88faf06e43eb488b854a2dca422c099012a3efa3ebc7d70052006c0978f4e8faf21843eb88450f661f74425829f055a1b2438f84d11f8e2132430c861023a04943df48618f4e048c3f347d790c2133c3eb48618052006c0978fbd012e02543df8861054a0ab436086cd11162dce2f6814118320ae23ebc7d716e61ffa60ccc1b05da306260fc5ed1b012dce014801b025e032405e8d471f7a031c04c80950992132c26a844b09c60cb43d582a51aee229415683110d92307c5b9871f02b611c27e3c44d094211c26bbc4d10bda0504250811f092a35dc2384fc588e23f0e1568fc18d961c827dfc45509953ef6063802902a93a7e3098e9f05ed3eee77482569f7315d412a4fb78ad6085417b855f0eae1b6a7dac7150e82143a429c853062222c2777c4191ddd3ece12b8fb1803600ac0f94faf8c261d720ebc61303ad192e15c864b0ef93eb62b588529f57357c15c4d898bc20a941818d889f533cf42374fa784f2073c1054fa5879614344f44fa39c6a36d40a14f9d84e63e727d0c9f506ce27920ebc56b042a1e0c6f382f083ab07540eb85d29f3f023c12e8df49f3b071c1054f9b9bde0bf46e24e5b88320d441cd8e5b07e93e6607a834705313e5e048841b0e713e56135819d0df13e4e075823901493e4607a8f8f834603627c6c0f51f17069406c4f89886a0e9a725c2271c953e1e0d18275067e0c8a3c8c7910ee13e1669685fe9f0713ec28a4f8187f63dfe1fc8bd49efb37f46904f7b97ba056c5e24f7981ee03a45ed4f778ab634a27bac53d042105960c9810302c93dce13a82989d1f01147474f718ab6160a7b7c09704f60362337c3c908d619bc03b4f6d81fa040c5e3466f8cde04a27b5c57501493da631d86509b9f01846e74f6780b600d27b2c5051c2717e42e946a184ba0a243508e129ec7108429183949e9b10b47a64f61835209ec1914f5f84923d7607580a49eb735cc37647478622348469386c48e771d1c39d4f598be618227abc10702e104ce09c801d02653d562e685169ea713841fb4f5188aa11fa7a7c4b71e753d361ad83a29e9715cc2d34f498ae618827a3c5d5070f0bf42ba862086fb0df401083869e8b0d541bf4f439af63d062e385189e7f0a7436582aa9e7b1c7c3c24f3b88aa120279cc5671dfd3cde38c873d0a1e16dc2374f35899e0dac2054f3388aa120a798c30505e93cbe0ed82aa9e5b0dd42424f2b853a0c2415c4f298e2a1d5c2b04f278b9a146428b805b06ae0dfa355c7510d55))) (q (q (ReplayFast.packedGroup 6 0xefc1de8d1896bf0f1c5af805d02b240325afc05d16f62d7c02e806709e22ddc5df4b5f80ce01741e3811916be2e9c1d68bb909e212145df848f1fbd2e4e0c184c896db0f1c0338b6d17262e740ab815917352e765c9805d00d2019c5bf83bd18bd2e4e1e38b6d00ce01740348b9316fe0ee42798fe09727019c5b683c702ae13cc5ce4b6d96da019c5c98b9d9fea2e625c9cb6d00ba019c27984f117362e7424387c096db01741df83b900da33842798cec8ec7066c247814480bb2db43b1806d00ba338c1e884f319bd017602e8b6d97262d7e1e381190756009c00c8b9080bb0f1c3b184f316be033c066806d00d62db40ab879b17420cf4277805d07a232bc6638d0d04be03840cd8e891b6d01760ab806d00d601746588d0f1992345412f80e31bb6066c7664ba196da01b40358ba11962343c6648cf904be038c8004ba180da01ac1e88caf198e33dc12f80e120012db6036806916d92e4e3b1806d178613cc5d84b5f97422d7c5c94ba1875601b45d084f31ffa2ec662383c50796343a5d0c3ab00da35925c9c347019e033405f81bd0c420bf47cc4b81819a02fc6ec81bc96bf0eac0368cff16be0f2c5a94b6d98d60f44637479f860a404a3b1c06d00ce0f1c5cb87630f3d2c96311832a8f3f01b40338b25175e13cc0348b8116da03f43cf8b8d83720baa3cfc06b00da019c5c680691702033405f84ef037a2ec41a3833d09e6066c5c98ba1175a097c07282b5082a1e7c6f54b2580ce01b40348b8102b21f023b1c06700da34045d68b250ec62eba5c8cf3b06fd2da6020817502512c96033806d1a022eb40348b81172e2c946828141027e13bc5d88b6d1fc618842ba841500d601b40338b8d16d22e4412f826d172616645da4b919b9e01ac0368067171a033c02e80250df21a646d68b909b9f033c0368067004a023c5c8c21f17212da605f806d00ce006406f80a516d12db61d58027003212dc1bf8b6c9a0b3404682806d00ce2e5c5928dcf0c423f8e1a182ea9b9f0eac03680671b9e3ff45d14dcf86c62db2682c4b70f760eac0368067004e00641bf836517453406033806d00d22e0427884f3176212245d74b758b9a120a5b6c06d00ce2db46808ba296db31345d583ad17790f1e5ba8b6d078e313e0368067189e2e8c2798d01975a0f0c5d94c4f80ce313c2798c4d1755313e27983b1075a4042626c3b720152dd662683cb078a2dd41e3806d09e6343a626cb7516da01b46278c4799f60f446804b7d8ae61fd25bbc48f0f812dd61df83b907662db41e384f31a0d2db61e38b770756009c00c8b7506fe11f45b683b9077e13cc6264b6d80ce0eac013801906fe11f40348b7d16d92dd60368067189e34146218c4716e9344e0c08dc49a0b34141e34d09842a3472636c6cb0561313e27983c696bb177c30043c787560f1c5ae83b3077e0ef480a8d09189e3ff4807862096bb0f1c036806916ba31b41e98c6e96bb0f1c5bb8d1316b931166ca85fe96bb0eac0368c4516ba403c3108d659ffa2f0a68bc0e104be1ce46e7864f000a01d2689c48910210f1e5bb806d00ce0f1c5d78069170a2df62478810878f2df480783ab078e3ff41d583c719fe18821e3c06d00ce3f8c1dd83c717452df6036806716f934461a1862096fb2dd45bc83bb16f92dee03680671a2235945bd83b517792f0e5e18cfd07a634025e1c3c90796344a5d4c3b3077e0ef46844b7b80da019c6b28bc096ef2ddc5d48bc316f6403c68b5017838a07da68bc3ab07660ef468b901599fe2d5a68bc3bd077e0ecc1d586211ffa3422688c3bd077e0ee468b4b7b97522f0c0368b7b17522f0c2788d108c8709943214d1180da34441e98d14a00306647284bc397522ddc1d5806d00ce2f0c80a8baf175a0f048008ba2a02b019c1d5901517720eb48008ba6a02b019c1d583b5075e40045d250138f2237da800d001201f008c00c818b025d2f0e5d484f117853f8e036806717660ebc5d54da38d3207fa67fc027003217642eb83829787019c0368bb1177e0eec5e14ba996ee01b40338cff1b4613b45d88bc3076234145d44da396ee33fc7f1900f20260eb401180191b46019c5d5501396ee33fc7f1900f2023019c5de500f80ce0edc1d88d0517493f8e67f8b7700da019c5d68fe3078634145d14fe399fe019c0368bb299ff01b467f83c5076613cc2778d0c99ff33fc5bb4fd19fa237ca682c47d1fc533fe01180191b4601b468283b909de33fa682c4f309de3412628c5af055931263618fbe96f72dec1e783d11a252dee68583d31a1d2dde036806716ee2dd45bd8c43188f0f446244b7b96ee019c0368b75188e31241e984ed18892dde5bb83b9077e0ef46278c4d09da31425bbc06716f6019c5bb500d89161f025bbc4ef09e22de41da8b76a0170ec45d2500989f6159c288500789fe1462802c4f90a1d400e1358e508a931b0c15845458a92171c2a24ce199c20f4c1de8ce299c333841df8cee9d6f02fc75b5001804e00641c08f498bae3d227ffc5db0c4d3ff601380190ae60e027ecc5f51fb10346068802707ed3fee3b98ff98d860aaa7fbc6471be53fd60368067172e0edc5cf4eed802a001c7764ff380da01a40338b87076e2e027f8c5730a2d3fbe37986509fdb15dc3104feb824611da0fdce390c9e07ec39c4e839d060aaa7f4cfcb05553f9e71b828a9fcb) (ReplayFast.packedGroup 6 0x169280fc1e3203b0a741554c6d98da18625c7d0070a8a16945c78da4a03340641fb4b9d806600845ce501981ae031480c501b8886167a79fcf3f0c3129662b6857114b1406614c8e54973b0d841aa8b9ca02b049477f501189a625c2797c29d1e5d403e7e582ae88eb1d0c3a286cb0e3e11d4157500d8a96212a805c42509e93bfe2d68efea003176c2ef89949ddb0c2477644758b7611d256ac5df15a9364e6c985fc9e1f3c3c1fb4ffd86aa35541fb4e55884a39527fac42507ed3fce2a585fe8b671b24365871f0c3216cc23a4fe38ada03427f0c35b1fbf10b41fb4fdb87d2013c1f74de19bc21e627ebc29d1ff53ef62a78a089f7715243004f018db2176c7804f1f89363c7a7d6c3031bf9220e01388829f370c246fe4f958062008409a4f9182320ab27c1c12305590cd619a86009eeb0bac59d4f6b8bce0c243144f3d8bc217fa76bc61109fa17743b68ed69e530c146fb8d7f1d453c8e38f87429e1f0d841aa85169b9f373c3cb4f059b0a18a277fc6011de31dcc36187191a093bb63238fbe9acb183c6b24ed78ee617fa628c75d0c8a1dcc6b98c510bfd3b3679e84749d6f35cc15848c9824a048c46445498a921dca744c5ef1da539ce01081f29cab10c42d14d99889a36626c1cf051b0637c23c8c7910c01393e1c6852e8ac713f42bd85629b33177c6cc4e418d960ab270cc6cb1f7d37f67888d209bb707ac28e4dcf8eea37da6decd73055935c60cf81bc9ad3067c06c4d658eba1dcc6fb48278c1e1d743b988269a33176c6974d159aea0ac243ac02710e934362f786329a0318442b38d009a0b3c8c2384d0189f63ca267fc60f0bb63c0a67ccdfd0c0533861718b4a8e17134c38547478bce1d1a663c1951b7903462a580d09917186c7dd4c8381de0212640c0e5051931fe0318f9498f7105426e477f83361dfa63cc2671de131361358e188f0f183c3c347d18ace1f425d0c43917412da607f8b6897870efc6264ba997522f0a5f9c19702d114e60cd853897df03b47b54beb84ea3e4210bc267042d1c3e20c870e8eef00e43bb4b898ace3e0a453c1ad1ca920f60868fac90730a047ba4831861218aa415c1b11c811f660768f9a8d6703b476b440984f635a210fc08b011e1fb43ec8cc70fd502ae35980ab011602442ba8573107a07bc5f940b387ee11541aa8482815702ac359808b011e15d42b981ef01662fba055c0ab0aea2d7c204821f01ae09f41fb835b1055087e5af821f00660fdc218842d105718442b28091011e151441588188e1b14ac31c46b38d6603a42ba88308d671c3406283f7006600842ba882d015215cc0fa86b28e1b15d405380a5003e008402983f701ae087c359c08d011e15cc059818118f110262b280910116023c41c8573114e078c11986b30e1a102c204836b06ce10e44488cc9110120b606180c5043e12e601983f681571594048808b011e02ac41c8573114e078c11986af0d6635cc386840b06c60dac448845519c102ae2b2808b011e1844055882d1712076c30c8f0f09712e260478091191620f62b98575016520b60558575107a030c10f801f039215cc048808b105a02cc5f9482d8ae60234048882d015120f62ba80ab0ae620c40f7808b01222fcc2b980b2906b10dc13e80d8906315cc0468091014e0294029882d830231ec059c81503c61fda055c5750c221594055800f000602cc04680910116023c21783f7006600841aa835b0986088c5f58c7f190202946f780e719062e241d680790c9e36fc1ca882b89fa3ca23acc4331de912e62b28091011615d42b988351dfe1d543ac87750e1a102c1b1836b06ce20b4415845508fe1eb425c88311a4620f241cc575107133de0f182328c9319246914ce1890604641584cc9896a13d2663ceff03c63c3c3ad4cb182463f1a657c4b51ea131de18c8db298df09cc1074c6b805e00740f94c4f8b9e151a623c5d105b130ae1a3888e872f0d2c1cb4bbf81da029a31cceed0c712eee0e28c2a976f015c09b4bb599d233cc2ad8cb68fa30dac7c147bf8fa21efc24f87c2963b17a42ef85e516392e861dc8bb0971f17e427f8540970f2b7c0928980970b070413581fc9707039c7274b8188aa131a5b6c50700692d7e0e78d70913b24bc0f1893c912715d414c488f81ea06f41c382988fc709cc10546059ac206f2248c0211ab90f1e2b6850e81a3177427c88930bfd01762958e72804f01a4068802700ba0f1c1de83bf18ed0f1e0348067170a0eec5c340d189e6009c068806900ce3fcc5c140d180ba009c03483b90fc5009e02e80d107660ee41df80271a0e13cc5af40d1804e313c5af402781a22d7c5b6805d078e12440ab8b81004e01ac03384f3171e149c277889d091e2eea013c3ab1ffa055c1d58605096e33fc01380190c420e047eb85f906860b92302c02700320e0c4478fd70c0a12f2447c06b00ce2e04447852709e62e3a447c123111d2e0603384f3177912465af849b00ba0eac036806b004e00641bf8381096e1f047ed87cf091e12442a28fd70af217d43e986278c4e349c3004b6b83823ef2068c0d1075601741db83b919fe019c013801907022dac05f80191d6e02940dc85771701034602e80d1076e0ee403383fb176d2e760f6851c96f70acc7b04b258b0a0cec5924b778e3211ba5afc05d16f601745af83c702ae13c43e0848f00ba)) (q (ReplayFast.packedGroup 6 0x2ada647d0591e050b6e30982da991b0c141988df117ff08a475141d793a2285c18281d697fb02648824bf597ea32cc5ff822d191d2fd65fa8229045e2ff25facbf50456323288cc30505e5445e26789c8a22b15cc72a8b9ca22701340405111817a032414c4dcf8a9e28520b6c16d1b9d443e1388220973b2e741fb510781ae441a886c57316fa367480350e5809e02026ddc0d31b753dce8728f72a217439c75f51098ae61462883c0c505313bde0178ef6a20b0d5401a510381fa0512880c29304b143fe2d084411e5543f61bf85010a3143ee13d82248c8f191c1554b15963a2c52794c33104523ca287cc27f04153cae141859482d705ac0d081169573179c7954a8f95720c0c54750f7860a0cca87ac2ed119d43ce17e8620a1e30ec45d750ef88ba05b486284c5098e0fdc0b68d549abf40746af8f2aa1ab0c1486a50d3a1a6268a325c5db0c963c72876c5c920e129ae2fc8def0ba529965328a6a961f15a458750e1860a29824f1c9c313a60c0c4f14e3ba1c238ec4da50eb85b243a608885d2a1cb030c06083289ebb285c10a89d0945f015486e8f5d145d434e86989ae945f43745178f4aa1a7153c4d5479f8f3e189a6f7c2a721c928ee03580cf21a528be02a8dee8f3f28ec3cf8a2f0af628c251dca3b1479439e06180c50b2943961548034a1c728144f3854f1401438618483111389437e0138808a12f0a041054e0f8bb6425a68bc0d30b29189e2ed8626952b018c68b4a6b952a0c4453542f5860a1b1470782f4a1bb0bf47a449039202240a86dc459006a04ac2404a6586120c1453241098212042c2e950d985520b5286bc1a3065136166c28f6aa1ab191c6f850d380d2033419482d2a0ff177c5034dcf88ba131a58bc2eb20fd2c162ff8df720b12b4e2ee8b16959b127c44549099b9e3ffa24ec90915a612ac24e892892132c1c48f84a515cd240e4848acc9203240424f8901095a240a569caf10942244a562c45b07ed246e48d849f095a2492480cac5094e2402488cb05122212ac2508aee92132b4c2508908922b12a4257891491cf434c52184af11cd434e25184a711c53a0e2f08e8296072c0c24f84ad11cd2c0e52484a711c9246e58184a71235434686884a9093e290a868ca4909462902867cabb09462b12866c44b0ed92c16582891d094a2b92488c911093a249a474ca5114ae128447450cb957a299c0a088fea1930fbc7ed8d46906f13ec41b4ff983c63fe2863cdfb07d52c562f18b14a18b3d4c26550c389ea165c31750c189ea139c0d9455d89f6157285fc44307dd42f62678cfea177135441850b98bf2150a85bc60f0c222c3a85ac1b905c142ce1708608a0f7006c09a907aa163078c4d250af8be64092856cfdd0c5142ae1848de11ed541a62f89024a0bb139c31a4f159e2a18ba807c29d20ba3df25c4c1e3201e2e2282ec49b20ba120278fd0690a212db62828b6c8f23176c3c84e8383c615bc741844b03c6178414e82ab0d8e1b2c3a0877d0a2a3c7c3004fe99fd22e22852c73f1ae60ac415581190b72429424150a98b1221442d08e670b3d40b607282631b9936462f08d9088cf40b4233846920a53cfe3088f3e9d070a747414f83853a3e0a853c1e3136142961b18514a14720c46c2cd85203928ee2bd8a3a9d6f13ec2af423383c63adc1194d8183c63fa46c050a19eb60ab284fc6c30cfd094e0368252802f1cdc00b4a598ad2296284eca7b122e050457f509b86be0ea27e1c1231f8542661408d76a12f18046938628a12b38fc02a818e9b3b016c6ce837ea057048c8154b1f8c1e184458f50938b1e10fc2cf4f0d8bbe3c32848c573200d423e0ed851aa11b0d8c845c5730a3d42262b88569149d38fe71f818ea0f3007c019837e9c27175c27f8e129e133c2436590790555421e4fb854f13c942162f085dd14f9420e14e85e1056d420601387b6998335742a2470598be329c5cd8cc1186e334c13582b502ae0384382507f829e0b4a83ec42f086240a283dc0950126063a784c77d1e1141e62da85af1e0541de1aa83f6a0eb15a42b88a5ea0db112c2dd906ca0e715cc74b50718a8e150c837c4351ab941b67c884829d6f3adc357506b89fe146a52ec0d114b936f66de85a90b6a3f4a7fccdf71a5f34bc3b985b91ff141a62d78fe8a0cf04747dd4f0f884a3c3a831c56f20c5253e4cb856f129d3bb608e8eeca0cb09cc2d0506383c63cfa830c5f90a0e174a2d1c0eb0b45417e0f189aea0bb04640e6505b8aa2275282cc5dd0bbe2c5a827cd730e7e0abc82785149a5b34b42fe505788aa11fc79d835500b20e0282ac1191f7d40662b990189b7b3c0c32285af1b79414e8188b88a0a3159c2b5894ca09f0d8c08c8482a09b115402d805709052e762b98b9ca09715cc2cf50498b3e224c2d250478b1a06ca7c2c5671f0a20fa822c56f0eb9410e2ba859ea083078c4d0503f824611c268fc6cb1a3d40f62ee8f029b230a743b68d909e6f0dac79b503b891e2f7a81cc4430b4940de7e18476a06b0a7444e82aaa0671d3437e4475824a134423a8b888bd70a742f585bc9c9f13f42bd8e4ea0633f2c1584e239c46169a718ce310b4d40be0f18fd79fae3482816c6010ee61cf43618b8908da0ac2815cfc3196140a62f7862ea04f17ac2a58dfea0332e7480c5025897635ea7f9c5dd1fe5408e2bc9021850e) (ReplayFast.packedGroup 6 0x134c3ae4e41907e3e143a285af1c8134b6696883e9bb715dc1bd8ddaa15b0c1485690f682370a8c08d82aca34f0dac41f48b98bb223b409288b8a34b15b46974e379c6e0a326f1c5e11bc640728d1c5b9055546866df87269cbb3974899518b8ade462a8cfc64f00e946760719018a3370724871498d824626328cccc8f0b3d465e2568920a32b17542ec88d713e612b45025193888e169a8c8c58d1bd9463e2c685a099030394640500b853e085417b4c6fa01631bc2d04c639956318c15a8cd4a31b13440e650f38bb243ca875c2d505b206b4875814ea317078c6974d79871235e28c4c5770a31323e21b8c8ea30f0a841565185851238e27fcc5db0ade3fe28c1c5d90c41039e02480e6a303016423f4d799ada11346bc517f86220a94178410b820e042c263517d999a149c64e517b84d60802386c4210e1945e606e8078a2ef09f41125175884e0e9a8b9cc8d0c650f1e1b383c69fbb16ec24b47db9fba1f6a8b8c0f709e945be25b8d7aa2db0084041516b807a01da8b4c20f04160b140e851678072027a8b2c1030289458e0818166851338dc1445161891612c28afc3d50741457601c8076a2b717842ef8a6ea2b3109483b515782e2454e00e9152a2ab0a941794da98af20b1a640c2631b523202350c1c304521a828a9c031070136ae047825d045236aa8a8c25d0519453e65082b519990f9e07983e6a29b073c13c82089d3f10b41ad83a88e9f149474f869f0e9e15528a5cefd072a003e0079149802a07da8a3c3551ea50aee0308063057539d62ba8e74a28b138c263500b8502083a63ac12318e93c7e270900b098934be69785ab1e3d34be69785fea28704942688efe9fcf03847f38078a28316242a0507180b641c410281ec9607046424043618b9a131c26583611ea523a658188e88e5b13640b386850e5944fe22c847e83c307846f8513d89a6359267cc4d319f1438e02d8bfc9abf127c8718f1c8bcf179c6af4ce38a5614946714b198ada2c626e8c19f012a03dc6e8513b833e05c2332c05f0cc912e613e8431097208923fcc0970126093c3fc5139833612248815137883e3d1289ac09704f20362899c41906a20e4a752c3d51d4919be01d866ea263064c0a2433986721882748c19b1d21449e89386eaa25f329c15a8cd2a25b15d46b0512b81c201e2894c5df1fa1434e18090d2a2470c0c8914b1786022c5a893c6d7224544960928fbea2470a7c1794d078766341a890c6d705e1447e2688476a23b01b40358ca1091e32a287ec6c30c260a7c83685bc9ed33da403c50f18aea0a4c2d050e38ee61c646b650d380da01ac03490d18bf228e42e782dc96eb2dd428e50cf8ae61fd61ba87f4a17b09f4850c1d50449416629e90968c8307043208b849903098c6404c79832a31e22aec5670ab93ade2b38eb6907f159c41f41e98aee07a2659c60f196507ee03181fa8f1b09bc3c6504780860eec1a5850d08d60db280cc3c5007e01da7e1ccb1053e3f0a809c0591ad604c27e9c5051ab93d7608e8df29e2715cc85486d29e2304946f94f0580b20dfa6f6c0f71bd935d66ba8df29da706ec6464ea3853e38c608e8fd29b3b163c7894d6f8b2218d2660c4e71da5323e13b8f8c991b0c7418d80d89783428487b4ba99c62167a5cdcc371736055c62f4b9397522e9c8788bc0963b16342d24b158b92172c08b40e781ce029256dc50106e6145a569d0fd0a3d2a3e2e785c705ad21ee25384af10f514ee29d85d294a306c41944a398bf2151a0f4c50303d2146251bce030a8616341124185a1ba0612515ca8f15b51e7e281910883af2c745694185830a2df43cf83730ae6401c02d84ff03ae126c2eb81ed038e188483885c9031612023cfd10d030912761828f051be106162eb85730372075c24d8185093a24440eb449d8372075c24d85730bae12740c2c6212032115479d8185099512763cf849d03ad1e7e0eb849b0ae6175c3cf862108aa3cec7a8818506e6274e8628b80921337dc458c3051e211e7e2eb857303ae06e43109019123643442b582f511621e7c26a8b929163421c24f90e28f3f35948098909060a15ec2678aaa85eb433c24f84a9157908b66498c0b045a32da0ebc1d716fa15cc8038d9d06e6016c0f681c70bae0094015862105ea11048238cc085eb0b1c2c5911c83af075c6599075143226c43cf82f5099e323a3cfc1b90ae640647a484551e2e132c0c28f3b09da167c88585a685eb421c4e941d7837240640eb879f135e115478b84cb09aa2c540b189e113a23d7417a455f9162157a3cfc1b920323d240eb857308aa3c5c26584d5030a189c79d857909da167a0ebc1b90f3e28ac0eb8a5094573c743be86ef145628dc78e877d0dde1dcc36b86c3191a15c488b8cfe946f15c47518cfe945728ac87b8a368f3f06e43cf89af03af27844e8829f13f6133c0eb4a37946e0d9451a4a2b94520d94513479f83721e7c84390d30ae242f23cfd0190bb618043be86ef0ee61b0c6b785db0c021dcc38c86d70c1e1e7c51c84d50992058c5158f29853e4462515ca31145228ac2b48acc9adf41646b78f29222d44762b98e230365274e4e986130ae233e426789fca237058c882c4d5170129465288365148d3ca61828f291be10cc61148330a0b335bc751c4cf13ad35be2b88826947328dc51a84cf1ade28e2659c6130c22)))) (q (q (ReplayFast.packedGroup 6 0xfc41a98f528e972f147bd8e508deb2f1416681548d7f39b45e441f18a460edc072841303e21bd41ca41f181ca0edc20981f10e2210ea0f8c34b17aa0054004826301ca1afc14582270a460edc32986990e9601e40ff855516ca2f2c285804f03e22f241148b5f17991afe1db80e508263b0c35f48e588422fe45f148b99dca2f1a45bc8b7174e0ee468148b7875a0ecc5dc477794ca28aa337c2171b1631c232ec65d023a048c4a4465d91ca049445b43838706312c1ff8bda8707100c0b5c3f917b1027e149809f16421754149816b05c60e0c32e8b5287070a4c2ea816b05c61ae459b8067232a122c2448b45169a06941c1416b8baa0a4c175829302d62d2c32ecd4507ce36e45b08b4708062d220b5c06702d6465471685bf0b8a2cdc16b848b0912068c5a28b4d070710cc1c14235886a416429e80330751027e2ea829305d6027c11c8093046a05ac2ec828f05261ddc59a8b3f1c5a2cdc45c865d088619ba32ec157007a2d24071865d169613d45938f8d082601b45a248b982ae00f420784411692038c593865d16951fe600f8dc48cbb017c2778b4d082a1fe4327865c8ff32d340cd80fd011e19cc39c91030ec6099c1328269223a2d145a08b51086a2faa3bbc18916b519be2eb85d9169e0df47d28b428cbb175c2ec916b20320eac1be8b42813f0a4c5b087f9013e0a5414982270eee05cc2ea85d905d604cc3378b34813f22e407187f9046a00f414a8293044e2d84566809f0cba194c03c4acd8baa0bac2ec8173037a04cc59a815703422cda45cc7f9046a00f42ea85d90526089c45c82eb16c22d2406e91790ca2196c04f817302662ec459a48b98ff217542ec82950526089c1758b610eee05cc45c8133166922e6598877702e619be0ba8d71167108d6337829316c22b3433788b9046a2eac1498b5508062d1e2ea8b6e959b19bc45c82351756175c2ec8acd168d2ec60ae8b8589e62d2a5a3c66f05262d1c5b0c5d505d62cc25a3c66f117208d45d585d505262d845a383ff16df0bac5a14b478baa0bac5a34b618baa3fd41758b4896b7014409b4b558bae1764566c05b070922e6149865e8cdf0a4c122865f8baa3dd22e1c26d0cc10e0e2eb861d052a15d472b8e5901263eca0b5c5d505260bac0b58acd003a0a541c180dd1cd22cc21c1c0230052170c72b816b159a175c6358b3b007a089c018801d081e175c2ec81331db205cc5988441013e2d2432f871308760eac1e283831685170e56685d718d62cec01e816b020a2cdc0118029005e16fc2e285d9051e089c06a813302e62fac0c482d716822cc410480dd013e2cf432e82b50d322e120b5c023005200bc2df85c50baa170c14a828f05260bac59a8b6116b6045c59b866f01b205ac0d482d71682082445c82b5167919be56682930baa0bac2eb8c6b167619bc5a584f3006200742ec8b5507062d0c7d28b4e96b704340d080230052395c20782930baa0bac59c8acd0cde2d2c2798b4901c6017c07d85bf0c3a0a541478b5a96c32b3414985d505d62cd43378b4b09e62d24071805f01f6008c01485bf0c3a0a541478157166e043473781a11672103c5adc1bd09de05cc78a818f04722cfc1948cc716812d56566806f006200742eb85d90aea2d541c283ec96ab10d42cf4b538baa338259ac5d505d62cd2337cacd004600a42e285d50bb2170c14a828f052619bc22080d902d60bac59a815d1657235409288b48cdf126c07d8031003a13d40d2866e964f038c763466f8bae17542ec82eb037a2d2459a817301c60574337838516852b3600e829505262b32591c49f15d12b366a38b208ff30a541d58b2b17621fe45668b6116aa2d6c1df8087164d2b365d887f9159a2d645a983bb077e2d5c1f38b22959b0eac56647f98ff22ec459583ab0bae17641be8b548ff31fe45d883ab16de0e845914b6f97820f4c595829316dd2f065d883ab0bae17641be8b589763175414982eb17620f2c5a74bb185261fe4590c5d505d62c825d5c0330042322a5b7c5d505d62d2c2798b488ff30eac3fc4b2b87562dbc1e183c50ff22caa5b7c3ab0bae17641be83ab16b20f443fc8b22959b175c2ec837c914b09a47b848619186048c4c4485b822605c242bc30921c121362b6875c90630ee41d68baa8ff303c404247db8bbe2b323eac5cd0b924502238c44d093e11c23dfc12523191e5e6908d7f1a391c9608e8dbc86870dd47aa8fcc83eb12d479641318126025c75940cb896a120200dc0c7017a1e5c0de8fb9108a1e5c43080c7017a06f404a8099099617442e485c3099213bc014814f003604c401580cb068615cc0fa8725067e382a392c7250bf602f400d8d470ff2031c014814f012e30b460d87bf16dd0d0e310833906860b5a3cbc8450e4a17ec06480c7013200a404a87e7099613540a785c90ba206e427884ef16e60ca483d8e170faa36a43cb47b38fb620c23cbcfff0f2e1dd442b87b31a46213242bc627215624023eac0c70052053c04c809310b61f5442b88a48f7f056c3df4813842a32f2407c5cb0b9e15022f6c5ed02823eaa3ffc29f17811eae1df8bb08e4b208c39287ff0be61eac8b78813101e133c7e147258e4a0b846c78784a35f032406380cb0645313e2e58c4ea35b2f242868bd4997b15ec65e481d86122e523fcc81d0ff208543ff51ab85f63d228d4c6110ad2) (q (ReplayFast.packedGroup 6 0xf6c5eb4b4b891e0e62107c1a317a609bc0d28bdf0c4a108c0cf8bc7011a064406980bb0cd61b8c37385850a42083c7d382b318f22f325a4c1a317a609bc0d28bdf0c4a108c2c28b4781aa034c5968521169245a23b0d14d011e2f323a7c59b179d1cce15982088e63017c136852503ee1ce4003919e8cdf01b400d80d91ede096c13f8275179a2f2c5e781c51c8a07fc34f86e71d52156c31bcfe117b1155e207842717b60f44071843a8a73038c33244dd81ea2f3a25cc01b09722f4c26e8b47179912e6130826f0971137612e826909732f3c5f180f90856394a1c4c209005e05420b5c0f51cdd01fe03f8bd707be2f840b58bdd07122f6c69c8bd506962f447368d49235a007c00e814d178a122c25c9097169a2f8a25cd06b13fd01fe03f83df16a21ae203fc3df00ce03bc03f8bdf034a006c21980d90502394c04283dd0b4901fe5e2853909ba14841ef8f6717a62f8c31284d5033203bc0b58bdd091212e403f873318f62f6c1ee916d1a7501fe1ef8fa7179a14e45f184231ece2f4c312873500fe10b44528bd880ff1cd437283df1f4e2f34047853917c6108c7b38bd30c4a09bc0cc8061003603bc03f8e53041a2f3c1598c730b06229410a8bd9205a0d6c69d8bda8a730f7c03f905889bb2f8c1ef8f6717a62f140cc816b17ba122421183df1ece2f4c312826f0b0a1d8439884dc89730f7c7b380d300fe082c29f8637140d0f7e5e58be101de12e45f183df179e359c0428d4717920eac027853887bf0f7c5eb8be101de021473683ab07b2154e5e48539a35a1d3a25ccbcb17c203bc25c8bcf07be2f5c29c80851cda0f648d6908b16950f7e5f0816b17ba0e245ed8d3917aa0d2c1dd852704be03bc6a38e6d006e2f248d681c10aad05ae5f080ef07ce02147368bdb07be2f240b58bd689732f84077855307ce02145ed83df09722f5a2a9cbcb0aa619bc1a3833f16bd19be2a982b317ba019c5f0801b191e2f7c13b80ef1afa166c1138bdb09722f5c21a853917d603c47378bcd17a6067c5e281c5178e1224337455397ba019c5f0801b191e2f7c13b86b9178a12242a98d7d0b36089c5ed84b917ae10d429c8beb01e22f345e9819f038a0ad43378bc696bf3b54169416b82d60e245af4f6797a209fc1608fc51a913d561d583cb07460d4c5ea4539886a03bc0338097105e09f45e980d91cde09ac0d2819f178a2f7c15a8f6d0a7219ec6d786bf038207f229cc53917ba0f7c040802120dd391600d85270a4a2f5c7228be29e5b14843318bdb04f22f341398bcf05022f8c030825b1f3e1cd42c286251db313c45ef466384f22f340478273179e0a045f1806104b6039420b866b0cc61b9c34285810b0a156c3128bd917be130c5e38f6d1d8f0bb40b440118332018415a8eb30df237ac34c801104053ace005800d1fc93a4e12d827304ea2f2c5e981c5056a31c6101867918e139a65e282cd17a5394672880ef16c9394629e8bd717c2036c01e83bf00f2195c07a86bd179e386e12e8b549c2f043c8744dc797b23a7c5eb482b867620aa6d4c25d0452386c8c24d8f891e074a68dcdbf168a34ac68d8bd70a420e641df8be09b17105c5ed4d7f97a2371c5e44d719a6e2f6a078c06701e20362681c3b9077a2f6c2768bdc99c3023c13386f8997b02bc05b84130822105420b8bd717b22f7c5f180991d3e323c4a48bce991702bc05b8f7901ea104c2088415082e2f3c5eb8bd917be2f8c4a48e9e98d70d6c69b435986b23d9a625cbd118370b0c5e24bc1821a053a5dccbc5176320f45e34bab8a4e2f8245cc19b032e22e45e24ba781de3de45b28b61007a2d6a0e9c155178901fe0e38bc903a601fa5a5cbcd17922f3c12782291351074e0e981cf179a076c06280f1179e093c1148b4b07b22f8428d91ad13512d2e0198d5c8c77068c4474553868e2f420b5c34b16c2104c00d85530a1a18ec2938bcb05022d2c1c98ba7086205aa5d3c0ef00ce39bc06c8bc5034a40ea5a5c50d008e0fe45ec86ff0cb21bf43a68b6116b62d942a984b908622f3c5a5855496b7038c03c4b4b8a462f8c2938bcb050201ac37f86591bba006c209806501ca3b9c5ad8b6501de03640c881a30df209845e9463b96960e5225ccbd107122f746a28bd51ace2f24023855300ce006c6478bdf04ee0d2c5b0841300ca2cb41a3888f033e06845e38bc5011a040c24783930dee18ec1fc81c317b212e45e6455387122f746a28bd506962d845f181f10a463d8c5e786fd1ace1d348d685530bf638945e8438981de0e2421c849b174e0fa40424ba7809e35225b7c0e508752d861dc83b5075a2d945afcbdd1a8a2f525adc08f179a149c7018bca96ab08a41454b5185862f425a6c52317aa46b41d88f63169740cc2aa421984d208625a4c5d10b922cb4290852321362f5a5a3d14d168b0b045e84b439aa22f5a5a0c3d9010d2cfe047901696733d845e34b3781ca09b41dc870c966b06945ef4b3189862f62590c525159a023c0068bcd1d2609ec1138220959b097c03181f71b9a06fc0e28227043a2f322e1c5250c9a170a532c19d032a2f7c2618bc694572f6c290825f0c9a19842098417082a2f5c5f1894917bd1936001800d0c99252629081a5086601b429e8bcb17c2097c00d858d1dd603645ed80ef16ca0f445158bd912923542515c091082219824a4c0ef09de) (ReplayFast.packedGroup 6 0x7dc3448ddd0d3a14a42968bf302ce44cc1fa82ef091a15646994395838a103c0868bc704ce007402e852b0d3e2cfc37f8197072a2f7c1a8842f17b12d463b4874f179a103c062853f17a612445e5810d178e099c01484271cee10a45eb8be317be14ac0cb8b3e8ed3043408881a717b610a421284cc872b103c06283950ed22d941d580828a7f04345e381950a7e1a2407d802f044a3b1c5e6453f8a7e199c0868bc7032a12445e58063011a04440878267165a02ec5a8841308222f5c5ec85331d3d2d4629f810d178e0654046826709222f2c0318667017600a40118073081e1c0e7bc80d88ccf008c014807301b6069c06c842b17b514fe0868bc7032a008c014802f00e62f8c29f80db034e03645ed8427085210945eb8bdf17b2189433387030e1e229e1128bcc8ccf069c5ed842917be02bc333453f97c614fc0868bc7011a099c0ca84911796018c3528df51b5e229c5a6c52517c1229e2488bcb005e01cc1128bcd1d922eea352c421083a371a29fc52117c604345e3819509222f2c133802f044a2f340e282ed0a7e086c2ad8bd9167e00c420783f68a7f03ec352868902d112465a884908a6f14dc29f85d28f1b01cc0a94781805e082a248c02f0411099e3c0825b005e08243c0826717c609bc10b42d189220522133c78104b603ec017878d085610d421b843117b62f5c5ef8bd904ce08441598b6105a22f142478e910923356489942d1805e1e0412d826704222cb408882d1059a2f4c85e849084cf1e342c9852108622f6421b8bdf086a2f5c3c0825b01f600bc0398225179a099c5e9832d114e0acc3bf8bc48f1b1e0412d8023005200bc03980d9044a2f341338bd3041639446bf453b8a6a14ea3c0cbcb04ca2f3412d874f805e08922abc19b032e2ee2101c14f178900ae292826d03fe1a7c3898556804b00bc03981d3082e069c290803300c21d3c0128bcb039e2f3404782691bea1cd42c0855b1fbe2f62012c74f005600940398203011e02445e68bd904e210b4730420384da018420b81a7037e01cc37c8df50d321cd410182b517a22f4c13a8b248e9f00ac012819b03322f7c5e9843317d51cc6136848f0a5631c231bc417084210745ed8bd717b202643b5449184ce2f321efc3d117c10e2620b826f0df10e0e5e98199178a06545d8420f80e6053a004c69f1b821bfc3278395001201ea0a3c14d17a104ee04782291b9901ce0398b6502760eac1078bd701aa03042484073827601cc5ed820f17ae03541e783c51a922f7209dc07317b604ec1078bd7082218da09dc07317b6069c09d8147179606441ef819f03462d945e38bd3011a09ac33041a781c62d1a09dc521041e2f5c09d8b65034e0f645ea820f17ae3a7c0398382834f083c5eb80d5074d04ee290820f17ae01cc5ed80d5034e04ec1d18f4d06a60afe7c08bd8834f051c3988bca8277148415f8bdd02762f8463d8003034d0afe1078bd703220f5c5ea803f0cca02445a6420f841e01cc5ed8413028e2f2c1ef819f034a068c5b28bc717be2f4c071848f0f0101ce5a38be1028e2f2c0d0819f03462f145e38bd3056a01cc1c48c4d0cf6355c0038daf0caa1e34290917a80e70afc0708bcf00e6166c5f142bf98f2051c5e58191057e2f5c29383bf22961cc613581a317a50afe0a38bcb18f206445968b5f17b2024469d873100e604ec5f181a317a61d3c5e2906f00620afc5e8474f84d60ad434a85211f111cc65af8bd90122051c5e581a517be31e40c880d50e622f8c63d8bdd0e9e38d46a4cef517a91d3e0a38bcb00c60644327874f1f2d31ee0a38bcb034a2f7c1e98c7a9a772d7c5ec8091028e2f2c0d28bdf18f20eac1ed8bdd027631ee03e864f0ca619cc63f8bd3035a06a45e28bc709123db48984b5f828e2f2c63c81911aa20eac1ed83d517aa00fc2e18be3034e1d3e12f874e834f04ec0a38bcb00c606446d3808d178e069c0d48b5e8b8709b42e14c7981aa06945ef841f08362f5c5ec835b07ed2d7e3a58bd2969b3a7c5ec4b4981c22d1e03f8b64966b098c146478d80ea01ec07183cb077e2f6c5ea8d3d17ad0e260d0819f178a370c5e34147828e034c1c48bd0828f01fc0a34217968a2f4a0a3c21717c62f145b28073028d085e5e280d30f1a082482c82b317ae01fc5b28bd1033e06940d18bc71eda2f7c5e982171d211e36060801f1a8e2d9459a81c7179200f40e78bcd011e06440cf81a3178e2f4c17682670f1a166c5f08bdb07a2038c20a86648f1b2f345e48bcf049e08a44cf42178cea19f46e486ff0f1a06fc0e381cf17922f3410b822704523e645e7478d841641642908bd717c2107c1df8b4a828f068c5e981a517be067c5e380d3168e082c10481470a420acc5f18dc30cf61cd43c64b4783462f4c0cf8bc7039e43d45e644918922020a0a3c0d304162f8482c8bd704120acc290819101822d1c5a48b65077e06945ef841f16a22f142478b4b1ab2051a5a4cbe11a8e3514026906b235a23625a3cbdd166a41645eb848711ad04ee0d08f7a80e72f845e880d302762f2c0398bc507130b0c1c446e78842105c20e8bd717b62f641ed8d508277149409d820f83422f1209dc26d034a068c5ef8bd3056a080434f86e70f1901ce0d18bd3034a2f7c312842317a204ec7bd857900c2083c071807317b62f8431a8b4716921d7c6ee8b4b13e2))) (q (q (ReplayFast.packedGroup 6 0xa365a48acd051a00346d186ba8a7b09d413d8bcf179a2d2459f40bb888a0454159810d178a01840178e01229a08245e78bcd04fe2d245e9819901763e7c18186bd22a11116222853d17a511162228b65016e08042908115056604345e28031005e0ad45e582090cc635c229ec44516ca103c0188023005201cc07780d905062f8c69b8d8a888b103c08a82b3021a2f140118029005e01cc2228f7b0dce2f8c41c8bcb056a2f4c1418c8b01b1111622280af081e00c42a944458046111465e8bda888b00c420780fb016e04345e2864f0ce605146ae811507b62f742448bdf01f22f3c22286570d7a193c6e080af081e080408a8023005201cc06c8637179614f413f913517c62f4c5e68b35060602ea31bc2010a4204540868bc5004601cc15a86430aff2f4c7b78bcc81f304345e28023005201cc07c4201806208041d440f99cce03e45e98e53056a2f2a18ac3f91661080608a82b3021a2f14018802f01ae103c2198427086a08445ef8bdb17c62f2c0cd81a7074a0eac03f855516c904560868bc504ce03ec0188115081e10cc216842717be2f645ed819b0122069c6f5848917ba08041d283d71efd080608a843317be04345e2840f0336109c5ed81a704ce10b45ec809100c219ac38980c5003a0e740418b651c7a2f8208ac0311aba04341d581151aae195403f8b6504022f2c18a8bcf0afe3dec1eb853f8a7e2f522bfcb4900f90e561ed83d51ef62f8471a8bd4862b00bc039831504e615fa100c07f16ca04546ab86550cf636bc1d5826705de08045e780af062908061d58267040201e2177d12b0403001c0fe4115875604345e2803100e62cb43448bd30c6e02b405b8193178e044c08a82ef17960ea410085331ef20e545f1420184ce00c41d4852104023b0c34f42ef84fe0bba31bc68917a60eac0868bc504ce03ec01880230052050c03f83a916ca14847bd83db17b62fac0d38cbd0c6d1a261d5810d178a099c07d8031004606640a183a90a4201fc5b28f7b07b62f6c65e81a7062a18de29b8bcb0b0f14f42d245378c9a1a5218ac10d178a018413380fb00620c5413b827304ea09c45f18bcb17a62f340cc808f0d121be40d38bdb1aba0f6c5f08525177636bc1ee867b16ca3dec77144c18cf22eea18ac023005201cc73042ef821a2f140178b2d0336064c5ef8bc70982044c29b820a817700a403982ef179e0c545e580bb1cbd15fe31b8be30a7a082a296c273005e1cca05dc2ef179e0c545e58273021a2f140cc808f00c2099c017840f086610b421a80bb1bea2f7c5ec8be30dc61cd42ad8c730c4a0acc2c3852104210c560868bc50332023c0308267056a0c542078433086a02ec5ef8be30dc631ca18ac10d178a0ad40e282ef179e0664047806104ce00c4011802900e61a2435186e10df2086c18a857f17c609dc73042ef821a2f140cc808f00c2099c018852d17b20bbc5e582b50d2e1a2437c841108363b645ed4697881e10cc21a8f9f17be1a745f142ef85de2f1c08a8113021a2f140cc8061005e2cb429b869701ae103c219843504223e7c5ef8be305661a763728c728d2f2cb41778bc70226045429b869c8a5b0bbc5e38115022600c4596842d0d2e14b45e54697885a0bbc5e3810d178a0664047806104ce03ec01882b50d121b8437c8315098636b45ef869b09ae355c60c46898d323a1c5dd42ef821a2f140cc80fb05de05a2343cdeb0a530acc10642ef821a2f140cc808f00c2099c34386890ca602ec1618bcb0a520bba330cb650a7f3b9c5f0452985022f8c20b8bdb0dce103c08680311a6e35745b283ab1ef601f2177c40f0062008c014807301b20ea429e8be3082e3de2161c6870d32071415a81fc821b0bbc1618be305022f2c086827d179a36b4159878c821b0bbc1618be3021a2f1c1418bd304fa2f34176852901f614fc34b42c385de0b0c5e7827104e62f345e586610d2e1a9429086428d4b198434b82ef05862f3c1398bcb04e22f340e286a500ba2f5a352c2ef01ae1a7601883a88cc304345e382ef05862f3c13a8bd304e22f34176852901f614fe34281688a5b14dc1d442c38a5a2f2c5e882c30f1914b65a4853f17be108c2964559969214ac5b586be8aab170c5f0455380fa0eac6ae453f9692099c018801d005e14fc20b8421083a1a945ed8bd717b214847508ea518d60eac5ea8b6517c23b9c2a986570d7a1d341458e4b0aa914fe5a4852d968e14a40868bc7011a099c17780d7006201cc2968bd70a563b2434a452d8752357429083ab0cc114a617780d7018604345e38267004600a405680b7032e06545ef8bd31a9601fc13f8be316ca2f2c2488bd71a061c32248c073072b19bc5f042ef804600a403982ef01b20e545f180f702d6408c5e7448d97b2148474f43f596c21c345b24395872a0bbc29f8bd30222043c0188b2d1e5614842998bd707ea0fdc5ec43f58052008c03982ef01b2036c2488bcb04ce106403f8f7916c218e45b243958052008c03982ef01b2036c29f8bd309222f2c031810d178e02341338031005e18b45ef819707ee2f6420d8f971bea1adc6d78225179a36b41598323065e0a441468bce85df043408882ef17ae10cc21684cc85df2d445ed849117961da43a78bcd038a103c031810d178e023413380fb165e0e545f1843708622f7c5ec819716c20d4405d86f90cd6) (ReplayFast.packedGroup 6 0x9c45f18bcb179a149432180bb17ae0efc004814f01f102ee5b280bb01f7004410740bb834e2f6c5e280bb01f313cc7bd40bb96922f3c1398bcb04ea2f4c15a827717c614941388bcd0c863704327869b1aae069c5ed80ad0286001403d83ab07960e845ea405d877e3d8a00ac07300d644d45e686570d7a193c378805f00360364729828104fe2f3c5f18bd31692107477d8b35061a2292008c0bb17ae00545e38011083e10645988bde8023008c014807300ba2f7c00880f917c610dc06c8f79002203e45f1828d00ba2f7c08b82c304022f2c05d8bd7021a2f140308267004600a403f8c8f16c22d945e78e9b01f61bf437f8daf0cb20bbc09e807c81f702ec5eb8b6100ba2f7c1618015178e44cc59840f9802201745ef8023002a2f1c07c8bcf1ce22f6c05d8bd704022f2c08b826700fe0fd207cc0bb17ae08045e5805d17be0044011802900fe3bac5b28b3717b500461618201179601745ef8015178e04345e2826701f6130c5ec809101f200445f1828317a60664726401181f200545e3805d17be130c5ec82c304022f2c05d8bd7021a2f14133852b0022396c5e9855b04f62f3207cc0d7058601745ef810d178a03ec05681a716922f6c5e780f904ee09c40a48be3179a19d43808216840308041068273179e2d240868bc504fe2f4c0cc8f2c842f00545e380bb17ae130c3878bd8841b04345e2805d17be02ec5eb820d040209cc5e78b49021a2f1413f8bd3033209e45e6808f04ce03ec017868684030b0c10080bb17ae04345e280fb005e01fc5b283b90f0214841cc86fb1aae08241598c19042d0b0e02e8bdf01762f5c0868bc5041b122c2778bdc840301745ef802300523bac5ed4117804600a403980db034e03642148bda80bb00bc02e8bcb022e09fc399805d1796045c13f810d178a066c05d8bd7091e099c07d820d1bd6023c100420d805e0b0a08bc05d179600bc5e98117041a2d245e78273058714a4290820a841b2f4c05d8bd701f604345e281171d2219dc02e8bcb0336123c03082671bd633845e682790519045e02e8bcb0a5a2f3c5a482b3021a2f140cd802f041a3cb4104405d821a2f1402e82b505da2f4a02ec117179e02ec5eb805d17c614ac161810d178a066c247826701f614a47598dea85db045c5e780bb17ae01745f1852b0586135403982b317a20cec195902905d10b0e05d8bd7021a2f1407d827104ea2f345e982b509823a4202ec117179e04345e2819b01762f5c247826701f601cc13b8667051a37ac159805c851b00bc04788a6822f2d240868bc5033602ec5eb848f04ce003e5d58efd001e0e6a00ac0bb17ae04345e2806104ce02340c981171796137c5e782ed1692148400a8bdf091e107c33586ff22920e6a00ac4df05da045c0868163162a02ec5eb801508322f644728546802b00545f1828d17a618b416180730a7a0acc196453d811a045c5e5810d178a064c26f8bcf16920bb429082670d290a3626f8bcf022e2f2c0868bc5056a0a3226fc01517c6008c014807304ee199c730801517c604345e28193011a02ec5eb806104ce103c2188437085619ac5ec8bdf17b61bfc26f42ed802a2f8c0868bc50326023405d8bd700c2099c5e78b490a7a19ac37f82ed086210dc2158bd917be2f6c26fc351091e2d841c942ed81762f5c0868bc500e600545f18bcf05860bb408b8bcb056a2f4c2a98bdf091e00a401180d91692064c133808d00c214f4335873721ce188c26f45538052008c72180d88a7b04345e2811717960bb415a8bd3058600545f180bb17ae008c0148073081e107c06c8e4317bd0bb65e7828d85862d242a980bb17ae008c014807305190b0e00a8be3022e2f2c0868bc50326099c07d828304fa2f4c5e682ed058605a200ac117179604345e2819301762f5c133852b084200542ac8bcf169219ec15a853d17a5156600a80bb17ae045c5e5852b021a2f141388275179a2f4c0e28e93056a1cc4245867b17be2f740d384ed17b5005605d8bd7022e2f2c295810d178a01cc3318015169214a45e7805d856a2f4c31b8bd0802b02ec5eb8421022e2f2c295810d178a064c046806104ce37d43358daf0dfe19ec3448bcf0ab201745b28015000e0e6c0a08da68d1304345e28117179619ec5e882b517a602ec5eb84210326099c04680611bea1cd4331852b00e62c9233dc0bb17ae10840868bc50326099c0468117179614ac34a466381762f5c2108117179614ac0868bc50326023413382b30d2a14a605d8bd7021a2f1407d8023005201cc06d81a701b22f6c214842517be1dfc5ec4117805e045c2948b490fc62f3a294c1170cc600bc29485528cc702ec5eb8023005201cc210841317c62f6c1408dec8aa702ec5eb810d178a02340c980fb04ce37ac245853597ba123c222c4ef17bd0a3620784130e05045e08680bb02c6045c1408535006200740118029005e2cb422e8a6b041108067018bcc822f2c5440785410b9a045a08ac42717b502ee03f8b650402148408a82b3021a2f14133803101762f2c15a8bd317a20a34056819b032604f45ef8bc708660cf47b08bcd038a07fc6e0864f0aa50a3605d8bcb021a2f1408a82b517a6099c1008521088a14f4159807317a20a345e7863786760c8a146c267169211141008521167e2f340868bc5022a0ad45e982b3159a0a34046832f1671)) (q (ReplayFast.packedGroup 6 0x51e0648bd7022a04fe2909174802b02ec00480051796097c5a4801100e6005434a40af815e2f4a08acbe301922f5c21380bb001200145e5825f00fe2d945a4807307560f6c086855517c21aec3af85250cde2cd42c2830d17a503e6002800917c603e45e980bb179601fc5b28b49022a0eac5328554822b03245a140f981922f5c2138491017703245eb806d001200145e5825f00fe2d945a48073081e03ec07c80bb1ef62f4c7b78bcd022a2f6c09f814717c634f45ea803f00ea193c5f08dc10a4a190a08ac11517be00240028bcb04be2d2403f8b6501f603e405d8bd301922f5c036841708222f8c5ec80991a95051e03980c917ae01b409f8be3083a2f642078009000a2f2c12f8b4900fe2d9407d80f901762f4c7b78bcd0a42190c6a88dc10c9e0e5209fc11517be00240028bcb04be2d2403f8b6501f603e405d8bd301922f5c036801b1a95045600480051796097c5a4807f16ca03ec07c80bb17a603245eb806d00e61054211841b17b62f8c5ec82831ba503e60648bd700da01cc3738be301f22f7c20a841b17b62f641ed8dd30b1a3d3207cc6e717c602dc0648bd700122d243ac8bd501f22f6c1ed89491f1103e603f8b65016e03245eb8009000a2f2c20883c517b203e474f40c9822a02dc064413d85660044039813d03a504ee0088073027e080a08ac00517962eac03f8b650012097c5a482ed17c103260648bdb001200145e5825f00fe2d945a481150a422f84176841f1db104560648bdb001200145e5807f16ca2f8429388190f123b62064c009000a2f2c12f807f16ca2d241dc8413175618e2037c05f0e721be43328e9b0c9e1a64003807d028207f200ac2b5040500160028281001240840028009002a096c13c8bcd04fe2f4c1d58b4900fe2d94008806f0192193c03e8bd109e605347bd40c9811e2d2403f8b6500be1ce4057c19d1db101be1408be308463b6200ac00504f22f341408be300122d2403f8b6517c200545e48d291c36156c35d8bd90ca645647738bd4802b00240028be100fe2d9412d80d700d62d2400881c7002a438c5ea8ee70cae1af414582271b3e0fda00ac1c7001201fc5b2800504f22f341408be304b6035c064806b00222f642ad80151dce2f5402d803506a62f5c1df89ec800b01ac039800517b6374c5ec80af00de2f5a057c00517b601ac0398427015d01be0028bdb00d601cc0378bdf085202be00d80d880df00145ed806b17c2002403f8b6500e6006c06c842b17c6148c13185570f1500160358009050e01fc5b2807317c2006c1e880d900de099c5eb81f117c604ec21b843104222f7c5ec82b3042e312c24782d12266001437f8659005501be5f0800908720a1c037858717ad01be290840f00fe2d941e8800903e22f8c2188bd91c8e37743888b6e80132f3c0048be080bb156c10c4037a29a369412b402b87722d6a012c1c1007a2d6c0f386930cad002603f8b65002201cc00d80090a4200945e581491f3a051c5e4803d00562f5c29183bf17c601e421884370c9e2f645ef8dbf22662f442478c1b1b1d00ae03f8b65041a0452012c009003601cc292852717c62f5c13b82528013002440b800900da01ac0348c4f004a17e416c80cf00e62cb4615402597a20024012806d00d61514067807310560cec428832a804b01fc5b2806b179601b45eb806900de2f4c13580bb05da104c2798bda80130afc5f1801b00fe2d9403982c3004a2f2c2a2826d0056396406c8bcd001209d4047864317a61a646e0864f006e01f407d8bc51ef6066415a86e70a6d00de03f8b6507960f4c5ea8bdd0eb21b9c63f8bde804b0b0c15f8be3003601fc5b2801100e6394c207802517ae203c01b8bdb084a10a425c8bd917be01746d28bc906260554037405d80fe2d941a8805d0df61b8c04883bf04e601cc59682b3042e18f403782cd015e223a01bc07f16ca0efc00d8011165a069c1898bc91b4a071c2fc835917aa09ec01f86ff0cb22d6a012c40f04e6006c00880730ed60e7c5ed832d006e35541028024865b01fc5b28273003601cc3b58bdb07a2069c10742c3803601fc5b2807305862f2c0a482731f3a2f240a3831317ae1dac1068bda828f01fc5b28011028e01ba0e8c1d104150c4e03f8b65077e00f4207801100e63bbc03c8bd90c9e10bc6df8bdf07322d2c6258d8e85870afc5f1801b00fe2d94039826d0056396406c8bcd0012190c6e0864f05862f5c21082ec858701fc5b28f5500fe2d9403e8079007e03ec5ea8f7b06a60f5c1d1402b84da01fc5b2840f05860bb45eb802b038a2f3471081c117910bb61df8638858701fc5b280fb00dd0afe0398277165a30ac5e8428d809e351a078c43104ee03c213dc413075a39f209dcbe3086e2f7c03281a7081e071c0e78bc9179a097409d82171171099e5e78b49086a10b45f18bd90416071c0e78bc91eee2f3210bc19b033a39a2106c20d17be10540d38f9d179200f45f083d1041f3b1403c420d88660ea4100c35306b60afa0a4c0731cbd045e008807309161bd2086c25f1692004403986530d3201f41778f7b0566055207cc439169228aa05dcbc503321d2a057cbd3065e0c4a037c0af178a006c5a48bcf034e2f6c039806f00121dac5eb83bf09e22f7c24787c1087a2432057c1a701f22f6a004cb6516922f3c0d38bdb015e0044039827704e6) (ReplayFast.packedGroup 6 0x143a08bc2f90019045608e815f213e3efa086c6131e0503ee2ba82930b4d03e62ba85a681b700c4010812e819302642178f8a8177187c1a440b998ba30d40ab8b9881632e6c0588c1d02ba2dfa058c15b02b22dc2057c5c90ba20b5a03fc293069101f645b83c5175d01e61328b3e80eb11542ed8f3b0906126c1b18d2c80e70a7c2b381e32016085467b8175055d01c626881251f8211da037c5cd1fe1016e15c84890c5500fe18882a50282129c3254015893e0046226836b099e11ba007c29d18ea1dcc691400d8aea460a005c5cf0b8e0b52004c2831f1d001e03383e521b5001602a8bfc8007000c00280f5179e09845e9825d179a098c5f1825f179602e407d8bc500fe2d940038bd70012193c68d81170a69002600280f5179e001c5eb800304c22f4c12f8bcb174e35fa003c00304c22f4c12e8bcd04c62f8c12f8bcb168a34aa001c005017e000c65e8f788007000c5e5800b17a20b0473d400380162f4419e807f16ca01cc0018bc90382001406d80c30016001c3278dc103fa0acc0048015179e36a45e681ff01f62f1401f8f6103f6064c5e3400980062f240e080070c9e37040fe8bd10016001406d807f16ca017c09e8739067a0032003c003179201fc5b2803d01f6001406d80c500ea3dec7bc80f90056003c5ea4003800a02fc03f8b650022000c7bc806f0c9e03e45ea80070d3e1a646d786ff0012023c0488bcd23362f62004c07f16ca001407d8bc51ef203e45ea8f7b01b6017c37c8c5702762f7c3ac8bd707723a640154007800a03ec5e2807f16ca000c7bc806f0c9e03e45ea805b000e03d45e7800b1ef6036c0ff81fd0a4204f40a0800917c22f5c590820107ae398c5f1400780fe2d9407c8bd5000a02fc05e8011037e001c01a802b06a62f5a037c00b00fe2d940018bd1067a001406d805f165a37040068739027a07f46d681bf179a0874204823f0c410036047808d001a2f345e38b7b03f9000e00280db002a2f3c03c832f1c6e001406d807f16ca01d4038800300dd01e600a8bcf001603ec5e28005018601fc5b28073007e01bc0cd8bdf1ef201c43278dc100f22f5c59b8be30c5a0ca203cc00501f62f147bc819b17be064c5e380c5017e02f40088079062a2f5203cc05b06a600d40df81ff0a423a32038c00501f62f147bc819b17be036c03f8b65203201f45ea8b61079e2f5c3ac8bdc80df00545e780fb178a001406d80c500fe2d9402f87390df2369c54a864f0d32001c03e81ff07560e3429083a717ad00fe07d8bc5000a036c03f8b65011e02340588bcd178e2dec6db400f9dea2f5a005c00509ba001406d807f16ca017c07d8bc517a6066400786f90d321ce432780c5007e2f540058bcb056a400c34a82ef00de1484038802b1d1a2f5a005c00b00fe2d9403c803d1792071c00280c3041101e607d8bc517a6066403f8b6500be001406d800f0e72193c03c8f78807f001403f8b6501f23de2007c00b01f62f145e9800f17960ad43fe400f8ec2002e5e98005001e2f2c01f80af17aa3de4008808f179a073c0488bd9000a02fc8718bc90016000c15980fb178a066406d80c500fe2d9405d8f7b00f2193c3398ef517ae3a44222407980fe2d9400280db07be01e205dc1431b6a38e2057c00509ba00fc0488bd9011e2f3400280db015e195c35e828b044e20b2057c07f0cc100fe07d8bc50332001406d807f16ca017c39c864f00de005401f853f179d01be7bc8004807f03ec5e2819900fe2d9400280db017e02f40088b2d17a20af4162803f179200f41ef8664807f071c1ac401581ea0012007c0fb178a2f4c0cc800501b601fc5b29003056603ec5e28bd30332001406d80c500fe2d947bd8f7901ea2f3c0078bd51dea2f5c1dc806f00060034767912a801f00fc07c83c50cca193c0068dc103f9002600280db001d00160648bd7002a0014219855717bd001600a807f16ca03ec5e2819b17be00142778f7a800b03245eb8009000a2f2c00a80fb178a06645e9807300da3dbc5e6825f169202bc32786571b821af4321828b16aa14841138bc91b3e0ea2057c0af17b603245eb807f16ca00245a480f900fa2f541d58e9c802b02bc5ed80bb01922f5c00480051796097c03f8b65169200545ea803f078a199432680910919005608a8bcd012e02ec0648bd700da00240028bcb04be01fc5b28b4900be01cc1a980150df202445ec842d01b209f45f1810d0a42193409fc3ab1aa104360028bcb169a206200ac0c917ae04346ae810d017603245eb8009000a2f2c5a4842d17b202441d28521002a2b345e94115815e2f6c05d80c917ae00240028bcb04be01fc5b28b4900be01cc04781c5167e3e7c37c85210d4e1cd432980f917aa0d4c0868f4d1cc60e8c5ec8be301ae156c640821b0b060cbc1828e8b17a5043603f8b65001200145e580af17b6194c07c8bd501922f5c1d583d7021903e601f83c516b502be05d80c917ae01b400480051796097c03f8b651692017c0398427015e2f8400d80d904fa2f3404780f90df22cfc32985211dce34f45ea40f9815e03245eb806d084e01cc00d80d905060e0a057c11501922f5c09f80f917b22f8c0648bd7084e01cc0368147015e3dbc5e6855b000a2f2c05d800904be1aa20a3c0f917b202440648bd7084e02ec0368009000a2f2c12f8b4900e6051c59f80150afd))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c05c87cf21be02fc3dd836306ea1f147f187c91fb202e486f80bf0f761f0425a87d30d3a28ec3d840bf8172437c34d8803017e049c08c83ab00d601a4090849b0f9e1f042ef8b5d089a1df4377830709aa125435282b5223a314a15ac79b00da01a4351841f18b60ad419946a581c20cd2351c0770ca631fc199449580da01a40338b7f091e2e5a183c49b16ba1df437787710e46177c24a8333056a13bc88e41218f9e04843e042b580d601a418082b505a61ec2090c5df093e2d743be86ef00d601a4033833506660a1c1808704817f117c05c869b0046006405f81210f8204d424f8c3682431a6c05c87ce817f126c05f87ce81731a6c036806900ce008c00c80b908be04d405884ef02422284091813d983a30cc2478c38824301a403380190046117c09a80b10936048c05fc4cf1dfd02e686f83ab100601b4035806900ce008c00c80bf0d3e04d43ce80b109e602e44448d230ee61df436186ef06660c0416988491f7e0504183812118b62dfc09e8c528d3f437c25a90df075b01b403390be817f1a7c86f869b112a12d434d80cd017e01ac0348067016206f40bf88a10d4621541d691448d47033405f806900ce06f4058818902321a6c3d090df0756200c036806b053a3efc0a086c118b62dfc6298c5f17ca1b342438039183e318418384f118ba04f6209813c8d3f437c34d880300d2019c34f8895116612d405881190ffe21a234ec803019e0334159830906561a7234fc8030d3e437c06780cd00d601a425a86a305660cac352912f18bd1a9606780cd0d460acc1958803094e01a403388a3103a0c240ad8c588d4701a403390df096a02c408c8803147621643ff88428d3f01ac03480670046006409a88970162176c24d86011f361df442486ef1e160b4a34ec0690d3a31642458cd28d373d6434d469d80da01ac034869c8d37183406780cd0fba0cac34d88028d3b453c633469b8fba01b40358027108e221c184869b0c1217c48be887e8d3701ac0348c62897312e45de8d071a1d172e2e785cb0ba2151c84c880e89732e8425c8bb28d2f0cd407081608d2b16cc15685b50b763b32349c5791b091a2628181c70a311a1e30d859e812b02546b4467b811602445f6442188420e62189c5df062519e6047808b01222fea33bc5751c910db625a8484808b11ac022836c8cdf069427a466b8886431a334c63301ee13d21f5ceab07d5014e02981f28ccf025c41a4663811a375a330c489079d000612f80e100023f9a32bce270bf919366908d271ed5192e4a1854b127d192626984cf12f918f602783848c7318e431e88f5093e23ba31ec4a1095a2a1a31cc8ed14f2129c53f46318c62323c31946379da602ea2a9c5770aa607a43f7462d8b96173c2a1462581b602ca2d8c4e310a1164e062858781aa06f21e3c54d09f20f1a10bc2170665161618186d52245160e6c98df28b03215c552457fa24e0cca135c0ed04d505260d18148864f109c1934559866638146fb45538aa6145a2abc031004204da2aad05b13b5154e78c81eb0a3d14fe057827f075905e66ba81788a7b14f408e898c8a7b247409288c68a13216c28481708a6f3c04794453591623c72296cbf909890bc68aa82f1079e19e432141d58b9e172c2e881d5146d06ae0d584ca862717842ed8a88859b15b418940f781ee0b3225cc3b7106100be01784b889231734248443d887a1b4a0bdc4d102f503c604c80f08a5703748ae4529852639d226fc03922f113760ac91388983121c89b41d78bf6075a215c575085503b60768ef289730074877449188b643b2246c56b1b0111162b78cf6846715bc119443d9fb242a20ebc5db03ad10ae17c910088530974488441b854e4182208c5511f7910261a9835d09050fd60748ef2839703a4689405780ae072a1efc12f026601647a843cf83264592115c22b22cd0f0602a835507010cde19b8620875b172462343a9833a189433443a3887e15cc2c5839d171d01f603e88b7077a0ed41d78ba480fb01f41d183c907822eb21d1ccfb079e2e8a03ec07d19f90e86096812b16d90b0627c854b093e0b021cfc57521e50cb6181832c8737082c7ce85030a310e562d0859f1b4a457c2a24383852e15cc8c9435f8b1231da160c2c11ad90d661f88e8d07dd0cf617d9182865b0a9460f4315896e1202189c4cf1e6d0bbe7a882eda2b23c5a168c5d71fd90b362158008858b153427c856d1aa60f1a161c7350b010b06791850e823f134408f864908e10afe27481bb1b3901f603e8d0a855f138c814407f85f201fa145c125223d0a0606883631fe61dcc87e877084f732e4606822b1989044e089913a84f3159c2b78a3c84d745dc1274267888612f2132cb07095a24a212ec2570946245212bc257094e12b456e42579216127c4864253a332169a11fcef7176d08762f9916e83a30b5c16c827f03a1086e25b8d40842f361c15b420d8bc237fa101c613054a1db2100c56f03c61cf436191a30a2107fe7138f1c83fb002c2a141fb894e21e20f8c5cf05520a9c3f78ff083cf0474091897083a717d427385930c5d073e2a585dd1bc906ae0b881ab098907161af8d5c834f030c75e415f9f42057c1b289e882bf0dac7d0415590c2049408e8918829b468425841499cfe18ca0a3c30306222b0a0a1c50d00f63fbc1b6413d84d614e209dc6450b62) (q (ReplayFast.packedGroup 6 0x334487436d8cce2a7454c856d06da1784035888a8c5704f457b8ae70ada18ac57840cd895a0332333ca710cce17641c387668ccf15b45368a6f0c5701ac3ed4625862234946f3862b09aa18948aa45858f66446c2c2462582c62e022c0c12518891586333897c828f15845338561028e2a422b0c5810606215c53b41798c4a3d4a09ec13d056a05e2155c44507fe15820bcc2ab15462bd44428179027a17643b4912d14ea291c152856f0e9e1c3439a86d315f613e422a904f0db2402c57e47358bb244b4180873485571d440bc874d0efe0aac32bc4e310750aae09e87810cae0a940f182ab039e1b046f385b115f21d3c8054657a2b6078c271876110a2126c539854b0cad1e068ad85d9225a251c271876110a2126c52288e30a9604742c142bf857e20ea3bfc13d0bb205e48968751144e078c271885110762a7c530829d039d1da641d82bf18ed1d4654e874d13022ba42ef829f121e1ccc718474d837205e2160c56d058117b62258b02850313e42ee828082f3234c2f684d30bda04f43a68aa3023a1d3c0bc474d8e9a15b4035875d0ee6348c7f985b115d51d362f681730e661d4454e45ed926e1dfc1598769027a17641c38781148e1d34577901f053a17b23c0c77f0ed204f42ec838700d61e042538a4315da1e2627d8e828f031dfc1598769027a17641c38d210e221dcc3b886d70d9a1e048178a348f030cb468e8a43042a2bb23bfc769027a17641c388450ece138c353476b894e2a6a3b3ca1b14c21d9c0f18e268ed321f455f8af515d2348c3b884e30d9a2a74353832d14e11d3e0b1874e8ecf29d44758d2314dd1d8622a8f3b1dc245123afc10b07bd1d4657a898115d2243c2ef8ea28e9f11548a2474d95462b041818a748e971d2c3a683fb07f2300a3a6ccd90806301a3a5cc0919ce0ffc66d46e3863246bc371473789d218ca39acaa30e1a1d9a399caf5121e129c574473186c641b46c846698bde19a4814471194c240bc513470fa0ae3c5a386c1e3148d1c160dd86be8e070a5c14886bf20b9199e4c1849f12fd006600c8666812b006404a4669803219a202bc01900ad18c600c86308aa700642a94637803218da1d0c019074103de00c80f6857f006415f42538032094a0f8c01903e1032600c80c88e0300645b6400580320012004c01900111bf600c8a6a8deb006478c46f180323c4a373c019227d1b9600c91908dc7006464646e180323b4a36ac0191bd91afe00c8d9c8d7b006464746bb8032436a35bc0191e291aa600c8dee8d470064417469f80323962335c01917d5193600c8e568c77006477c41b3803206ca2cbc0191cc9142600c8d4a8523006414840d98032036201ac0190069116600c845888e315d421e42c18ad22bca0d4c019218104f609e82c10bde33042ea84e30c66214417981a902e2117428442f389c6451456284c8858304f400c85ef09c62dcc78a41fb8e3e11c209ec2c1027a2b7c0fd801910ee138c428883b0cd62b845368449088213e41528c8d22e618d42e485bf15c615e42cb91451ac2058c7db8a4083f715b457282f30c923ebc3b9806b09c621445709027201a29b424d85f703f50bce5728abb15c621dc271869f10a21a9c1c38ae114da290415283031fe60854179413d803204f42718b730cd611242208c8d22e618d42e48591228a374426245a3977e168c05342f3a2421dca09ec63b099e19342b6863b099e1934160806b0c8a1e0c14f8d730e36379c3a886a305e617dc09e42f389c602fc3198579060215745f482f2827b01ac3df813d002a260a326caf515d22e1c6cc463b8582138c5b988510c761a7c1c386a714b2133c32646a7803217dc78a469f80322dcc27185bf1e29193634f806b0c8a1e0c38d8de70c9a2b04352c0151579193635182151a3a193453a46a395fa0054576469f80d6291c5229027143518ee57a8af3099e15a431d469d823a3fda34dcedf099119ae27184bd09e9193600a8a6e8c7701ac31d42c185822a7454c806b0ada0dac267885309363ea42268a9a85832a7454c84cf06d615b455184e310a20b0231dcf0d15d1125624f8a6e875b152c4f5436d893e2a6a160ca9f05822a6a198cf2709890c1e24f8af0856b17bc25b81fb8032138c5b98669017d04f6537897f224a2b7209ac49b1e760bd205fc4e30c5d01ae3098611154101a60cf817f0379019e19f863a804f081485c40239c2e053a00cc7a90d3e202c408806700d602fc01382df00d2008c00c845f094204d40dc87a30ff63082033c0bf0976437a013c027017e12dc09e4027817e183401380670f6d04f66a080bfa1be02fc27983ac817f207c86f80bf093612d440584cf1dfe048c3d440cf85f20b42066c1231fa102c62569014814b0474622406d870e0292033c875004e21e4036806900ce008c00c81350162048c277813c817315dc879406b804e202405c806b0976207a035c0cd004e01ac7ec80ce80d7033415a8825019a009c1d68883210221fc0fd806b00da15142bc80271006193470790d3108d0ad60138e79019f0eb443f40cd856a214c41280cf019a0ad44298d7b0be60cac013880300da01ac03483ad2102211c43c830902823154633852718d10ad605c881e824f0a74815412186060cc468e40b99c3a02e205fc06d00ce0fba05cd0df00da02e405f87bb096a0484335836c8243) (ReplayFast.packedGroup 6 0x28e42cc81af03b104460888135002a0d7c221844908820bb42a340238892110415e801b036a036414886e5062e081c142862d0046088a176c585057a29640dc840919fd0af600d90f10b1a06d406c4217803616940a5c1b50521044600a82c9093604d41af85fb003612f40888fe1073a052c26a84e5052216942bc862713fa281c4708217141d052e0dc82bc8223005416485fb026a12f424d814b01f60d7c00d83ed1b7206e408884d509ca138414885a50af2189c4fe8a0711c2232400182171332027452d4111822206ec760414b802a052c164c01b09ea19bc27081bb01b20a4458e414b802a04d41be87e907ae13bc088c5f9037244ec26383610296044215ec111098906be16481ae83b33a548688349057a06ba09ac1351e65008e2838022826b04d40ec84ed1e750ade25189fe83b30bb409a414b8b16150209ac015026a0d7c2a385db0bf23cec24d8f1d0ee234940a584d50eb21b1431383010af2169440791531c5e382a0a5c015170206e48a9913a826b12d479d410983760cfc28485a4804f17e416a82d7040e052c44f4023840a009c69881d8802b006c2fc8023002a04d42c5858d021108d600d864d01f1012e1bb83f100961212084c1b3021106be2d2853b0227186c2d3411188b611741fb913b0991005601181350b1a162c0888235002a13bc221801b07de0fa47ed863d0fd20d546a38357018206ba00ac1350b1a162c00a85d1003606cc08984c6802b006c09a858b0b1a008c22181b3022208d42fd82eb0b1215e42fc801505ae353471687e907d900561808443002a13d2088c1350b1216342fd82eb02220aa486b8e2d05a504462fd82eb026a16342c585890af217e400d82d505b220f40d68ecb029e00c408890c50602006c8b881b3002b126c7078a07056e2d743b989fd0e32005209ac023203615d422185a51b761a1c09a8207111d04d601185fb05d6110c2d286870bf2150c005813500cd136625184af11ad10263248551099e27d20e2c5cd07421202011c4d90bf6006c011849b05d607142bc85890b1616342a3862709aa102415481b322762e02204c5890a8e126c2bc8e0f060217e416b85890a8e126c2bc883d220a189a0e2c02309de17e40e282070c4a1364011849b10a2151c78e87730d86179c14d880f0ac23e442044625818a110482445e790a217e40e282070bf60bac2f381a30bf217ec17581c5040e21442f381a105ad179e00d832901b20b5c224816b0b49008e26c86250c56008c2c4854680471364312862b0b1a15e42fd85e709aa188c7ff87950d86008c2e8829b1f2212020d7c0d9036e06aa011ca510c4a17642fc82eb05ae06bc011462b8bf2071410385410ac2115c1a9847e8c4b17342828491070211fa2f3c5f9003645c427a84410bce163407b81b31cde0bac16b80af0552124409784808bcf13d422091710bf2006c0e2820701b239bc0d182eb05ae02bc407915f08fd17062a2854308663f4a029c25100a609522c2c48304ad158675085611ab907162a2862d0a86170428281c51d42035c2b0c0c5209113662fd8429097a13622acc5511395151e4f88551141d13661be85fb05d6057c66e4491a3021202244ca590eb9120e2a884a913e90db602b8482860f12bc57842f1921a1544490426584ca127c253891e856f24ac585811f13310a962c5839d0a89085e253844d0246177c5ae87730e3211cc2868fba840712440d541fd894e127c48b40cd930e2304066896483f317342a141358bf204d2084c5d9096a3cec1ef810706c2042209ac27504ee07f208bcdf11eb63842086c60f0c222c6a02dc4d312dd00fe08689b7060e00fc02d81170936189479d86c120a9045e3b588f680b73c743b88625153a045c388403f860e26dc01f81350ac2271c3238649054a0c442f081f904061b3c3ca805b15b9080e2b68fae83f301ac256849f03f21b0c89241f9854a0c442f086cf0ee60ae415b8ff305e21b7c2b68618826b0c1c4db810d007e04d410b8f1d0ee61b5c3b28163054a1dc436685e106220adc0fc874709aa0db426484c71aa2112c2e485cd0406151c27c84fb15f10db6361912515bd085e01f810d136e0c1c09a8f1d0ee61b0c8928a98826b3c743b9898112be0c44707857921e225f40358947099e4112086c03f021a0c1c10b85e1027a051c1b6849b0912161426c84d50d8a1e5409a86c320a9136641984f489132a443d984d50e1d0db678e87710c4a179a183c13d13e1085e09e8a7714e229844aa8a6721ee1bac2b684d31f5d043601f810d06da0c1c09e81470c56191c17a82a50bc20ccc2ac87b3215a362410b86eb0a96108c24487870dae13648bf872f0d32190a323cb2315bd18ae54e8a991522257c268806b092b15b46f44307821a04f41838ae686db043424a8a6c821b00fc086813d0bc2051c1b68f1d0ee21b342f382a505723e6c86545e79f362a421b6cdfd1585043609e8a7714e229844aa8a6d0bb613442b6810c807f06e433386a5027a051c1b6862b0bce23fc01f8abc8bcf1b6429a839f0c8e238c48681e30bce12248514647854a00fc52181e30c8d1b66487803f15d11a96333862b152223dc3b588f71a421dc43668a9b02822ae2315c13d15862a944898fad094e2bc21b6c36d0cce18ac36c870d15760bd42f086010ee61c64352470d885214d236cc5e115be))) (q (q (ReplayFast.packedGroup 6 0x1bc42b98015082212a424f839505ea29bc3498af08823005419e81d92122076c5be801b0de215cc1ca8579002a0fa618986010ee234941f484099fae270a202cfd713710fa671d8628871f0fa42dd838e87d33fec78e433d84d60cf21d1c2e700fd0db625189f286af36948c78208867b44340ec41fb9e2204940fd86c883b3076400d843d0c3604f42418551002a07c44fa85e10da621442fa85890b8209fc26a89ff02be35dc2678d790fa90c7e07d90f10b1a006c0da86d4807f17ec01f426b80fe005470f41d984d607644f4430d9f361552180cad71636296c5598299842a1e5a0f5c1eb1519076613580150626076446c426b802a17ec2a8803e847b006c23841f1802a26f20f5ca6314d207fc51041d98aa2120c0ec89f5053a3f520ecc015136e15444de40358b9a138c29680be802b00d415f81d1003617dc66080d9089200542b980f50b4d05566de815503b223120e8c31f0b2236ca0d6c4d31271046e4ef89d70602276207bc5c70b9e17342eb81d1020a053c06981ad07d100d600a8573006a046c2218ba9002a00d407b85d7088603ec1c38592823700542b980351c9203dc14a844301f6006c2a9901b03e217ec1d182eb0012009a07bc0150ae600d42218e231c9235f400a80350ae60b647244035802a15cc2fd801b030a07ac56d82d70d520a640f48459006a03ec2d3859f052a0bac2c391831c26425c07b4035802a07ac14c857305ae17ec0c284491b8a0cf42eb8adb0882358400d81e908b20c2c186820b03ae00d4175918301ee168413581db047a345c06c82831fea0b4c33c81050902126c1ab854f126e279c403811b13a90d5e833893e81ef15cc00d864d048603dc28c433d8ae60b5c00d81e908b22b6c3548e12853300542b982991c46169c6be85730643169c16cc5d706890b5e00e837b05b20c8214cc5fb002a061421c857303d60a64186860f05ae0d8c8458ef705b10b5e16b89370e16268a16ccadb0bae006c28b85cd0b8e0db214cc57315b617e45be909109fe41c20f5c0150ae60a640f585a705b200542b981eb0b3e15e414c85fb030a0cf4186835703d2082c28f8d6b1752035412b8b171c1d07ae14c85fb002a061419e83570ae607a41058f27088210142d0826b03d610246b58ffd035510262b9801b0a2e171c37a8f2b05d64362135c1e904d6147a202c299002a175c20282430b391016220801b053219342fd8015030a0cf41ab857303d2082c28c82eb01ef002c0d680f686af033c00a433d802a15cc7938b7d09fe35ac38a81aa85b3090c1684299802a15cc208829885af153c4d5870b127d0a6600a85730bf60614886833d05320b5c7a585a1088216540698405061a0d5c00a82d921150b5e00a85fb030a4434202830d05ae0d5e1b1825706ad1016324854f09a624fa1abc60f03ae3c0c1c7840521121134092894b0ad6264a16bc0150bf6061488683a5061a422c0ed8d3f04ae12f416b425784ae153c19dc4a314010b5e5c9864919fe1024844812506ad0a662b985030416171c2e782d705ba0a6487f8f4a85330cec13a8299220e11245d44411806600840f68ad2880b10143b986011e3a16bc83a81cc8813176c7dd44058e321d7423b908887db10d4864420b8416425c83243e98a06082c00543ad8bf216341038542871f3c7467f877316ee42221abc571128d0cf62b98ff11d5a146207bc5cf01ed0c8600d851f0a320dec37a430b91a6153c46d42d99dee053a07bc5c705ad01fe00d90f101f603dc03f42d785b20c2c16b431784e645a2186cdcf13e10c2e34490f8860318443ed42bf8bee0c8439b41ff9e3a1df437787730dae0c140ff8bff1c2107f60fe919715fd039e3e680e707e108c61188b01094e2462118c4ad093e248a0ecc6112079046e691877d0dde0ccc186830b0ef61a043b887230ee61b0c25385dd023a38c408d81610d2e3eec8c385bb007a3da4332838f09ae124a025c36f0d75005600a804b046215e414b82850b1e16440ec88d90036272c5048a0b0c2617742b482bf036624f215fc4d31e06129c4ff41d9846200540258579052e0a142c8858f0bf6006c2a58a1111b607640d9864a83b346a43b98d2303b10a5e14b85db139642b44ed42978bb6152c4e690ad13b908c600a81110096110c80d85a50aca15d40668ed11b6503368878287050a32cc7b980cd1396276c5048a0b13520c1440940cd8a9627344ee8a1113560c147088d35042a1bac65d86ad080a08c2025c0150222110c0668cc9096a06ec02590c91a8e10cc74683f0819b005400d8297057e044422180fb03720a142ed82ed11b2033418084ad13e90c0626985db0c1e3c7478187730ae21b0c5258f1114590bb62a582ed13ee236c2568300850b0a145074297837231dc00a8111088616940eb901b19660a5c2b280fb0266029c18b89ff115e1f6c00180cd013a292a18bc54b03b20c0425388da860317ec2a5864b11b6134c39242ed8a9615bc4d542bd970210bc0d742858a9628520ecc54b1401044620883ad082227a2085c559138d008e7999157170100560118015022206e40994023802a042c2248441057a07bc011410b802a06d4085410980360424664410b802a06e400a811103b2138408541d981b60fdc0d7c455026b06ac08384ca821717e400d845502163c5c5c0814f1fc23d5c1d0833d0a82) (ReplayFast.packedGroup 6 0x5401f833482130a4c33b40e780e20004073811f002a0c4c2ba823f203615e4084411f928a27f4503811f11c104262fd8e0f0c52378448140e7802a080c03840cd8aea006c32686bf0b41032e2218ba880e7152c490407180e2033403980010036110c66484b502120d6427480ef1bf61afc06c80cb0b4a172413a863080e3000403885731c92039c2218e231af9039e00080cd00e215cc84980e682971174275816f099901c6039814b0372005401f81ed03fa01c430087730dae07e4267815483f3133c554407183da07f40388a5903f107b652c80150a9608c410b84cf03d9085e03881f9802a00fc78141ed95562c3453e8ac905322932038c6130c222ac4038415594f62c245258d09158d052e52c80730296051e0a381fc829706b40aa40e7802a17ec17380e68213110c273858f060218d2073c4430036039c31b8599042d039e221801b0296169a01fc5dd007d0336039800101ce03342b9901b1c9206e488540cd80e60a140848001088601cc14b8579203616942b280cc821306e4073c00100e6039c2218f4b0ae6406c2eb83452215039e0398285021201cc000844303da332425a84d501ce00542fd82e304d61ecc12b41ed821201cc3078001002a17ec171826b03da126c073825706120ccc37586ed0dd212243688d25099e07e418d41478a9608c2084c00100e62964148849b01ce183c00a85fb03de042417382ed04ae0bd446c81470c3222743658fc8852300040f681098886332400d82530c3e06ec25a866f021200542fd90c905ce10cc14883488637134c4c441ed835a183c0f6426b93b6152c4ee425784ae09aa0fcc3091ed6149484141b18ad22502039c00100e606c422184b51e7606dc0bf84b5219237ec7f083f108f6132a0d8c001002a07e42c486d310a206c4221831b0b4a09d419141f980e600040fc849b088613d40dc84d5002a17ec31c89030f6609920fcc1f913fa281c19d800f11c107e603981b9047e3c743b88d250bb600042218073003618a43c8857909aa16948838dbb036e394c2a28fe103f10cee00a89c283db29640f6431f8b4a36942a241f9898a17240fc430d89a6133c4c7430b899e4042180ced10b490bd626784d3130d0b2621183a8847f00544f180151c75042e828894e80e7000400d80730ae6433c3788b7d21220d8c3e681db047e042c00a82f5203615e422184cf09a6263c7eb8d8509360b2480842f5899e134c4ab41ad899e06b2085c01502160bd418090891e7e293a180c30112a6357c4a54301853a449409281d9093e16cc2b48a5485eb288c50e8a1f093e0e3a085c015021640743658d7306020bd44a086110ad61912180d08913f2184430c410b92620bd44dc407380e6042c269892e8223134c4ac410b8216044416bc4d31279044608885e10c2a078c3c4846703590446269894082170054269893080e72964088849b00e609ac497810b0c8a0a746b982ad0f7e046479d89a4822301cc088826b802a267212bc1ef002a24c44de81e3013a2fc20f6c01519fe3c0c2f089c2828f22bc0998c2280e701cc085864520c635cc49e8fc911b104467be810b8c2618444e740738216184430c86df0d6a19146b98015126226f403989b281cf2efc073410b802a2702038c6130c222ad201fc5df0bc22a0a000c00100e20444038810b0002051c8d5803f13da268c4ea830b13ce271c253829880e3042c0358071028e24dc01f84d313da15a4322900f1ae6173480e81db2211042e000810b03da044617e811083db042c2a78001028e46ac19d854f000200540e9ca11137e26ac4e6829913b9042e2a78001002a28444df893f0c2217842b484d3061612bc781407180e2074c08541119e920442085c001210e042c0358937007e27b414e85690f7d07662688125206d042e03880010216074e17e8f49028f0004088410ba10e000400a854f095226fc2f086010ee61b0c892893e806b171c01a40718002095c0008071007e01ac84381111fae076c88484f71b2211344f340718002421c08880150a9e12a44d58a11139a26fc14c89dd00e246ac49f4071939a12a41b28070807f00544db400183da00fc00a84ff03b207a400d8ddb08b215dc56d85d9000217d40e985d31aba172a000c1ed007e13fc8c481d90aee07a488985fb002a09ac171810b028e0c945ca82270a42460c1ab8243193a000465f426b84d607b2101c5fb074507c60d78f3a83db005401f801b0de207645be90910ae617ec0c283950b162e741bd81ed1dee071c101403f8216005401f41eb8b161692085c1d9002a17ec00d81eb047a15d40858b7d212207a416b81db08b20b9c03f83950af20c0423e84d9064a334c71d8408821707ac18f855103e2042c2aa82b71f590c06240849b07d10bc63d58bc317460f0c5d641eb83d62df41b185fb00361bc40c28cb305e2128c1e689a70e1624ea178d09100361bc42fd818503b600541898fd7126226cc75188cc83d70bc42d8836d0aa200540f5830d060107ae47884af03d50c7622a8b8102f3132c27081788637006c2fa8cc10b121b4c428831d06360a442cb85a486db0db4178c4a3095e0bc21b6c1b90aa20db44d48a0b127a18442b584d31ef90db62a881f0867b04cc00142f5813a049400141d983b242440ed82f5067a0db44f2433d802a101217ac1d9067a42440ed8b7d0036)) (q (ReplayFast.packedGroup 6 0x22f480384611dae230a012c5e10bfe1dcc3618fbf1bc61dc4366829d057646a401240478bc200042ff87730e7a126c14e8c45023212141b1883f008e07d48d480a5917e128c45d4047a3522302021c017001e000402384a7095a17840218984808f003c25784a7002e178424d80010bfe1dcc3618047014a3f244bf40a58aee0d0a023c0010bc217fc3b986c304623e141b190550909010e14e80a4802f00040078017073e17842ff87710d9a1dcc36182fd02e60a7480e8fbf057600941688611122e11a42b4820c804b010c2ff87730ea6184427d8f391f0a077c3b68101069e19c47474017801e0e7c25684a713e5003e00789c1001e237400b800f000217842fe87710d9a1dcc36181c71f7d005e0128017000217842fe877d0dde1dcc36b86c3001e40744d68121139d009600085e10bfa1dcc3618f83001e0e7c4fc401793be003e00788cd002e003c0008025136a000430187730dae1b0c4ce89b3053e37c40ff900b03b6270c0b1909103a63b5c2259144804b26f48c5899c802f003c00b80010c061dcc36189311eba26ca00bd0dd001e000430187730e7a26f441b82cd136e26e425a8250801f003c00080170bc217f43b886cd0ee61b0c01291a9116900967e48933065a24ea00bc5e10bfa1dcc36188d11f9224d2007c5e1000217f43b986c31e5e003c00090dd0bc217f43b986d70d8603ac00b80471f06269468489c8802f17ec007800105d2437401281850c46424400b40eb801e000486e90911e9217842fe87730d861dc430881d309fa3efc2f585ed0c22178400085fd09fa1dc42f5844b09de060c2634017800217842fe87710e461b343bc87490ee61b0c30888d1100220144e289a113ba27544ec901d03ba078427e85eb071a08ac2278016804b42442b9901b1c9231bc75f8d31004a03ac1164047919e0a6446540258a160eac677908b192632ac6a283e1173e0094676400f8002003c023811b0bc217f43b986c30ee21b341128fc91f5a23f208dc00f0236011c00085e10bfa0a743b886cd0c2215a4781816f05720c0c0fc411b801e011c000839f0bc217f43b986d7135234244e54047801e000408d85e10bfa1dcc39e9009107e1d4c2b387710d9a1b0c3088f03048e011c46a832d222d003e00085e10bfa1dcc361800f03ce08fc48241e7800217842fe87730d86003c08d8fbf03ce234208dc00103d9003e00085e10bfa1dcc39e800f023509465a983868237276c8209008801f046c482839f001d046e2ba82fd0ace460c08d400f801e2b42123c5671a421dc430885e1053a052c7814047808e3ce427d86110bc20a747df81df1b220aec1a7810108a618fa11fcfc912e908d62328ed6833b069c31d414994923424553400f801e2b1a00bc1410292125c24c8451033a005c26d423193223f24490422b89fa15f41c8852e844b23044c88975065a25920eac5c503a9087e06e822a842f023433d420980be369a031c0630c81050e01e8142800f013c0034203832e1cb2085c10b043d07de139839a83db180c3b986c30e7a184427d8731107d071e08e899312f20cb44b441c18382127c25688fa838323e42538aa6837f12bc2518924835f06bc1fb80d51eae0af2011c0d5004505be267909c82ab134c4bd414b89f63e1423185bc829305047ee8c1e823f0524319410989a6264207cc4d3132d039e2698998819b12d47a884551e3e07c41b783f6819700c41fb40799e7600dc18e4071899e0c6a02ec4d3099e262a029ca81094e23c201bc10707bd003626988c08003033400085d9070e01c2000c001019a039c0388575001a424c11a84e91991003603880e701f600342ba80010cee0a542c380ca803f0dd4845400d80e2039c07d80cd0aea00043fa823d0a42176400a85fb05c6003417e81090b1a08fc1928edb006d003603880e701f617ec00a82e3019a15d400087f5047a148411f8325001a007c2c680370486460a01bccd10aea089c74a8cbf023e014c0728c9d037e097c6b1401f99a203ec1d5801b0b4a0c7c66b828f052a381c6d2839d082e03646008c9d0322037c2e18b9508060fec1ec8fe119e9003600a807101ce03ec11e8325047e17ec171800d1d2a091c6008cd101be08dc65a801f0b1608d40c88521006e327403c83fb0826333c7f08ccc806f005403880e701f608f4192823f0bf60b8c0068e95048e3004668801f0b1a162c104803307ee0fec667400d80e20034066401f802a01c407380fb047a0c940668001047e17ec1718c910b4a007c00a807101ce03ec11e83250bf60b8c000823f19a2335c20b85a5052a148400d803700ba37143268c9d1802064413681c10116037c0fb401f851e335c64885750fea007c07c8e01199e3f842a240f9803e0ddc1128ccb196a14342ad8a0a805f00c401740cd80e2039c07c809f070e033207cc0f900e1051e2c5858d0365047e8a68209038e0942084c0e7208601c202ec5a500e20a3c11e852101f6089c00a914d041200cc0df83f7047e0c946688ccf19ae32d420b805c81cf110c0004053a2ee014a066c0710002033406080c5088e08d2066c00100e2033406a843f01f606f201bc43f01ae15d42c582a50b4a0b1c10487f9006d033603880010036039c06681090aa600c41fb814a821301c42ba801b01ce10f40008109028e01c42ba801b087a09ac0008677050e) (ReplayFast.packedGroup 6 0x19e13a806681ef0f2c0a1400786de001a066c75f1e7500fe18b82dc801b00040dc800d007e02c67dc823121e100fe0068657002e029401f81e3113a267c4d384d303f6008c4d2403f8bf600fa052c017012f272c16b8023127a27fc0fd89f4801b0004006405b86d611d2006c1b900b6003465989450ada134c83f8dfe80b7003400b8a0e806b133c426400d83720032011c455019a036c01180f6801b00d4006857505f2460c2b681ad1ac900d6006857505f2005c8c182f5115e383447e896501622aa2006c00d006a016c00a918b1361016e01a800d002a06e47fc856d227a24ba01ac017141e06e400b800d006a00542ed860f0ae20b5c6ff4035802a016a006c001002e00d40dc800c80b729640dc913d129900d64d8918b141d003652c8df70ee61b0c0068201119624bc7e4899c801b37dc3b986c31aca04440068fc92069007e0f189aa802f424400b801f006a17dc021cb7309c61ada00fc0170bf615cc0c291092116110c1b883790a06167c5d4843702da355200bc0350086029400b85730bae17ec15f8621003e0bfc02d809703e9016e2fb8cc1057e074406c864d004b11247a54017814a005c24d8078802f005c0008025196633e44a2402583ae15a44cd8ab71d4624b200bc0a50ae6010c01a85fb002e460c00fc2eb0049005e0528373008600040eb801f026a35940eb85fd0ef21d243b986d7002e058c26981d700b606ac0e081d90af6393c3b7830512bd0766794896683833ca44b141ab9e5225a202dc05b12f104d605283730086005c0b18569026a14dc4e74135920e2a4c75189788243048425384a3122504861838928814b00d401881d70086000405285ff0efa1bbc132890121ee0702052d08b03ae00042fe8773008604d4052830b00ba0c3429a91a912c102960eb80010086029409081ab0a6a2c3a0d5c569155904d60eb84cf06c617f43b987190dae02942378d6d0242112c2dd81ab03b204d40b1911883b3450c4ca41ab83b2258a090c56912f2076456540a59e0e209c30890b703b2266a021c043067e010c01a8573212244243cf85cf0b8e082c7044043844a00d402180a518ee048411840a5844607c401a85d70ae6424405281aa83e317ec0c280cf0086088c24d911503e1088e2fd8429008506ae19b910903ee002a052c3410149010e0d78042826b132c8a384c68087424402140f781b63cca021d1ab019e010c88a8134804b146c07b8024826b07c42778f16814b15cc8c14083a1b238bc1694043a35615cc2eb8d61008600d428e8503044614042e68031035604d411581e7003a020c0524043a35615cc021803500621f34809857320f2079c0438223014b0cbc2fd84bd00022fd432e8c2f16f2309c61680e10d4238344d8407189a6029425784a712fd010e17c83f504b100d601a8f4905f6003a01fc2e7192500d601f80350936010c007403f806a00fc12e4035801e033c848803f006a421449c84d3000217f43b990890eea08fa01ac071093e12a424d8035001e010c53741d9824a0762038c03521220004846807083b316b477885fc80e301c43b985fd0b5e17740ec895a80e31c641458930808742442b984431c9244241c18e230b3e03ec2e3824f0b2a1b8c3c28246806b00d400085e1053a311409281b0806b0a742f09091007e000401a805d00e208d46224035808600042f085fd0ee61b0c89287192212422c1b18d6d1aca00d44ca4043893e010c49d424f88860fb2123c7370e05010e00085e1008508fe3228faf0c222ab201fc01f001e033c01f800f035f15cc16c403fa12200042fd82e7007e1f340d78f4b09e633ba01fcf490002009428d803f0232173423f849b0bfa160c3b98c49136508c60da8704835f302c6498cc3045e239a06dc0db035d08b6269840a8457029c87385a2844b15cc72441ab86c206ac0b880d507ed01f603e813c841b36e46b3825483ff250c04e89ae83f315a458c41f5837a03d41fa824e826b04d41fb8f5301aa3d5c26341df871a077a011c02322a606aa065c4310c5d00f6065913a805700f401541ed8bf60adc39941e7a1ce37520f0c90b06d6243a059c327074d008e8a380230165077e27c852f0e7614420eec09901261d2a0c1c1831715074e653815b18a5071e0e385250a4e33920e3cca10a4632b20c1cca10772329203ecd5d00f905be17884b88293123c67241419d4e3e24814413b937205044f9412190f61f0c25187b880b7055402d84d312e6393c4bb411b9622129c4954031857e17dc27180bf0d3610c41fb82f3006205c2080caff09a22642075c455002e0d54265406f9eca1c0437e40538bfe1dcc3ba873d0275011e2ba8fce80870a742c040258c3e2dd200bc45513a5003e0078017004a23cc2538a84804b005c00780431235005e00785fb002e18e4023801700a6003c24d88ef094600944754053801e005c2fd8639001e126c00b84a7095e011c0128a6e808f003c00b849b0002014c79d8f5102320d8c72040178bc200042ff87730d86011c00b8611001e17ec474856b041a01bc2348fbe80df011c46a8017008e003c000806f095a129c2f085ff0ee61b5c0a4406f801e12b44eb8047801e010e00085e10bfe1dcc361849b1f7e046479d402586ea01bc23f4017802e003c0008043008e17842ff87730d860a746f18fbf03b6009445785772352)))) (q (q (ReplayFast.packedGroup 6 0x32a46538d39193e02141ee8cab1942130437b86f31bf639b46149047190d009e01c802901522e0c5c580a101d200e405481bd00c202b405a832f167a00a45c180271942089c302824b0492326c144802a815300a46dc80271942068462981a51952123c01c84391716060c0e98157185204cc25a89e680c300e401481b517062e2c03080a1814202a4614801d02ae053c6294061967a03a40148039036a2e0c5c580e3065e009c650841300ca092c3028c87048209240304093865e2e2c071808d167a024c19c8345193a326c1308538812701540748d97190e3b747af824100c3326c6d58c98807300a40c48c2900722e2c01d80270872060c65080e30826083a01ccdb90051009e0148db90052009c0518c28804f2e2c01c8c9f004e3a7c03040279716055c62981a102a600e464f810f1c5a03c459e81f50052024c21c80e9073a009c29981038cd61692078cd5100c30fe4651403980522cf40518c2902ae05746298ca703420f5c3ac8153107a07d46a884cc8053095464f802901e203540818b8b03a63bd45fb80f1034a32a4081802918a6095464f8b8b03a6055c614847d0346327401c806101be022c59e8cab027204cc0c58eda8207095464f80e9051903c60148c530072095464f8bf7087203a41158103194e074c0ac8b8b1852377c65583ab07b203c464e8275067e0cac0d481bc81e33284245801b00c2037c045819901e232a435e8cad038e0e246ee842081e3037c045813901e208a209cccad038e04d2081c255193e00e40148c5300c22fdc06f80e9167a35145c581571852019c64e8139037a01a40b9818b09de31f43108ca9020610546638c9904e208ec110413984aa327c0148c531a8a2e2c0ab8c2908fa01640dc813884572cf403382d28353006c0d44029807208ac136826b0872060c5fb81a1029e00a40a980e9195600541fd8ca304be071c2a28f5915f508ae0d0814f003a08aa136c26b17ee00e40d0814f0052054c0748cab002a0fec651825f038e15143068a1284d738ac6148bf704aa327c13683d707b209ac653426d9aa208a2135c15d1715097e13b84311cdd09761e88caa807332ac0748255193e0a345c58c9b17ee00e41e884df0cb21c4c12e84ef195210545b7425d9a8200044f740398756326c12a8c9f17ee2e2c01c8b5b04ba196427783d70e26088c5b7425d9716095e65381d302ba38ac614425588062fda0b0c67f02c108be20b8415195a1af4654422b81d2351a10ccdb917ed02160748084821f043c71640e9889232940748bf7043208a61fd8ca28433112465280c5080641dc64f42079c56314a015cb8b0056321a102cc7d107a314a0f9c015231507c649c811d11a90526678814918c907760478eb883ab3254662822f1819051e82f8a0c82871a2c0bd41318c32347c6ff412d8dda0cca095c6c30e320ab42dd903e818f15ac10a855f1be502f606d8798815f00046b2407d8002346203ac2e713de07fc115405785c217cc175403f8b8e173c01f8a8e808727844e88305143100b600082510bf2001e1cf8007005a082c03a8043214d00b62858a591a5d001e0c5812b025a09442ec850b0bf600b423d805705d6001c20d81f31ffa09442908c9300fa07540f8407d99e633a420e8cb7176a070c8c58218800f17ec2858251005a11ec02b82eb0bb204b41b181190b1a106c76d90a103e6001c6498cb719862e7c11481c301c239043c94007825a351c04080bd000d015e09585d900ad00b6128850b0bf600b403e800d073e07ba03ec47f08ae04ac09685d905d607d4102820703e61aec6aa80bd018e04c46a3889f0c4202bc861858909e240e403e402d84a2142c2fd814702860bac12a802d03b90956096825108f204ac2ec806f0536126c08c8d950c05050e0a1800c828f1764128812b08f2142c2fd805705d60774016814683bb11e412a84f303b9095609685d907421bf202bc00d1f62015a128c1d9001d03ee2b6836b0fa2076c07d90f10a5210ac21c85790426026c75b87070819030e0f18eba8183030c0608322849f38ec4f1424789de44ec26341318262444211fc3a7074a03148b642358be6182a115cc0516ce0ee460440838bee0c64041883a83eb17240fa42239942107c654412f9e36385412a40af8a7e02ba025c5d1054e0aa42488481009604ba105c1e3135908061b588d483f7078c46541df83c6077a0fac5cd0ba243aa0efc54d03bd05be1be816e83e343ec70182d483c3034c06a8594815f0ca4057404b80961b9a065c0c90195015e02b8033806639ca0ecc1b90149075e28581d183de00320aac1b50d35050e87881ee814b000402981db2349014e02980a481b71bbc87b405383a200c40e88015001a075c0aa805309a6036c0a181d920023e120ecc0151212266a06dc96d01b625a20aac00d03a2075c00a81d909a605544bc895d0bb6050c7c241d9996615b400a8d6515aa37fa0ebc01503ae014c26984cf061a24244b041d78ada0c2c6b28a9712f62b3c56c91a71f963c4206dc0db00e9050e269836306ce11547a88f331f9a126c08c912912fd014e2b6801500a6050c1b181191e6615b400a805306d635944fe41d1801a003a029c0530b5616a47da41cd922e0d9448741c186ce07820d5c29d0c1e07320a1cc510b5216d462240bb8c6a02ec6e540278552009a09ac26f0591) (q (ReplayFast.packedGroup 6 0x4ba014c013008200a46528005194600e61fc8c9e80530f9c01440138026068459e815303ea001441e84ca805f28bc1c24013805630a462980fd000a328c6508419004e0144652802f193e0ffc5fb80130f5e013c09c4013805630a407e80051946106401380491706072c6a7817318fa329c0c983af09163a3c009866c805f314c0288ca5194201845fb84f11952066c01c8b8b1a8a329c245802b185200146518027220619f437f802f226500e60028ca3004e13cc01c8ca680c3314c0288ca5000a328c6508419005630a40138b3d01da060463e819300c2326c69c8b8b0076038403284f3194d01961de848b00ee004c327406181da01543598dd880a300ac61480fd000a328c650835100ca024401380e907f60fe45fb8c9f00aa0fd476e81cb02e631f40c9805101c603945c58c9b1a8a08e41228ca71932321c2458d5b03860932028c193005630a407e80510cea1a140b34051832610e40158c2901fa00146518ca108320194048802722061d8c2458ca9194e06946a28b8b030600ec03b809302ae193a022cbef0fb21882017c3bb1955006607f8c7c800b00642798005193e026401380e9194a01b45c5805f01c64674327868300c200bc650842d1d3e32ac0228c5300a2036406480950322068c6548c7d1f46327420a8663061e05a2028c02701323294036802f194210b474f8cab008a314c0028c9f1716467432980d3194a2e2c071805f01d2014464e8199163a08bc34f8ce1193101461418102808b06840a987d700a100be0138005193e01b45c5919d0ca6038c02f802f17ee00640398c531c5a20f40d0801d18fa0234042819700890216209809901d21be412d80d9086232b40ee826319323e4c64d4073803201840138005193e01b45c5919d0c9e19cc3b1804480c300ac0308c2880db00bc10c404f8ec6123c33e86ff1d5d00160028bf7005f00bc027404589de32a2017c4f3003100161aa8019005630a401380e900aa37140b9802f171600ec02283ab07c2329407180770ca236c4002838508be04a4030c0fd01fe0812002c0e91dba07a4002907700aa03a46e2842f02d9011602a80e91b8a3b741aa837f01720f02017c05501d2350c00cc02b00322fdc030804900da00bc64f83d900e500be0428173008a31f40178ca9032e00ac61480ff194e009c747866d0d06059a042c01917ee018402480e91b8901b600c8bf700c201240748dc5005e32a46538ca1090e088c0158c29008a31f407f8173040501860178ca900322fdc65383f3167a2e2c050806d01c2329464d8fe11d6232841de818d090e00ac614802701da014c64f846b00c21302017c02f00423d4a017d147193e12fc0158c29008a31f407f801917ee329c01380e9167a37140b98e8f0cda1a0c017836102ce064c0ca8c53193a0b2c0a8406d9716038c0504045833e03a400c8bf7008a371400e8170808b00640c08bf6803300641f980a9195213c4027401980320d6c69b804e808303a45a04019810a3284653802b1852009c1d5804f00da327c655846b0032314c2788ca9090e130437b86fb1b621ca45b484b318fa0054772401999420d2c0158c2908d60194020808b004e03a407e848b016a32a40d280dd1e8a0e5c05b81c72206093400c86750cfa0a8464c86f30e56070c02281cf09650376235814c816b13746ac84c081532e2c06e80a1994e328c0158c29171600ec01380a1016a3292050c425171641dc653802b185200ec0138c9f079201dc3278dbf09820514650407386aa2e42027cca50152329411480df06a602846538ca5005630a4020802700e632a420a8b271716013c1ec8b9080e7037c09f80e902ee0264013852b098601cc63e40df814200ac6148041194a32842098ca7004e03a4593828d1715028665280a10153100c64f40a1814203a41f280868143329406f80271716100c64f80a10a5619641fd8713194602a46508413087502a61eb8d508143329412e8b8a80e700ac614817501fe193c32886830cb6059c0158c2902ea03a40cb81951952327421786a30cd60592036c355009e0f8c5c84051802a237a015c02b00da01447a88132805700ac6528073194201b46538d3917160ef4036802b194a34e45c5805101da2fdc0398ca100b2329c013852b0c9e195433987290142117c09b8105020e314c63e848b079d02860368ca7004e4584103402b80e600ac054806d087202841f78f04815301442ab402b88be32840368ca7076a104c01380a913ce12c430683750e4e32ac6df802b073101ce039915f194901ce0878bf707f601ca087c0e900a23ad2036c10f09e632940368c9f08fa01b464f805101d23bcc7828bf706aa08a2087c051096a04ca036c10f00a32cf40a78bf701d20144036417796822e2a0b2cc99043e326a0a7cdfb02e605fc63e8207004e064c0a784f109e632a465386610cea1a148b1414f971632940a78caa82af064c01386730d061ce46e1816504b60c3c15983231939053e0c9802707a214ac327868322c505162218d50827313c465440139b7e19cc1c980130289043e07484031d6a2fda078cd1502ed02d620a8b26815b00b405240a9890e122c6548e3318a50286074878e80e73f846514061a34212ca01cc3bd09163974295402b80e6249a013c02b1716095c01384f3194900ae0138ca507ce009c652802989e2) (ReplayFast.packedGroup 6 0x236400e80ad11a9007626780118022007446a802311be127c46b40238016236400e820111aa15b434a800b11b215b4008849b10a623843078783003a23542308e791af6236c2f984f90bd6233200ec00b11b2007446f8023005a236c2a5839f00524692011c8df0016029446c401d801623642b680450022126c00e40118062008c08c800b11b2235c46e8f4f11aa2cac008871d0e821f447a380288063237c00588d90ada33fc4708f0903b6014c014839f04023f8c11e88da8047008c46f8041001623642b6804b1cf2236c027800d0062214c46681ab11c1013e16283c70b6a2102025c4b70083002c46c856d11aa080434a401d8016236400e8e7911b5008e00588d90ada36f200ec8d7056a237400e88e1116a142c2ea804111a23584011802900b6235200ec56d11c222d42f4850b0aea237446580290af6016c0ef88d5001a002425d801c808b3d1c00588cf00520b6a019c50b099e134c46a88b508aa12dc18a8f5102320d8c7a388cb005240c40194041916a134c307856d058a1e0c0068d25097642bc22184f521762332013c19f004d00ce2b780c2802f18440a5400d808a271c00b800d0372234c4ea87ff0232048c7a789e4802f234c02089f1002e275449b80331dda26da019c03313ca0874006403393ce24dc00b89d5008227c43f887210dde014200bc937002e279426889e711a63f0c4e34017809600346c689b7126e234c7e486c11bce1b1c3a0806b001639e44f489eb09f217ac2258033002e268c061836308fe057a00bc04113e2005c294821322fe271a019c00b0581005e0208017126e00344f88033136e0b7c46989d5023a1ffc4e340338016015402f89eb03b64074360806b13d213e42f5844b00662794027847f209a0e0202fc00d009e39e202ac9f1002e24dc0ed805509a226dc469812713cd015609282b10d861bac00682df13aa014687b89c6809f2794025c4b70019005e00581ef001a1f744f889370c1201fc2f989d5136e3bb4469400d801a076c02589ee801b27b44f78001001a003c00b813d13d227c427d85db007a3e143b9877106c6057c87e89c6801b27bc00681db0097271c0008e29008b00144f84041801604f201fc6450d2a35cc1b1908f056100f600a8df68077176c00a88b10bfd00e602585d2806f078c27d856b053e08546f88fe90d8e1ac43ab82aa806317cc303401d81d63d42004cf4f096e00da002c5b1000a2dcc27186a7006100165b984e30016001433482b51d1212ec1578d0d028213cc004813d01de05ba002c01d001e138c5098039034600f405f803b0b92131474f832304fe0b946718004807b00e40d1801d05060c8a01dc1a3003a003c27180bf0b9216fc26291451d3e3b947b080c11f0e0c8c06b82e5037a009c1c3814904f6295a01ccb7309c618cc31a85c90b1e16442629145036600f2013c181033900765b984e3003a06d437081bb1ade036200ec0d5018a035c05884e3107606e434d80a7084a10b483e80cb09ea1724123801d004e020477b805300e9009e6648ef700a607fc01340258486168200dc4cf1f8e3fac1b289e68017002c2b985d7003613cc2d38e23004a35f41218620804b15cc00d84f30641006e00585730bae006c27882530b4e167c1a28edb0486444200dc57309ea110c177801a8027094c27a400b801644242b98f430b8e13cc2d385d7068a42cc2b9800b1e8613cc2d380f50bae0d14711904b2122004c7a38ebe80373c3c198400b804a389400540138b2606f415f85948017002c01c8025212215cc2eb84430882166c27880170a32422c2e685c70a0634f431781850036069c335816b007e0844009400ba09600942eb80670ae6009428c80392122171c13b85730bae07dc447800b034a047c0f04039835e0096012803b002e00e201dc5730bae344201cc025037242445098573007200ec06785a3142e28644d7857b03a900ee8488025142606e42bc803b04fa14a450b894311be26bc4e884fd023a031a01dc025212200e42b98595086e39540dc8154807306ec0da8039046216442c787851136020a01cc5730bae0ce405d40258ae6168400b90910072163c2c88025104606ca012c025212200e42b981bd09d2068c7a08632807308942b9818503ce07840de402f933a078c4de402b828e2cea014c1fb11b1009e29e833c803300047c2401394261ddc8be8cd4800b006464f801300820f54652800519460fec5fb83f506a60154013802917160eac0158c290076038c03b86511b6205cc0e58c7d01fe04a422f802e803301041d5802b185200a45c5803b004e0064328807a803300ac6148039194e11ac013802917160014651834d195603dc64380e91b620ffc5fb8e8502e6060400c8e8e80730104009800519460f6c1eb8039194901060288ca50026013c6ae80210082327c0028ca3167a0ffc0228bf680a3001465180410071013e0208c9f00260014651842707f23292020c01306a63574219906f1b42001459e8041107a366c0fa84cc8083004c2198ca900522e2c8af8ca501c632b42078521005630a401d8005194602440138c530336013c0208c9b04c60822027c0291716038c65680051946024464c87a704d20b0c62b4041995a004c2198ca900522e2c071852100be0014651809101d2010409a8c9c8083035406b833f1da2224c11b823910a2))) (q (q (ReplayFast.packedGroup 6 0xac3104001801e06e40ec8047021a000402981db1bc62a2c0888018809f0d8c1b38caf001901361b4800c809700548d2403989760022015c04f0bae187430d802b009a07bc77481c9041900ae015803900ae17542ec853d0baa2e32015c04f1bf6186c015861d00a2096401c85d70baa012a01cc057009e03bc01585d70c3a175430d803903a20baa028cdb9009f016c02a80590bae17641be800d00a2013a02ac44300a9015e02a8057170a015202dc0550baa1764133405980aa17542ec805704ce2ca202bc5d50bb2110c21440558056044a028c3d307922d62027cb5707962d8a015c5d51c4a00ac0008b4e805717542eb802b013e051a015c09f0bae07bc01583470cbd00be7df802e8057175c2ea81ef0055012e0a38b32802f0a7c00b40478016074487882f9008e08c2024d0af05c101163b9803f04a100f60f780528007000c0314029896e0022013c29d171100868b78057043500662b481308027048c0954007801607e2001c059002600843b9870900060114448400380b2004c2b6800300020234047873d0dae001c1b1850f0b720bdc433400788aa1c2439e8059002615b4001800100320cbc007809101163f3444083c706ce206411685f9000e1fb2009c0590006000479c87550eea004a00cc0030052002c000802700323cf44274027800607640134019800600a401e80150016009c00c88aa807f0054009401986be006442588188053009c3b9800b0dae00fc01440458122022c2b68f34807f076400140299e422192013c003001e002c437800310e23ce43aa8775007a00a2010c0030002004e00c86028007000c00987f68007002c00181e31029000e001808d0116002c01f811d01e1000e00180130016042a009c0050042004c43640218006004c01080050fe50086022805f000a004c046808b1132050c7904013903600840098091011e3c84005886509a63402010c0130122023c36d86dd0eae1a3c79c85631032014402285f1011a022c0bd802122de2232010c08d011e15dc010401380060234048808f0fbe1fb400985750db61d5c79c85630fd62064010d00703b6360a009c0030096023404787df1e621f82001c8211e8e012c02784bb002602ac02a84f5036e000c03480a3042e12fc8a38f531f9a3e52001c4bb036e19bc27a861f20d2000c0138e3f031e008402483ea804f009c26180910116304c2008c0e8007187c25d80910116425476e84c3000630542348f4f0f7a05645e08be680ab110c0274013809e022425d84430025013e02a804f1d2e02ac267880d00c2016c42e805d0d5e1cfc8398e7910ca0f1c40c405d8116023c222805180162192027c04f00a22034030805b00ba218c252885c80c320a402fcf2502323d3a02ec05b1cf22174431808d01162064059838d1822061c642405b811a023c6c181e300b3002c40a4055896e2034027c05102463c94414800b009d0146045808f0f5a1ed479086db0d62111400587c6809f022c047812304663c94432404b808a002425b804b0f7a06e43f2811d1e4a217a025c0090936012c02781b90f4900fe3e5803f0f8d013e004849b0096048c79281b90fbd012e268804b0d1a35cc38d81251a09012e046808b02f5011602288ad1e721d6c36f8f2110d5011600588a8807f022c0478f390d561112014c00510e500760ec81f3001d00260dc801d019a002422a8178803b363400e81b9005200fc00881ad1f8624cc00e8d8d037200a401f8011035a32c439086cb0d22008c0998fbf0562076c0228003013a10ac4ce4045813605f201fc011127204ec08a89b8805300440dc8023003a363425089b91f7e0a7436086cd183e00144fe831113910076008801d13e600a44ff8a03099e048c30885691af6171c01f4029802200744f98d8d1376280c14e836b02462e244d384cf005203ea00ec0451b1a26ec14e8e791402280c00e800d1e8e46ac4d389ff0a9a1232022cd8d1376004449d811d001627fc6bd85ef140e134c2b681aa80833f2c80240399b723a0412c403380160df2014ce190e89006600c800504ca00cc2b48029015d0066019849b1ea20d8c02080050242176c00c80388083126c7a88375008a001408d8f3b02320004020404589363d441b78f3b01d6041c1b1805908aa21142ec80330002094441f86a900de1d043bc8005160900ce24d891b1e763d44075817f00f100a60148033001607f2019c49b000200141328df70ee61d4c2ed85fb0852246c00c836307fa101c200855d0af2110c81c83f11cd6305a014c0050936000479d8f51023200a4019800b008301047068aae8067046c1ba81208053126c7a883631e76046430b800104a203440208e4100661154422849b037e2c4c4f381c5005101062538010806700cc0384039801607b2019c0050936000401985df00723cec7a8811906c60dd402080450032014c0ed8de30222152401e404580a6076c00080f90c2e34ba020c0a501cd00e601c800b05e900e600280388067001424d80330016040401cc61700a6017418681db09f601f2019cf5106ea0294084403182461a52013c0270302164a014c5d90bf200e2011c12303e1007685790b50435004600e80230022002c46c84b71cf200cc46d40238046004200ec011003a008e26788d4803b002c46c80110c2e237c00e88db0502233a00ec8df0016) (ReplayFast.packedGroup 5 0xbc66f4033806600dc11f8b98806f00cc0148ceb00ca368466d4033800200a473c402f80da01745cc90e519b500a6005803319b600bc014804a806700cc017c4b7000100b67ac80008053000401684b70976002c014402d800233ac11a802d186a37e462e815b1bf62e62016c15d02b22e6435c8c5c805735040004027804227f40058a0f06d6133c2b680310021008600480210001008e00482e0803b35446ae835d0989006e00489d7000a27f401187ff1391005600589f48013000400880270246002c004849b003a00e41be815f00361c84365802b0372000400a801d0266002c16f81ef005e3092013c01d13f2000400e8015001627d416f89b9006e00e40af80270056269200ac001002a00e40164035806a310c0358c3c806b01bc0388c3e805b06e400e8037026600f2014c37d02be336a00ec0290001004e091801302c100563eb8000800f39e4000c00b000a000400a8042800300140228035000e000400e802c8003001c01d802d000215b4023803f08aa078c852812c8077014c0028057005a1254000402d802a00b200ec5e5017a1b1426a8b8102c615fa00ac02b001600dc00a805900160004003804f20a5001e00381b90039001e005801d0056016401b800500ae001c03a40038546000a00ec01d000a0114016803b000e184c06d82ce8097016c0e6403d987600f46188da11866019c0398b71186a03cc043403d80c6018461a9175186500de0dc8023002206e408e80290056012c0058001002a00dc01e407580a631b2006c38b001901ce1db800c80e30ecc006406f87720032036c3bd001901ae1e2800c80d30f440064067877e0032032c3c90019018e1e1800c80c30ec4006405f8956003202ec3af0019016e28581c080a7134c02940018002283202cc001028d010e000804280af000458f40538002250a025c00112a101160008a18807f0004519403d800225aa01dc00113a100d60008a04805b00044f0401d800227ea003c001000d005e2a6800c802b285c000c00b0002005c04b40018002005c00581b913b6005c00a8005141e24244e540018016000200bc251002e076c0254017802e011c029401783ae00f40228251002a00fc3b88005005a007400b80350ace297c4588a30806b001400e802d1966011401d8035145100ee0168045000a0074659875d04a2005401f8771002e1b0c39e803b1be6297c529846d107d005e6598279147e289451e89d70eba176c00b402d808a1cf41288015005a142c52c801d009e20fc52e403d8a1600f2011c02316550156006800b02dd003e2ba800e805700ac89640518056019a023c02b070d00660158316801f)) (q (ReplayFast.packedGroup 4 0x9c00c804f024600242f184f9002e013402f8feb0e3a1c5c3a087491a4a144c297853103ca003481b80030c5100ae0268473005640da012c0430ffe272a007c021003500262bd8579005a00244e7800b1416003c10590d4801f15d402885a0801315ec016800b141600440048287139e0c1434e81171282011c10540098af215ec01680090016282c2d08575001e082c0128305139d009664b8525191100260058a0b001216842ba820b21aa273a004c00b141613e44e782870bc61484307829f1c221bac8668008801f002c0f78575004a003a016c57b007500ae30b846508c6010415640198566008a004c0190011001e02480228003001c2798007008a013c277802b1aa20004264819f008e3b7a000c007008a013c0158d5109de00043f384c9033e3b7c01681b31aba14141d6402d80a607aa015c0450042013c64180548047008c0044029806e0026016802b0096320c02c8029007a00ac025800500122e540348cd4807b001401e405989e600aa004c009049d015e004859280a70024883400180020024859404fa04a0002025c4bb000101262f98000808b17c400040438012276a01fc00913ad00f60048324807700244ef4039a15e000201bc00900920002019c49b1af60002014c0010c1a00a2017c005004d00a60148ceb0066) (ReplayFast.packedGroup 3 0x52002c0008003000e0044004804d000a000c02f8123008e003414f8df3206e1b1c36486170e821c7c23985b7003e1452006c003139900260018a08800f00844fb4005804200141be8133000e006c02680110042006c09284d100be004c62084f309de015c00e8034800f00140078011004201340d881ad0061001600180011411000e0018005005e002c00881230049001601080150007008400180050036001c02390b0800f008401f80090bc612744e440058006008400289fc800700440038023024600cc00186170072005c02690050e861c7c01585bb08e5000e0088007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26205 : (runProg 6 (evenMask 217) (s26205,get4 s26205 0) p26205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4137 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u38 Z1935 38),(R Z6992 u28 28),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z189 u76 76),(R Z4499 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),(R Z5475 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u110 110),Z7336,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3437⟩,⟨⟨(R u1 Z396 1),(R Z4828 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,(R Z5756 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z7801 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u80 Z680 80),Z4996,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1761 u102 102),Z6757,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2848 u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4183 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5216,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z7049,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z294,(R Z4614 u107 107),Z294,Z294⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5528 u93 93) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2246,(R Z7590 u28 28),Z2246,Z2246⟩,Z3519⟩,⟨⟨(R u26 Z454 26),(R (R Z4870 u76 76) u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1598,(R Z5990 u28 28),Z1598,Z1598⟩,Z2613,Z3715⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5060 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1813 u107 107),Z6849,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z3967⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,Z5248,Z1112,Z1112⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7148,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3325⟩,⟨⟨(R u71 Z320 71),(R Z4745 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z5596,Z1372,Z1372⟩,⟨(R u109 Z2334 109),(R Z7693 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3563⟩,⟨⟨Z503,(R (R (R Z4917 u20 20) u84 84) u117 117),Z503,Z503⟩,⟨Z1643,(R Z6534 u28 28),Z1643,Z1643⟩,(R Z2660 u116 116),Z3780⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z6879 u116 116),Z1829,Z1829⟩,(R u121 Z2951 121),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5419 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R Z7254 u28 28),Z2140,Z2140⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5667,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R Z7750 u28 28),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,Z3609⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4969 u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),(R Z6682 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2744,Z3822⟩,⟨⟨(R u26 Z881 26),(R (R Z5125 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1855,(R Z6899 u116 116),Z1855,Z1855⟩,(R u57 Z3022 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4142 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R (R Z5178 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1948 38),(R Z6996 u28 28),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z194,(R Z4554 u107 107),Z194,Z194⟩,⟨(R Z1203 u20 20),(R Z5480 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,Z7492,Z2196,Z2196⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z4836 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,(R Z5775 u117 117),Z1560,Z1560⟩,⟨(R Z2556 u117 117),(R Z7813 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3672⟩,⟨⟨(R u80 Z689 80),Z5016,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,(R u120 Z2856 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5225 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z7097 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z298 u102 102),Z4687,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5545 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z7594 u28 28),Z2256,Z2256⟩,Z3525⟩,⟨⟨Z462,(R (R Z4875 u76 76) u107 107),Z462,Z462⟩,⟨(R Z1603 u93 93),Z6014,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2629,Z3729⟩,⟨⟨(R u71 Z745 71),(R (R Z5067 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),Z6860,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2938 57),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z5268 u107 107),Z1118,Z1118⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z7156 u116 116),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3337⟩,⟨⟨(R u71 Z325 71),(R Z4750 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,Z5612,Z1378,Z1378⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7716 u116 116),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R Z1654 u128 128),(R Z6550 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2664 u116 116),Z3789⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z6887,Z1833,Z1833⟩,(R u121 Z2956 121),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4414 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5437,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2149,(R Z7263 u116 116),Z2149,Z2149⟩,Z3388⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4782 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5674 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2437 112),(R (R Z7757 u28 28) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨(R Z625 u45 45),(R (R Z4975 u93 93) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1726,Z6724,Z1726,Z1726⟩,(R u62 (R u38 Z2780 38) 62),Z3830⟩,⟨⟨Z897,(R (R Z5132 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1865 u116 116),Z6913,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u57 Z3032 57),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R (R Z5183 u20 20) u84 84) u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),Z7018,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5509 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2209,(R Z7522 u28 28),Z2209,Z2209⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R Z4847 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R Z5806 u107 107),Z1566,Z1566⟩,⟨(R Z2582 u58 58),Z7827,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3691⟩,⟨⟨Z705,(R Z5023 u107 107),Z705,Z705⟩,⟨Z1782,Z6822,Z1782,Z1782⟩,(R u120 Z2860 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),(R (R Z5231 u93 93) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R Z7129 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z308 7),(R Z4720 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5573 u93 93) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u48 48),(R Z7616 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3531⟩,⟨⟨(R Z488 u76 76),(R (R Z4906 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2635,Z3754⟩,⟨⟨(R u71 Z751 71),(R (R Z5072 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6866,Z1821,Z1821⟩,(R u57 Z2942 57),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5275,Z1124,Z1124⟩,⟨(R u57 Z2099 57),(R Z7170 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3352⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,(R Z5619 u107 107),Z1387,Z1387⟩,⟨(R u62 Z2367 62),(R Z7736 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3575⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4935,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R Z6566 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,Z3801⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z6891 u28 28),Z1837,Z1837⟩,(R u121 Z2963 121),(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4455 u117 117),Z156,Z156⟩,⟨(R u71 Z1158 71),Z5448,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u58 58),Z7279,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3417⟩,⟨⟨(R u71 Z366 71),(R Z4807 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R Z5679 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7767 u28 28),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3620⟩,⟨⟨(R Z646 u93 93),Z4981,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1741,(R Z6738 u28 28),Z1741,Z1741⟩,(R u62 (R u38 Z2792 38) 62),Z3858⟩,⟨⟨(R Z913 u84 84),(R (R Z5137 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1870 u116 116),(R Z6949 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z3046 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4171 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5192 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7037,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4587,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5522 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2214,(R Z7568 u28 28),Z2214,Z2214⟩,Z3501⟩,⟨⟨Z440,(R Z4863 u76 76),Z440,Z440⟩,⟨Z1586,(R Z5858 u117 117),Z1586,Z1586⟩,⟨(R Z2608 u116 116),(R Z7849 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),Z5046,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z6843 u28 28),Z1790,Z1790⟩,(R u120 Z2908 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4239 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5238 u107 107),Z1105,Z1105⟩,⟨Z2030,(R Z7134 u28 28),Z2030,Z2030⟩,Z3318⟩,⟨⟨(R u7 Z316 7),(R Z4736 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R Z5586 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z7651 u28 28),Z2282,Z2282⟩,Z3546⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4911 u20 20) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u80 Z1635 80),(R Z6254 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2656,Z3763⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R Z5092 u20 20) u84 84),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1825,Z6874,Z1825,Z1825⟩,(R u57 Z2946 57),(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5299 u117 117),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R Z5649 u117 117),Z1391,Z1391⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7742 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3593⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨(R u65 Z1695 65),(R Z6622 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2729,Z3808⟩,⟨⟨Z859,(R (R (R Z5118 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1848,Z6895,Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),Z4055⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4478 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R Z5464 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z7308,Z2166,Z2166⟩,Z3427⟩,⟨⟨(R u71 Z370 71),(R (R Z4816 u76 76) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1541 126),(R Z5698 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z7780 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4987 u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1754,Z6744,Z1754,Z1754⟩,Z2825,Z3862⟩,⟨⟨Z917,(R (R (R Z5153 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨(R u38 Z1925 38),(R Z6972 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u121 Z3059 121),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4138 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z943,Z943⟩,⟨(R u38 Z1937 38),(R Z6993 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z190 u84 84),Z4506,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5476 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z7338,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R (R Z4829 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R (R Z5757 u107 107) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z7808,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩,⟨⟨(R u80 Z681 80),Z5000,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1762,Z6759,Z1762,Z1762⟩,(R Z2849 u56 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4184 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5221,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z7085 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨(R Z295 u102 102),(R Z4618 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5530 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2250,(R Z7591 u28 28),Z2250,Z2250⟩,Z3521⟩,⟨⟨(R u26 Z456 26),(R (R Z4871 u76 76) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1600 u93 93),Z5998,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2619,Z3716⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5061 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1814,Z6856,Z1814,Z1814⟩,(R (R u120 Z2928 120) u128 128),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4314 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5249 u107 107),Z1113,Z1113⟩,⟨(R u120 (R u112 Z2073 112) 120),Z7153,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3326⟩,⟨⟨(R u71 Z321 71),(R Z4746 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z5597,Z1375,Z1375⟩,⟨(R u109 Z2336 109),(R (R Z7695 u28 28) u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3564⟩,⟨⟨Z514,(R (R Z4919 u20 20) u84 84),Z514,Z514⟩,⟨(R u80 Z1644 80),(R Z6538 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2661 u116 116),Z3782⟩,⟨⟨(R u1 Z817 1),(R (R Z5101 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z6881 u116 116),Z1830,Z1830⟩,(R u121 Z2952 121),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4387 u93 93) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,(R (R Z7255 u28 28) u116 116),Z2141,Z2141⟩,Z3384⟩,⟨⟨(R u7 Z341 7),(R Z4772 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5668 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R (R Z7752 u28 28) u116 116),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,Z3610⟩,⟨⟨Z599,(R (R Z4970 u93 93) u107 107),Z599,Z599⟩,⟨Z1712,(R Z6694 u116 116),Z1712,Z1712⟩,Z2745,Z3823⟩,⟨⟨(R u26 Z882 26),(R (R Z5126 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1857,Z6900,Z1857,Z1857⟩,(R u57 Z3029 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4150 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1949 38),(R (R Z6999 u28 28) u116 116),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5495 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2198,Z7506,Z2198,Z2198⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R Z4839 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,Z5778,Z1562,Z1562⟩,⟨Z2560,Z7823,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R u80 Z690 80),(R Z5017 u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1768,(R Z6808 u28 28),Z1768,Z1768⟩,(R u120 Z2857 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4207,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R (R Z5226 u93 93) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z7108 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z302 7),Z4691,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5546 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,(R (R Z7595 u28 28) u116 116),Z2257,Z2257⟩,Z3527⟩,⟨⟨Z473,(R Z4893 u76 76),Z473,Z473⟩,⟨Z1604,(R Z6022 u116 116),Z1604,Z1604⟩,Z2632,Z3732⟩,⟨⟨(R u71 Z746 71),(R (R Z5068 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z6861 u116 116),Z1818,Z1818⟩,(R u57 Z2939 57),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨Z2083,Z7158,Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z5613 u117 117),Z1379,Z1379⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7733 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z531,(R Z4928 u107 107),Z531,Z531⟩,⟨(R u1 Z1663 1),(R Z6554 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,Z3795⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6888,Z1834,Z1834⟩,(R u121 Z2957 121),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5441,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z7273,Z2151,Z2151⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R Z4801 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5675 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2443 109),(R Z7759 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3615⟩,⟨⟨Z626,(R Z4977 u93 93),Z626,Z626⟩,⟨(R u38 Z1729 38),(R Z6729 u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 Z2781 62),Z3833⟩,⟨⟨Z909,(R (R Z5133 u20 20) u84 84),Z909,Z909⟩,⟨Z1866,Z6920,Z1866,Z1866⟩,(R u57 Z3033 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5185 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z7022,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5517 u93 93) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,(R (R Z7529 u28 28) u116 116),Z2210,Z2210⟩,Z3495⟩,⟨⟨(R u65 Z430 65),(R Z4848 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1578,(R (R Z5807 u107 107) u117 117),Z1578,Z1578⟩,⟨(R Z2584 u58 58),(R Z7828 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u107 107) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z6832,Z1787,Z1787⟩,Z2868,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4220 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5233 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),(R Z7130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z310 7),Z4730,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,(R Z5576 u93 93),Z1341,Z1341⟩,⟨Z2266,Z7639,Z2266,Z2266⟩,Z3533⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6114,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2651,Z3755⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1822,(R Z6867 u116 116),Z1822,Z1822⟩,(R u57 Z2943 57),(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5276,Z1125,Z1125⟩,⟨(R Z2105 u45 45),(R Z7217 u28 28),(R Z2105 u45 45),(R Z2105 u45 45)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z5623 u107 107),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7737 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3579⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4936,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),Z6602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2687 u56 56),Z3803⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6892,Z1838,Z1838⟩,(R (R u121 Z2964 121) u125 125),(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z159,Z4467,Z159,Z159⟩,⟨(R u71 Z1161 71),Z5449,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),Z7283,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R (R Z4809 u76 76) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u30 30),(R Z5694 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R (R Z7768 u28 28) u116 116),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3633⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨Z1746,Z6739,Z1746,Z1746⟩,(R u126 (R u120 Z2809 120) 126),Z3859⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,(R u121 Z3048 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,Z5210,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z7041,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z247,Z4588,Z247,Z247⟩,⟨Z1235,(R (R Z5523 u93 93) u107 107),Z1235,Z1235⟩,⟨Z2242,(R Z7578 u28 28),Z2242,Z2242⟩,Z3503⟩,⟨⟨(R u26 Z446 26),(R (R Z4864 u76 76) u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1588,(R Z5859 u117 117),Z1588,Z1588⟩,(R Z2610 u116 116),Z3710⟩,⟨⟨(R u7 Z723 7),(R Z5053 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z6844 u28 28),Z1791,Z1791⟩,(R u120 Z2914 120),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z5242,Z1106,Z1106⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7135 u28 28) u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R Z4739 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),Z5588,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2285 112),Z7655,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3547⟩,⟨⟨Z493,(R (R (R Z4912 u20 20) u84 84) u107 107),Z493,Z493⟩,⟨Z1637,(R Z6362 u28 28),Z1637,Z1637⟩,Z2657,Z3775⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1826,Z6875,Z1826,Z1826⟩,(R u57 Z2947 57),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5302,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7250 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3373⟩,⟨⟨Z334,(R (R (R Z4763 u20 20) u76 76) u84 84),Z334,Z334⟩,⟨Z1392,Z5652,Z1392,Z1392⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7743 u28 28),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3594⟩,⟨⟨Z555,Z4961,Z555,Z555⟩,⟨(R u65 Z1698 65),Z6634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z3809⟩,⟨⟨Z864,(R (R Z5121 u20 20) u84 84),Z864,Z864⟩,⟨Z1849,Z6896,Z1849,Z1849⟩,(R u57 Z3019 57),Z4056⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4480 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1169 71),Z5467,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z7314,Z2171,Z2171⟩,Z3428⟩,⟨⟨Z387,(R (R (R Z4817 u76 76) u93 93) u107 107),Z387,Z387⟩,⟨(R u126 Z1542 126),Z5700,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z7798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R Z677 u30 30),Z4990,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1758,Z6745,Z1758,Z1758⟩,Z2836,Z3863⟩,⟨⟨Z935,(R (R Z5155 u20 20) u84 84),Z935,Z935⟩,⟨(R u38 Z1928 38),Z6976,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3071,(R (R Z4130 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4139 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R (R Z5163 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨(R u38 Z1939 38),(R Z6994 u28 28),(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3107⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4508,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1177,(R (R Z5477 u107 107) u117 117),Z1177,Z1177⟩,⟨(R Z2188 u110 110),Z7379,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R Z4832 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R Z5759 u107 107),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z7809,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨Z684,(R Z5012 u107 107),Z684,Z684⟩,⟨(R Z1763 u102 102),Z6760,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2850 u56 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4186 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z7087,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨(R Z296 u102 102),(R Z4620 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1248 57),(R Z5531 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2251,(R Z7592 u28 28),Z2251,Z2251⟩,Z3522⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1601 u93 93),Z6002,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2620,Z3722⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5063 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1815 u107 107),Z6858,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4316 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R u112 Z2074 112),Z7154,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3327⟩,⟨⟨(R u71 Z322 71),(R (R Z4747 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R Z5608 u107 107),Z1376,Z1376⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7696 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3566⟩,⟨⟨Z515,(R (R Z4920 u20 20) u84 84),Z515,Z515⟩,⟨(R u80 Z1646 80),(R Z6542 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2662 u116 116),Z3783⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,(R u121 Z2953 121),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5429 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2143,(R Z7256 u28 28),Z2143,Z2143⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R Z4774 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5670,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R u109 Z2431 109) 112),(R Z7753 u28 28),(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,Z3611⟩,⟨⟨Z620,(R Z4973 u93 93),Z620,Z620⟩,⟨(R u38 Z1723 38),Z6713,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2772,Z3824⟩,⟨⟨(R u26 Z884 26),(R (R Z5128 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1859,(R Z6907 u28 28),Z1859,Z1859⟩,(R u57 Z3030 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4151 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R Z5181 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1950 38),(R Z7000 u28 28),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4567,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5498,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2200,Z7508,Z2200,Z2200⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R (R Z4840 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,(R Z5779 u117 117),Z1563,Z1563⟩,⟨Z2576,Z7824,Z2576,Z2576⟩,Z3677⟩,⟨⟨(R u80 Z692 80),Z5019,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1773,Z6811,Z1773,Z1773⟩,(R u120 Z2858 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5229 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7114,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3257⟩,⟨⟨(R u7 Z304 7),(R Z4715 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5547 u93 93) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,(R Z7596 u28 28),Z2258,Z2258⟩,Z3528⟩,⟨⟨Z484,(R (R Z4900 u76 76) u117 117),Z484,Z484⟩,⟨(R Z1605 u93 93),Z6030,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2633,Z3752⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z6864,Z1819,Z1819⟩,(R u57 Z2940 57),(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4336 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5272,Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z7165 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7734 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3572⟩,⟨⟨(R Z540 u76 76),Z4931,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1666 1),(R Z6558 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2669,Z3799⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z6889,Z1835,Z1835⟩,(R u121 Z2961 121),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4419 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5444,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,Z7274,Z2154,Z2154⟩,Z3412⟩,⟨⟨(R u71 Z364 71),(R Z4803 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R Z5676 u107 107) u117 117),Z1461,Z1461⟩,⟨(R u112 Z2485 112),(R (R Z7761 u28 28) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩,⟨⟨(R u109 Z632 109),(R Z4978 u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1736,Z6731,Z1736,Z1736⟩,(R u62 (R u38 Z2789 38) 62),Z3835⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z6926,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3034 57),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4167 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5186 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z7023,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5519 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,(R Z7530 u28 28),Z2212,Z2212⟩,Z3498⟩,⟨⟨(R u65 Z431 65),(R (R Z4859 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1579,(R Z5809 u107 107),Z1579,Z1579⟩,⟨(R Z2585 u58 58),(R Z7830 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3703⟩,⟨⟨(R u7 Z719 7),(R Z5028 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z6839 u28 28),Z1788,Z1788⟩,(R Z2877 u117 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z7132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5577 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u112 Z2279 112),(R Z7643 u28 28),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3534⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4908 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2652,Z3756⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R (R Z5089 u20 20) u84 84),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1823,Z6868,Z1823,Z1823⟩,(R u57 Z2944 57),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R (R Z5281 u107 107) u117 117),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7218,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3355⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z5624 u107 107),Z1389,Z1389⟩,⟨Z2401,(R (R Z7739 u28 28) u116 116),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R Z545 u107 107),Z4954,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1692 65),Z6610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2689 u20 20) u56 56),Z3805⟩,⟨⟨(R u65 Z854 65),(R (R Z5115 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,Z6893,Z1845,Z1845⟩,(R u126 (R u121 Z2992 121) 126),(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4474,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),Z5452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u58 58),(R Z7285 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4811 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1471 u30 30),Z5696,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z7770,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3642⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨Z1752,Z6741,Z1752,Z1752⟩,(R u126 (R u120 Z2813 120) 126),Z3860⟩,⟨⟨(R Z915 u90 90),(R (R Z5151 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u45 45),Z6955,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z3055 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),Z5212,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R Z7043 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u38 Z267 38),(R Z4602 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5526 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2244,(R Z7588 u28 28),Z2244,Z2244⟩,Z3505⟩,⟨⟨(R u26 Z452 26),(R Z4866 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1589,Z5868,Z1589,Z1589⟩,Z2611,Z3712⟩,⟨⟨(R u7 Z725 7),(R (R Z5058 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R Z6845 u28 28),Z1797,Z1797⟩,(R u120 Z2920 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z5243 u117 117),Z1107,Z1107⟩,⟨(R u112 Z2061 112),Z7145,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3322⟩,⟨⟨(R u71 Z318 71),(R Z4741 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5589 u107 107),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u107 107),Z7659,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3550⟩,⟨⟨Z499,(R (R Z4915 u20 20) u84 84),Z499,Z499⟩,⟨(R u80 Z1638 80),(R Z6410 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2658,Z3776⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5096 u20 20) u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1827,(R Z6876 u116 116),Z1827,Z1827⟩,(R (R u57 Z2948 57) u58 58),(R Z4011 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4375 u93 93),Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5303 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7252 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3375⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z5663 u107 107),Z1393,Z1393⟩,⟨(R Z2426 u48 48),(R Z7744 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3595⟩,⟨⟨Z561,(R Z4966 u93 93),Z561,Z561⟩,⟨(R u65 Z1700 65),Z6638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2740,Z3818⟩,⟨⟨(R u26 Z869 26),(R (R Z5122 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1851,Z6897,Z1851,Z1851⟩,(R u57 Z3020 57),Z4064⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4492,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1171 71),Z5468,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z7322 u28 28),Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R (R Z4820 u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R Z5703 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z7799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4992,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1759 u102 102),(R Z6746 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2837,Z3864⟩,⟨⟨(R Z938 u20 20),(R (R Z5156 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1929 38),Z6978,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4141 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R (R (R Z5164 u20 20) u84 84) u107 107),Z961,Z961⟩,⟨(R u38 Z1942 38),(R Z6995 u28 28),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4510,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,(R Z5479 u107 107),Z1182,Z1182⟩,⟨Z2194,(R Z7491 u28 28),Z2194,Z2194⟩,Z3445⟩,⟨⟨(R u65 Z418 65),(R (R Z4834 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1559,(R Z5760 u107 107),Z1559,Z1559⟩,⟨(R u121 Z2548 121),(R Z7810 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩,⟨⟨Z686,Z5015,Z686,Z686⟩,⟨(R Z1764 u102 102),(R Z6762 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2851,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4196,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5223 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z7091,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z297 u102 102),(R Z4679 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z5542 u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R Z7593 u28 28),Z2252,Z2252⟩,Z3524⟩,⟨⟨(R u26 Z460 26),(R (R Z4874 u76 76) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1602 u93 93),Z6010,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2623,Z3725⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),Z6859,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨(R u120 Z2075 120),Z7155,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3333⟩,⟨⟨(R u71 Z324 71),(R Z4749 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,Z5611,Z1377,Z1377⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7713,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z518,Z4925,Z518,Z518⟩,⟨(R u80 Z1649 80),(R Z6546 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2663 u116 116),Z3784⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6885,Z1832,Z1832⟩,(R u121 Z2955 121),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,Z7258,Z2147,Z2147⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R (R Z4775 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5671,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2435 112),(R Z7754 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨(R Z621 u45 45),(R Z4974 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u38 Z1724 38),(R Z6721 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u62 Z2777 62),Z3825⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1862,Z6911,Z1862,Z1862⟩,(R u57 Z3031 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4152 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R (R Z5182 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z7010,Z1977,Z1977⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),Z5508,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,Z7518,Z2207,Z2207⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R Z4843 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R Z5785 u117 117),Z1564,Z1564⟩,⟨(R Z2581 u58 58),(R Z7825 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3689⟩,⟨⟨(R Z703 u110 110),Z5020,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1779,Z6813,Z1779,Z1779⟩,(R u120 Z2859 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5230 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z7124,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z4716 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5553 u93 93) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2262,Z7613,Z2262,Z2262⟩,Z3530⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4904 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,Z6031,Z1606,Z1606⟩,Z2634,Z3753⟩,⟨⟨(R u71 Z749 71),(R (R Z5071 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z6865,Z1820,Z1820⟩,(R u57 Z2941 57),(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4347,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R Z5273 u117 117),Z1123,Z1123⟩,⟨(R u57 Z2097 57),(R Z7168 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3351⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,Z5616,Z1386,Z1386⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7735 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3574⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4933 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1668 1),(R (R Z6562 u28 28) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2674,Z3800⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6890,Z1836,Z1836⟩,(R u121 Z2962 121),(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5445 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u58 58),(R Z7276 u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4804 u76 76) u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1464,(R Z5678 u107 107),Z1464,Z1464⟩,⟨(R u112 (R u80 Z2487 80) 112),(R (R Z7764 u28 28) u116 116),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3619⟩,⟨⟨(R u109 Z638 109),Z4979,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1740,Z6736,Z1740,Z1740⟩,(R u62 Z2790 62),Z3854⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5136 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),Z6947,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z3045 121),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4170 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z7029 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4586,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5520 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2213,(R Z7537 u116 116),Z2213,Z2213⟩,Z3500⟩,⟨⟨Z436,(R Z4862 u76 76),Z436,Z436⟩,⟨Z1584,(R Z5810 u107 107),Z1584,Z1584⟩,⟨(R Z2607 u116 116),(R Z7844 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R Z5043 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R Z6841 u28 28),Z1789,Z1789⟩,(R u120 Z2907 120),Z3883⟩⟩,⟨⟨⟨Z35,Z4236,Z35,Z35⟩,⟨Z1104,Z5237,Z1104,Z1104⟩,⟨(R u71 Z2023 71),(R Z7133 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4734 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R (R Z5583 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2280 112),(R (R Z7650 u28 28) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3545⟩,⟨⟨(R Z491 u90 90),(R (R Z4909 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1634,(R Z6194 u28 28),Z1634,Z1634⟩,Z2655,Z3757⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R (R Z5090 u20 20) u84 84),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1824,(R Z6872 u116 116),Z1824,Z1824⟩,(R u57 Z2945 57),(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5283 u107 107),Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z7228 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z5642,Z1390,Z1390⟩,⟨Z2418,(R Z7740 u28 28),Z2418,Z2418⟩,Z3591⟩,⟨⟨Z548,Z4956,Z548,Z548⟩,⟨(R u65 Z1694 65),Z6614,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2690 u20 20),Z3806⟩,⟨⟨(R u65 Z856 65),(R (R Z5117 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z6894,Z1846,Z1846⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,Z4476,Z163,Z163⟩,⟨(R u71 Z1165 71),Z5453,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u58 58),(R Z7288 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4814 u76 76) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1472 u30 30),Z5697,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z7777,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4986,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1753,Z6743,Z1753,Z1753⟩,(R u126 Z2816 126),Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5152 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6961 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u121 Z3057 121),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5213 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z7044,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z268,(R (R Z4608 u107 107) u117 117),Z268,Z268⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5527 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2245,(R Z7589 u28 28),Z2245,Z2245⟩,Z3506⟩,⟨⟨Z453,(R Z4867 u76 76),Z453,Z453⟩,⟨Z1597,(R Z5871 u117 117),Z1597,Z1597⟩,(R Z2612 u116 116),Z3713⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1803,(R (R Z6846 u28 28) u116 116),Z1803,Z1803⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z5246,Z1109,Z1109⟩,⟨(R u120 Z2062 120),Z7147,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3323⟩,⟨⟨(R u71 Z319 71),(R (R Z4742 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1370,Z5592,Z1370,Z1370⟩,⟨(R u109 Z2332 109),(R Z7688 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3551⟩,⟨⟨Z500,(R (R Z4916 u20 20) u84 84),Z500,Z500⟩,⟨(R u80 Z1640 80),(R Z6454 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2659,Z3778⟩,⟨⟨Z811,(R (R Z5097 u20 20) u84 84),Z811,Z811⟩,⟨Z1828,Z6878,Z1828,Z1828⟩,(R u121 Z2949 121),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5309 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7253 u28 28),Z2136,Z2136⟩,Z3380⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5666,Z1427,Z1427⟩,⟨(R Z2427 u45 45),(R Z7749 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3596⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4967 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1701 65),(R Z6646 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2741,Z3821⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1853,Z6898,Z1853,Z1853⟩,(R u57 Z3021 57),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4494,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u110 110),Z7335,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3433⟩,⟨⟨(R u1 Z392 1),(R Z4826 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5755 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2535 121),Z7800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u80 Z679 80),(R Z4993 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1760 u102 102),(R Z6754 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2839,Z3866⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1931 38),Z6988,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26205 ok26205)
