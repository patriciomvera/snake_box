import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015861950873696) (lf 57349) (lf 57349)) (node (lf 7046750217) (lf 137998642511880) (lf 7046750217) (lf 7046750217)) (node (lf 5436465227) (lf 8191093033839028895752) (lf 5436465227) (lf 5436465227)) (node (lf 17114718443) (lf 8560081971703559094304) (lf 17114718443) (lf 17114718443))) (node (node (lf 109960827576454) (lf 1144039658134208536) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719405) (lf 1130496975025029142) (lf 3288719405) (lf 3288719405)) (node (lf 53332287348809) (lf 81373256351756) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056413) (lf 999900283486847014) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 8412697182392592056374) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 137999850012710) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658223678075989245982) (lf 999887088139354144) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 8412724213885960978504) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512367419398) (lf 1130534363252768862) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040927399) (lf 7969732112650693017622) (lf 16040927399) (lf 16040927399)) (lf 864791193073483830))) (node (node (node (lf 1597573) (lf 1053936877918584856) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438154) (lf 1130514566271811592) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1071978770998051014) (lf 882806691161735176) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007267) (lf 8560199065293870940192) (lf 2007267) (lf 2007267))) (node (node (lf 11611021453) (lf 954857684774584364) (lf 11611021453) (lf 11611021453)) (node (lf 65424633159703) (lf 138001058578458) (lf 65424633159703) (lf 65424633159703)) (node (lf 103971162662587912732344344) (lf 7453232280287582666764) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555359906676926) (lf 7453340383171314171946) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84022336846697872777953286) (lf 8412616123096857378880) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389089) (lf 1130534359763107882) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 999890386674237478) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293521) (lf 8560289168072744091736) (lf 3293521) (lf 3293521))) (node (node (lf 105563922088080) (lf 8265123246295321624660) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852101) (lf 909808497716707336) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365385072806) (lf 8560181045397803286550) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 900825487919087680))) (node (node (node (lf 2483134469) (lf 1144019866924613656) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 138001058463756) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 7969876220142187741192) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7969759141945038684196) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 9371954890327439704108) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 1130507970812559392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 423388948615217178) (lf 765694409957523478) (lf 423388948615217178) (lf 423388948615217178)) (node (lf 3326221) (lf 8560199074089963962416) (lf 3326221) (lf 3326221))) (node (node (lf 48380659310600) (lf 8265123235300205346880) (lf 48380659310600) (lf 48380659310600)) (node (lf 15235326147) (lf 16845832272) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1044939577087557694) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 12013854883) (lf 1053962166686400598) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 7969669054559328321544) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 7453232287984164061210) (lf 16712016073) (lf 16712016073)) (lf 116557292945492))) (node (node (node (lf 319495) (lf 123151745466392) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 138000119005226) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 8191327221019652587528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528373178456) (lf 8560199067492894195748) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3288604689) (lf 9150485880549023481910) (lf 3288604689) (lf 3288604689)) (node (lf 12886450348) (lf 1130512369127571492) (lf 12886450348) (lf 12886450348)) (node (lf 15101305051) (lf 855768601528352794) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 1044946176573243466) (lf 3260711) (lf 3260711))) (node (node (lf 6174277644) (lf 8265096218100487585864) (lf 6174277644) (lf 6174277644)) (node (lf 14295834821) (lf 1103500669249847366) (lf 14295834821) (lf 14295834821)) (node (lf 486445941139456036) (lf 6125012669280108625942) (lf 486445941139456036) (lf 486445941139456036)) (lf 123154362794008)) (node (node (lf 1026915284114751620) (lf 9150612001129799385178) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 7010483398720960593928) (lf 15772278987) (lf 15772278987)) (node (lf 1639370194860933164) (lf 8560199061995336056858) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 136348770959446)))) (node (node (node (node (lf 548871) (lf 1117018061242564708) (lf 548871) (lf 548871)) (node (lf 7046832137) (lf 1103472077786349576) (lf 7046832137) (lf 7046832137)) (node (lf 5302214727) (lf 7453232278088559411208) (lf 5302214727) (lf 5302214727)) (node (lf 16040927409) (lf 909828290536620064) (lf 16040927409) (lf 16040927409))) (node (node (lf 221195) (lf 7822239236948668891180) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 1130511268676403222) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 1071938084570775564) (lf 48934106505241) (lf 48934106505241)) (node (lf 1810621) (lf 8191210143922015158310) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 8412724203990356328502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 1130500274902138922) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862863) (lf 101166076821540) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227975) (lf 999906875724660804) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 8634103157169387765832) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 7453115184498247565320) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878279) (lf 7453232285785140805654) (lf 16040878279) (lf 16040878279)) (lf 954863185889493046))) (node (node (node (lf 1597575) (lf 981884780365135896) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1130522262853320712) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 972878683709308936) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 8191327234213792120864) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 8634031084182186917932) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 1130514567479771162) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 909828289194442764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 8191264189316566958122) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 954868679890862144) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557105825) (lf 1130514568956166192) (lf 106115557105825) (lf 106115557105825)) (node (lf 436900847076180000) (lf 855780696156258352) (lf 436900847076180000) (lf 436900847076180000)) (lf 3342681)) (node (node (lf 1008911880453079184) (lf 8412724220483030745172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259970569) (lf 1044916486538067976) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 8560199059796312801302) (lf 7047258185) (lf 7047258185)) (lf 1116998269764829248))) (node (node (node (lf 10000343173) (lf 1026930672914726936) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 1130514566540247052) (lf 103915460010125) (lf 103915460010125)) (node (lf 50583239802948) (lf 891787498379329544) (lf 50583239802948) (lf 50583239802948)) (node (lf 8121147447) (lf 7453277329477995986980) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 9371999926323713490988) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 137999447359520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 882788000269369366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 104465953325118) (lf 3260687) (lf 3260687))) (node (node (lf 745499) (lf 9371927879724791709760) (lf 745499) (lf 745499)) (node (lf 14161633475) (lf 1130511271360757822) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 909835986312708166) (lf 15369789635) (lf 15369789635)) (lf 94567328481304)) (node (node (lf 8338730055520019054755) (lf 1053965465221333078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 6272586614173472079880) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076604459) (lf 909828290133966874) (lf 61030076604459) (lf 61030076604459)) (lf 1117009264881107028))) (node (node (node (lf 1368199) (lf 139646433148952) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 138001998053446) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 675621317361451020) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456441) (lf 8781623046772594769956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715085) (lf 8265096208204882935862) (lf 10805715085) (lf 10805715085)) (node (lf 35738356211759) (lf 1103500666968145956) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 972862191840198682) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 127555697705040) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 9371900862525073948744) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 1103512763877933126) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 6125039690877872898070) (lf 128108474425509) (lf 128108474425509)) (lf 128649974185995)) (node (node (lf 1368103) (lf 9372063002007264231514) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 720650712538939400) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 7453223284083444187168) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1008926172627337306)))) (node (node (node (node (lf 286739) (lf 1144042957541720170) (lf 286739) (lf 286739)) (node (lf 3020251171) (lf 1130496974085505032) (lf 3020251171) (lf 3020251171)) (node (lf 7449731143) (lf 828755799051681800) (lf 7449731143) (lf 7449731143)) (node (lf 15973810352) (lf 7305793446681575456800) (lf 15973810352) (lf 15973810352))) (node (node (lf 1269899) (lf 7822284272944942678060) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 1130525562327777302) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 6125012663782550487052) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826908110942) (lf 8560199068592405823526) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 116558232961156) (lf 9150611981338590085174) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 1130511270018580522) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479630) (lf 1044925283436396580) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162443) (lf 972886377069412422) (lf 3162443) (lf 3162443))) (node (node (lf 4362346521) (lf 9371999941716876279880) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 720657313366802440) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847463) (lf 7453250300183650320406) (lf 16577847463) (lf 16577847463)) (lf 1008906381149601846))) (node (node (node (lf 1335443) (lf 900825483422728216) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1130534357481406472) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7305766411889671651336) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 828753601907441700) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1026915279752052780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 1130531060154433562) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204616) (lf 909804095912099852) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211529) (lf 1044936280431722544) (lf 3211529) (lf 3211529))) (node (node (lf 100066162565254) (lf 9150539929242110165056) (lf 100066162565254) (lf 100066162565254)) (node (lf 869298094524989600) (lf 1130534360165761072) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212065) (lf 1044931880506163248) (lf 123710025212065) (lf 123710025212065)) (lf 3342701)) (node (node (lf 2885984291) (lf 8634103163766457532500) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 6051207670890045292552) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016101) (lf 828750302701420570) (lf 16712016101) (lf 16712016101)) (lf 109960491614280))) (node (node (node (lf 11074117765) (lf 116554004594712) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1103509461450686476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 1044936279626416164) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 8265006136212335362102) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 1130534359092019232) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 972859992816943126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543))) (node (node (lf 119857371897994) (lf 9371954901322555981888) (lf 119857371897994) (lf 119857371897994)) (node (lf 11953868501719538221060) (lf 1130525565012131902) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859747) (lf 1044943975134068806) (lf 1859747) (lf 1859747)) (lf 105562444922904)) (node (node (lf 6778363941) (lf 1144039658134208598) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874296242312) (lf 7453178234893030866952) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 129207851638955) (lf 7453367395972985421850) (lf 129207851638955) (lf 129207851638955)) (lf 119856096297046))) (node (node (node (lf 1677860873) (lf 1117012562409111576) (lf 1677860873) (lf 1677860873)) (node (lf 16040468655) (lf 138003608666206) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 747678911399510028) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521933496) (lf 828759099599880230) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 9371900852629469298742) (lf 11879587985) (lf 11879587985)) (node (lf 8523341879) (lf 1130496976098770982) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 765699907515662368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7969885257028256448574) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1053952271081717832) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 1130531063375659082) (lf 15369543813) (lf 15369543813)) (node (lf 9003056068993060733092) (lf 7453205264187376533526) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 139647037456408)) (node (node (lf 12282290339) (lf 9150639026026098540640) (lf 12282290339) (lf 12282290339)) (node (lf 14832672909) (lf 6272631650169745866760) (lf 14832672909) (lf 14832672909)) (node (lf 17114718443) (lf 828753601639006240) (lf 17114718443) (lf 17114718443)) (lf 1117012563684425818)))) (node (node (node (node (lf 1106053) (lf 900814488306286616) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1130511267736879112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 828759097586614280) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7969885240535582031904) (lf 811091) (lf 811091))) (node (node (lf 3020038157) (lf 900814489246040108) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 1130493676758532122) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7453205258689818394636) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 8560289140584953397286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47830433718291) (lf 9372062982216054931510) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691421881) (lf 134701583564842) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621381278) (lf 855775198598119462) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178833) (lf 8560289158177139441734) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293649) (lf 1026937269984608340) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 101165002981384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787955366) (lf 999900282413105174) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 1116992772206690358))) (node (node (node (lf 1089541) (lf 1008911876090232856) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 1103472078054785036) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 8191210127429340741640) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8191102056431446442020) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 9371927868729675431980) (lf 1433745) (lf 1433745)) (node (lf 100617327796375) (lf 1130496975696117792) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 693636815919464470) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 882802289357127728) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1026926274868330560) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 138001998348358) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764448) (lf 12349243472) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309935)) (node (node (lf 11476967587) (lf 9371999948313946046548) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 7010438362724686807048) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 828752501724708890) (lf 16712016073) (lf 16712016073)) (lf 1026930675263766600))) (node (node (node (lf 13221798021) (lf 1053958868151468056) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 137999447916576) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 8781559980984648679432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 891802891542118436) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 7822320307239519846454) (lf 5435957261) (lf 5435957261)) (node (lf 507946) (lf 134702523777060) (lf 507946) (lf 507946)) (node (lf 761947) (lf 747682210471264282) (lf 761947) (lf 761947)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785))) (node (node (lf 6241394715) (lf 9371999937318829768768) (lf 6241394715) (lf 6241394715)) (node (lf 117111478853827) (lf 1103509465208782916) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930430971973) (lf 130851816718416) (lf 59930430971973) (lf 59930430971973)) (lf 116557561364504)) (node (node (lf 125905692565667) (lf 8412724223781565628506) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328513094792527882) (lf 6051252706886319079432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126029114627145898) (lf 8560181047596826542106) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 125353386082390))) (node (node (node (lf 79174032212100) (lf 1117015860944044056) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 1130488178931875862) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 855765302456598540) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 891813892429758502) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 1053942375477067830) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117047) (lf 1130507971215212582) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701855) (lf 891800697082265632) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309887) (lf 8560289153779092930622) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 8412697192288196706376) (lf 10805829787) (lf 10805829787)) (node (lf 47833655337027) (lf 134705744511056) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638225095) (lf 6272631657866327261206) (lf 15638225095) (lf 15638225095)) (lf 981879286095626284)) (node (node (lf 2617548809) (lf 9372063007504822370404) (lf 2617548809) (lf 2617548809)) (node (lf 14765605004) (lf 7305649318299359805448) (lf 14765605004) (lf 14765605004)) (node (lf 1958095) (lf 8191102054232423186464) (lf 1958095) (lf 1958095)) (lf 1026943869403299936))))) (node (node (node (node (node (lf 90117) (lf 1117015862219309152) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 1130485978969063432) (lf 3288637449) (lf 3288637449)) (node (lf 5436465223) (lf 8560027915313891016712) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 855785095008075808) (lf 16040943823) (lf 16040943823))) (node (node (lf 109960827576452) (lf 1117021358502264856) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362477615) (lf 1130500273559961622) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 972858892768444428) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056381) (lf 1044936279760633894) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 8634058111277509328950) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 1130525563401519142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 1044923084413141024) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 909834882237677636) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 8634085142770878251080) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 666609719791681544) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798343) (lf 8560027923010472411158) (lf 16577798343) (lf 16577798343)) (lf 900819990092513334))) (node (node (node (lf 1138823) (lf 1116987273641295896) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 134699301863432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396644407632502259728) (lf 891813890416492552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007251) (lf 8781559994178788212768) (lf 2007251) (lf 2007251))) (node (node (lf 11610988677) (lf 8043735273822407524396) (lf 11610988677) (lf 11610988677)) (node (lf 64875347238950) (lf 1130507970409906202) (lf 64875347238950) (lf 64875347238950)) (node (lf 123709622493385) (lf 828755799320117260) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 7453367404769078444074) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 8633977051981774651456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691323553) (lf 1130507971886301232) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 1044926382948024358) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 123156108132496) (lf 8412697198885266473044) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874309) (lf 81372987916296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 909809593470238742) (lf 1908841) (lf 1908841)) (lf 954868683447631936))) (node (node (node (lf 4630618117) (lf 954873077803057176) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 1130507969470382092) (lf 103915728511141) (lf 103915728511141)) (node (lf 414379549934633028) (lf 8191237149027105013768) (lf 414379549934633028) (lf 414379549934633028)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 9150611975841031946284) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 1130512368859136032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 792716007721795606) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8781560002974881234992) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8412697187890150195264) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 134704671424600) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 891820488291565636) (lf 7181475939) (lf 7181475939)) (lf 9060401163)) (node (node (lf 15235080355) (lf 1117012562409111638) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 8191029983444245594120) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 828755800259641370) (lf 1925227) (lf 1925227)) (lf 116557561380948))) (node (node (node (lf 581639) (lf 125351037157400) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 16443179156) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8560262102494514708488) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121139304) (lf 8781559996377811468324) (lf 8121139304) (lf 8121139304))) (node (node (lf 5436088337) (lf 9371846809433940754486) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1130514568150859812) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 891797398547382298) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 1071967774337515594) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 8412670170690432434248) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 1130525565549002822) (lf 15369576645) (lf 15369576645)) (node (lf 468429893160960036) (lf 828747003898052630) (lf 468429893160960036) (lf 468429893160960036)) (lf 123154631229464)) (node (node (lf 125355399856260) (lf 9371972930014716657754) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 7231844327605877866504) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8781559990880253329434) (lf 1957999) (lf 1957999)) (lf 139647037456470)))) (node (node (node (node (lf 155659) (lf 1144039659006836836) (lf 155659) (lf 155659)) (node (lf 26390829498376) (lf 1130493675550572552) (lf 26390829498376) (lf 26390829498376)) (node (lf 6375989323) (lf 747672310303211528) (lf 6375989323) (lf 6375989323)) (node (lf 1949928) (lf 972878685319921696) (lf 1949928) (lf 1949928))) (node (node (lf 352267) (lf 8412535047308448284716) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 1130512368188047382) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 5682272791614206427148) (lf 66526426882073) (lf 66526426882073)) (node (lf 137455329837244) (lf 882796791798988838) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10000416900) (lf 9150593966940080570422) (lf 10000416900) (lf 10000416900)) (node (lf 9371810785588483047582) (lf 134702523826218) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 855774099086491684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260743) (lf 1044942872669454404) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 9150611991234194735176) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8190984947447971807240) (lf 1646665) (lf 1646665)) (node (lf 16040878247) (lf 8191102048734865047574) (lf 16040878247) (lf 16040878247)) (lf 100064618528822))) (node (node (node (lf 1204363) (lf 1026920777309929496) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1130525561388253192) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791027728) (lf 999900281473581064) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2023635) (lf 8560289137286418513952) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 9150539918246993887276) (lf 385035) (lf 385035)) (node (lf 101717107957911) (lf 137999044706330) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 7453340366678639755276) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 8560199070791429079082) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 8265096213702441074752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288670369) (lf 138000521101360) (lf 106115288670369) (lf 106115288670369)) (node (lf 436900847076114464) (lf 891809493175287856) (lf 436900847076114464) (lf 436900847076114464)) (lf 3277151)) (node (node (lf 123158188531856) (lf 8634085149367948017748) (lf 123158188531856) (lf 123158188531856)) (node (lf 57730333810761) (lf 1071938084302340104) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032777) (lf 8781559988681230073878) (lf 8121032777) (lf 8121032777)) (lf 1116998270033264704))) (node (node (node (lf 11074084997) (lf 1053952271081603096) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 134699570298892) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 50583441154116) (lf 7969885227341442498568) (lf 50583441154116) (lf 50583441154116)) (node (lf 8523800663) (lf 891813892295540772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 9372062976718496792620) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 1130522264463933472) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 891795199524126742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 972881985465417790) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 8412724209487914467392) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 1130512370872401982) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 108861583917126) (lf 15369789603) (lf 15369789603)) (lf 100064618266648)) (node (node (lf 1351717) (lf 1117015860944044118) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 7010456377123196321800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 495455339820105770) (lf 972878684917268506) (lf 495455339820105770) (lf 495455339820105770)) (lf 1117009265149542484))) (node (node (node (lf 1630343) (lf 1008926169741606936) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 138002266488906) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 693635715870965772) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 8560289139485441769508) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 8412670160794827784246) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 1130525563267301412) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1044919785878257690) (lf 1810645) (lf 1810645)) (node (lf 3309867) (lf 999917876880851032) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 981894675970048072) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 1130534361642156102) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 6272613643467817746454) (lf 128108474179749) (lf 128108474179749)) (lf 128652189450264)) (node (node (lf 3691307043) (lf 8634103170363527299168) (lf 3691307043) (lf 3691307043)) (node (lf 8634058124478159274122) (lf 7969714090555602108424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1648386740299874350) (lf 7969732118148251156512) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 1026940571136852058)))) (node (node (node (node (lf 548883) (lf 1144050653854679160) (lf 548883) (lf 548883)) (node (lf 7181017131) (lf 1130500272620437512) (lf 7181017131) (lf 7181017131)) (node (lf 7449862223) (lf 7305676339897124077576) (lf 7449862223) (lf 7449862223)) (node (lf 1900720) (lf 8191237162221244547104) (lf 1900720) (lf 1900720))) (node (node (lf 1400971) (lf 8412580083304722071596) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 1130531059885998102) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 828747003226963980) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826908110910) (lf 8781559997477323096102) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14228299908) (lf 9371972910223507357750) (lf 14228299908) (lf 14228299908)) (node (lf 4362584112) (lf 1103490771766001706) (lf 4362584112) (lf 4362584112)) (node (lf 1008928926708908190) (lf 765703206050545702) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 999907975236288582) (lf 3195211) (lf 3195211))) (node (node (lf 6509830169) (lf 9372062992111659581512) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 738671711876317192) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040648871) (lf 7453277321781414592534) (lf 16040648871) (lf 16040648871)) (lf 1008906381418037302))) (node (node (node (lf 1597587) (lf 954868679756480536) (lf 1597587) (lf 1597587)) (node (lf 486415151055323172) (lf 134700107661324) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 6107619411) (lf 7453340364479616499720) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 7305658340891777351716) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 1116987273641639980) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1130534358689366042) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 7969903243938975268876) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 1071957878195994672) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 9371900858127027437632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 134702926594110) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 107764488765508) (lf 123710025179297) (lf 123710025179297)) (lf 3162479)) (node (node (lf 2886000675) (lf 9150611997831264501844) (lf 2886000675) (lf 2886000675)) (node (lf 3837319128084159954952) (lf 6124994647185017716744) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 15638241481) (lf 7453205266386399789082) (lf 15638241481) (lf 15638241481)) (lf 981894679258415176))) (node (node (node (lf 13221601413) (lf 981901273039798296) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 1130534357749841932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237829) (lf 909801896888844296) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 7453340379872779288612) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 8412580088802280210486) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1130494776941264932) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 999881590581215254) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 107764488208452) (lf 3227927) (lf 3227927))) (node (node (lf 119857170497674) (lf 9150611986836148224064) (lf 119857170497674) (lf 119857170497674)) (node (lf 11953940559313576148996) (lf 1130531062570352702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442819) (lf 1071965572898340934) (lf 15772442819) (lf 15772442819)) (lf 109960223064088)) (node (node (lf 303109) (lf 1117021358502264918) (lf 303109) (lf 303109)) (node (lf 1663051) (lf 693629114774667272) (lf 1663051) (lf 1663051)) (node (lf 1126030764498763978) (lf 882790194729222170) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 123154362794070))) (node (node (node (lf 4899086345) (lf 1144034160575987736) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 134705744871528) (lf 11745452199) (lf 11745452199)) (node (lf 4353854988144777773126) (lf 765693309909024780) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 1121531563521802424) (lf 7453277330577507614758) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 981884780365398070) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 1130500274633703462) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 792721505279934496) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326257) (lf 909831583702794302) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 1117002666804428872) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1130534361910591562) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 7969714098252183502870) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 139647305891864)) (node (node (lf 12282355879) (lf 9371999954911015813216) (lf 12282355879) (lf 12282355879)) (node (lf 14765605060) (lf 828752500516749320) (lf 14765605060) (lf 14765605060)) (node (lf 16040943823) (lf 7305658338692754096160) (lf 16040943823) (lf 16040943823)) (lf 1144034160575987719)))) (node (node (node (node (lf 1138821) (lf 954857684640038936) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 1103490769484300296) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (node (lf 7919648850) (lf 8560181050895361425440) (lf 7919648850) (lf 7919648850))) (node (node (lf 3020005381) (lf 8412616112101741101100) (lf 3020005381) (lf 3020005381)) (node (lf 100067571941522) (lf 1130494776270176282) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287234073) (lf 6493992581253686394892) (lf 53332287234073) (lf 53332287234073)) (node (lf 1148555360443678942) (lf 828759099868315690) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 47830836387863) (lf 7822320312737077985344) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691421873) (lf 138000118448170) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144036915530023070) (lf 891803995617148966) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211601) (lf 1044946171204337738) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919787536) (lf 1053958868151484500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745223) (lf 855765302188163080) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071984269831225510) (lf 1044936278686892054) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 1116992772475125814))) (node (node (node (lf 872488965) (lf 1026926274868150296) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1130493675819008012) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 6494019616045590200356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 8412724198492798189612) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1130500274231050272) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 720658413683736598) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7453376415266868084784) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 1053947873035206720) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 134703731900490) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095008) (lf 118759605043288) (lf 123709958095008) (lf 123709958095008)) (lf 3342703)) (node (node (lf 12013838499) (lf 9372062998708729348180) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 7231799291609604079624) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016101) (lf 7010501423015074758682) (lf 16712016101) (lf 16712016101)) (lf 1117002667811340360))) (node (node (node (lf 1105927) (lf 1117009263874179096) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 134701181468708) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 972852292208951304) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023607) (lf 8560181053094384680996) (lf 2023607) (lf 2023607))) (node (node (lf 2214731785) (lf 900819986804178998) (lf 2214731785) (lf 2214731785)) (node (lf 507930) (lf 138001058660388) (lf 507930) (lf 507930)) (node (lf 6510321749) (lf 765696608980779034) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 999907981276201030) (lf 3244321) (lf 3244321))) (node (node (lf 6241345549) (lf 9372062987713613070400) (lf 6241345549) (lf 6241345549)) (node (lf 14295802051) (lf 1130514570432561222) (lf 14295802051) (lf 14295802051)) (node (lf 59930430971941) (lf 999917874464931928) (lf 59930430971941) (lf 59930430971941)) (lf 9060401176)) (node (node (lf 125905692565637) (lf 8634085152666482901082) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519692063694858) (lf 6125039683181291503624) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7315742821) (lf 909811792493494298) (lf 7315742821) (lf 7315742821)) (lf 125353654517846))) (node (node (node (lf 900799099506311300) (lf 1144037459110920216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1130491477466808342) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 882786900220870668) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 909828290939273254) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 1116992771199778870) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 1130512369261789222) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451415) (lf 909815095591780384) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 891820483728162884) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 8634058121173113978952) (lf 10805829783) (lf 10805829783)) (node (lf 47834058006599) (lf 138004279394384) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638225063) (lf 6493992586751244533782) (lf 15638225063) (lf 15638225063)) (lf 1008900883859898412)) (node (node (lf 7046750245) (lf 9372063010803357253738) (lf 7046750245) (lf 7046750245)) (node (lf 120959836651660) (lf 7453223270889304653832) (lf 120959836651660) (lf 120959836651660)) (node (lf 1958063) (lf 8560036935707285307424) (lf 1958063) (lf 1958063)) (lf 1026943869671735392))))) (node (node (node (node (node (lf 155653) (lf 1144037459715145824) (lf 155653) (lf 155653)) (node (lf 7046832165) (lf 1130488177992351752) (lf 7046832165) (lf 7046832165)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 882806692772347936) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1138699) (lf 1144042956669141016) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 138001058545686) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348761) (lf 999880490532716556) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007261) (lf 1071957877524906022) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 9150566945342316298294) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656622) (lf 1130531060959739942) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 747687708029403172) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162439) (lf 8560199085085080240196) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 9150593976835685220424) (lf 14966579355) (lf 14966579355)) (node (lf 13490512067) (lf 5682227753418909384712) (lf 13490512067) (lf 13490512067)) (node (lf 16577798311) (lf 6494001593950499291158) (lf 16577798311) (lf 16577798311)) (lf 900819990360948790))) (node (node (node (lf 1204359) (lf 954863182198259736) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 137997836746760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513254010252492816) (lf 909828288926007304) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007219) (lf 999887084515360800) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 8265096202707324796972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64875347238934) (lf 1130511268944838682) (lf 64875347238934) (lf 64875347238934)) (node (lf 136904298930389) (lf 7453250294686092181516) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 909820588586516522) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 9150485886046581620800) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115557171377) (lf 1130512369932877872) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332287299617) (lf 909820593149919274) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 123158188531870) (lf 9150566961834990714964) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120437257) (lf 972858892500008968) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 7969903249436533407766) (lf 66527500738633) (lf 66527500738633)) (lf 105562176667712))) (node (node (node (lf 4630814725) (lf 109956934729752) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1103490769752735756) (lf 97318390243469) (lf 97318390243469)) (node (lf 50583441154130) (lf 8560172030501967134728) (lf 50583441154130) (lf 50583441154130)) (node (lf 8523817079) (lf 7010555471708161441828) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 9371972904725949218860) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 1103492970118201376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 101165137297430) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535))) (node (node (lf 253979) (lf 8634058116775067467840) (lf 253979) (lf 253979)) (node (lf 14161600707) (lf 138003608961118) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 107762072289348) (lf 1876195) (lf 1876195)) (lf 119856096296967)) (node (node (lf 12013887651) (lf 1144034160575987798) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 8559964864919107715080) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 7453250302382673575962) (lf 59930564976683) (lf 59930564976683)) (lf 1008922874092453972))) (node (node (node (lf 1122439) (lf 128649974693912) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 16845832340) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 8560289124092278980616) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121139288) (lf 972867685371740196) (lf 8121139288) (lf 8121139288))) (node (node (lf 5436219409) (lf 954863182332723254) (lf 5436219409) (lf 5436219409)) (node (lf 4362592311) (lf 134701180911652) (lf 4362592311) (lf 4362592311)) (node (lf 1810651) (lf 909811797056897050) (lf 1810651) (lf 1810651)) (node (lf 3162411) (lf 118759604551760) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 8634031099575349706824) (lf 2214846491) (lf 2214846491)) (node (lf 13490495621) (lf 1103509465343000646) (lf 13490495621) (lf 13490495621)) (node (lf 486444291670442020) (lf 7453178242589612261398) (lf 486444291670442020) (lf 486444291670442020)) (lf 125351036649483)) (node (node (lf 1026915284114751620) (lf 9150639022727563657306) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246211) (lf 7305631303900850290696) (lf 15772246211) (lf 15772246211)) (node (lf 69826438324271) (lf 1044919782925271066) (lf 69826438324271) (lf 69826438324271)) (lf 139646433148939)))) (node (node (node (node (lf 286731) (lf 1117021359777448042) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1130494775062216712) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8191102041038283653128) (lf 7449731147) (lf 7449731147)) (node (lf 15973810352) (lf 999900283084193824) (lf 15973810352) (lf 15973810352))) (node (node (lf 614411) (lf 8633895976193365557292) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 1130514567211335702) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 5903633720499123699724) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 909818389563260966) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 9371954895824997842998) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019320927797406) (lf 138001058709546) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 891802896105521188) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293511) (lf 8560289157077627813956) (lf 3293511) (lf 3293511))) (node (node (lf 8191210140627843104918) (lf 9371972920119112007752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 675621317093015560) (lf 44535120453701) (lf 44535120453701)) (node (lf 15235342503) (lf 8560036930209727168534) (lf 15235342503) (lf 15235342503)) (lf 100064886964278))) (node (node (node (lf 1335435) (lf 1053942375476805656) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1103509461182251016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1044936277747367944) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 6272640672762163413028) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 9371900847131911159852) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 1130522264061280282) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 7453367388276404027404) (lf 123159866671304) (lf 123159866671304)) (node (lf 3350935) (lf 855785096081817648) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 8412670166292385923136) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 1130525564072607792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 436899747296051232) (lf 909823891684802608) (lf 436899747296051232) (lf 436899747296051232)) (lf 3318163)) (node (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 5682272789415183171592) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621361843598295112) (lf 972859988790345750) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 1144019867529101376))) (node (node (node (lf 13221568645) (lf 1117002666804314136) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 137998105182220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 8191246156226359771144) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 909828290805055524) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 864791189785149494) (lf 1695919) (lf 1695919)) (node (lf 12886417590) (lf 1130525562998865952) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 909809598033641494) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 999903583229689918) (lf 3326223) (lf 3326223))) (node (node (lf 86871821664394) (lf 8634085138372831739968) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 1130514569895690302) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 972886381096009798) (lf 1925347) (lf 1925347)) (lf 100064886702104)) (node (node (lf 303139) (lf 1144037459110920278) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 7231817306008113594376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411962059) (lf 999900282681540634) (lf 131407411962059) (lf 131407411962059)) (lf 1144030862645379156))) (node (node (node (lf 1122313) (lf 1026940568519524376) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 16845537360) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 720657313635237900) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 828755801064947750) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715081) (lf 8634031089679745056822) (lf 10805715081) (lf 10805715081)) (node (lf 4228309039) (lf 1130531060825522212) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 738678309751390240) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 1071975470918910040) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 1008916274136924232) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 138002265931850) (lf 15369674949) (lf 15369674949)) (node (lf 1099005867797004484) (lf 828750302432985110) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 136348502523928)) (node (node (lf 3691372583) (lf 9150612004428334268512) (lf 3691372583) (lf 3691372583)) (node (lf 14832722117) (lf 8191075019440519381000) (lf 14832722117) (lf 14832722117)) (node (lf 13503584176538449985582) (lf 8560027928508030550048) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1053962166686400519)))) (node (node (node (node (lf 548899) (lf 1144050654123114616) (lf 548899) (lf 548899)) (node (lf 7181033515) (lf 138001058430984) (lf 7181033515) (lf 7181033515)) (node (lf 13893198023) (lf 7453250292487068925960) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8560172043696106668064) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 9150449846254446313516) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 1130534358420930582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 7010456379322219577356) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826907979838) (lf 972868784883367974) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1237015) (lf 9150639002936354357302) (lf 1237015) (lf 1237015)) (node (lf 4362584096) (lf 1130512369530224682) (lf 4362584096) (lf 4362584096)) (node (lf 1144037465621479582) (lf 792724803814817830) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244363) (lf 1044943972181082182) (lf 3244363) (lf 3244363))) (node (node (lf 6510092321) (lf 981901273039814740) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852103) (lf 747678911131074568) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577519783) (lf 909828289865531414) (lf 16577519783) (lf 16577519783)) (lf 1053942377423388726))) (node (node (node (lf 1597603) (lf 105558888153112) (lf 1597603) (lf 1597603)) (node (lf 486413501586505740) (lf 137998642544652) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 14698586323) (lf 855758701360300040) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7453232293481722200100) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 8265123224305089069100) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 1130493677161185312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 8560199054298754662412) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260681) (lf 7453340386469849055280) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 981890277923536960) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 138001461477438) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 108864000393286) (lf 123709890961569) (lf 123709890961569)) (lf 3244399)) (node (node (lf 6644097059) (lf 9371972926716181774420) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 6272568599774962565128) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040041) (lf 6125057707475405668378) (lf 2040041) (lf 2040041)) (lf 1008916276754251848))) (node (node (node (lf 11074183301) (lf 1008922871206674456) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 137998776827926) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 8191264170624869285896) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 7305793448880598712356) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 8633941017687197483062) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 1130496975964553252) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 1044917586855002134) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 1044942878038360132) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 9371972915721065496640) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940565910847266820) (lf 1130534361105285182) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15772442787) (lf 118757188632656) (lf 15772442787) (lf 15772442787)) (lf 109960491499544)) (node (node (lf 827429) (lf 1144042956669141078) (lf 827429) (lf 827429)) (node (lf 58829979639883) (lf 8191047997842755108872) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126030764498763946) (lf 8560172040397571784730) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 123151745466379))) (node (node (node (lf 4899151881) (lf 1026943867054456856) (lf 4899151881) (lf 4899151881)) (node (lf 12819226795) (lf 138004279754856) (lf 12819226795) (lf 12819226795)) (node (lf 4353854988144777773078) (lf 792714907673296908) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 1121530463204868280) (lf 855785095410728998) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812127763) (lf 1008906378532274230) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 134702523793446) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 101165808386080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 8191264200311683235902) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 1144024264971305032) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 134704670638160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099005867796758692) (lf 8560009908611962896406) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 819749699509993516)) (node (node (lf 819750800901554310) (lf 9372063005305799114848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120959836651660) (lf 7010501413119470108680) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943791) (lf 7453232291282698944544) (lf 16040943791) (lf 16040943791)) (lf 1144034161180262490)))) (node (node (node (node (lf 1204357) (lf 981879282806915096) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 1130512367248523272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 7453277314084833198088) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 909815091028377632) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 8633977040986658373676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 1130496975293464602) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 7453223273088327909388) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555360443678910) (lf 7453277332776530870314) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 47832447000599) (lf 900825484362317888) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691421857) (lf 1130525563669954602) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 909818394126663718) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 999917870841004112) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454623) (lf 1117009263874195540) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 882786899952435208) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108013066850189478) (lf 7453340372176197894166) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 1144014369970962486))) (node (node (node (lf 2483101701) (lf 1053947873035026456) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 1130494775330652172) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7010528450110397169700) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 8634085127377715462188) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 134702523744288) (lf 135802505322647) (lf 135802505322647)) (node (lf 423388948615282762) (lf 738672812193251350) (lf 423388948615282762) (lf 423388948615282762)) (node (lf 3244301) (lf 909823887121399856) (lf 3244301) (lf 3244301))) (node (node (lf 48380659310614) (lf 1116998268757917760) (lf 48380659310614) (lf 48380659310614)) (node (lf 13624713411) (lf 138002266783818) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 122058139926622) (lf 123709958062240) (lf 123709958062240)) (lf 3252619)) (node (node (lf 15235063971) (lf 1008926169741606998) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 7305586267904576503816) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 7453223280784909303834) (lf 15638241481) (lf 15638241481)) (lf 1117002668079775816))) (node (node (node (lf 73735) (lf 1144030862041055256) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 137999716352036) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 999873890375827464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 909817290051633188) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 8265042165009354391606) (lf 3288473609) (lf 3288473609)) (node (lf 344090) (lf 1130507971080994852) (lf 344090) (lf 344090)) (node (lf 794717) (lf 792718206745051162) (lf 794717) (lf 794717)) (node (lf 3277089) (lf 111063023091786) (lf 3277089) (lf 3277089))) (node (node (lf 6174277658) (lf 954873077937373256) (lf 6174277658) (lf 6174277658)) (node (lf 15369543875) (lf 134703462613062) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 1044957169273602142) (lf 57731139018789) (lf 57731139018789)) (lf 9328836632)) (node (node (lf 94569074278532) (lf 9150593986731289870426) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 6493974564656153624584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 7969903251635556663322) (lf 7315742765) (lf 7315742765)) (lf 128652189450326))) (node (node (node (lf 900799099506311300) (lf 1053967664244621336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 1130493676490096662) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 891794099475628044) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 101166210482214) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 1144014369366655030) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117023) (lf 1103492970520854566) (lf 140200686117023) (lf 140200686117023)) (node (lf 105784551419033653416149022) (lf 87970862989344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 9150566955237920948296) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 138004682096720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847529) (lf 828752501456273430) (lf 16577847529) (lf 16577847529)) (lf 1026915282100977708)) (node (node (lf 3288653833) (lf 1103458883646619656) (lf 3288653833) (lf 3288653833)) (node (lf 14765555852) (lf 738665111048454152) (lf 14765555852) (lf 14765555852)) (node (lf 17114718415) (lf 7453250305681208459296) (lf 17114718415) (lf 17114718415)) (lf 1053965467436007520))))) (node (node (node (node (node (lf 548869) (lf 1144037459983581280) (lf 548869) (lf 548869)) (node (lf 7046733833) (lf 1130491476527284232) (lf 7046733833) (lf 7046733833)) (node (lf 7449747535) (lf 7305658325498614562824) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 891813892027105312) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 1144050653250650136) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 1130507970141470742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 1044916486806503436) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007229) (lf 7453340380972290916390) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 9371927874227233570870) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656606) (lf 1130534359494672422) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195679) (lf 792723704303190052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 972885277557784644) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 9371954905720602493000) (lf 12819095703) (lf 12819095703)) (node (lf 13893181639) (lf 7305541231908302716936) (lf 13893181639) (lf 13893181639)) (node (lf 15637995687) (lf 828753600967917590) (lf 15637995687) (lf 15637995687)) (lf 954863185621057590))) (node (node (node (lf 1335431) (lf 100061329932312) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1103500665089097736) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 101164197216264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056439) (lf 1044923081460154400) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 8412670155297269645356) (lf 385041) (lf 385041)) (node (lf 105015777091763) (lf 1130512368456482842) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 7453277316283856453644) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 7969903260431649685546) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 9371846814931498893376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171361) (lf 1103492971191943216) (lf 106115557171361) (lf 106115557171361)) (node (lf 436900847076180048) (lf 101166882127920) (lf 436900847076180048) (lf 436900847076180048)) (lf 3277145)) (node (node (lf 1008911880453079184) (lf 9371927890719907987540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166948361) (lf 999880490264281096) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 8191264178321450680342) (lf 8121032805) (lf 8121032805)) (lf 1026926277485690944))) (node (node (node (lf 9463472261) (lf 1008916274136809496) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 1130512367516958732) (lf 103915728511117) (lf 103915728511117)) (node (lf 48384216547396) (lf 7453376393276635529224) (lf 48384216547396) (lf 48384216547396)) (node (lf 8121147479) (lf 7305703376888051138596) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 9150638997438796218412) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 1130514567882424352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 855766402505097238) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303))) (node (node (lf 221203) (lf 9150566950839874437184) (lf 221203) (lf 221203)) (node (lf 15235342531) (lf 138004682702958) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 1044942875622441028) (lf 15772459235) (lf 15772459235)) (lf 94567060045848)) (node (node (lf 15235113123) (lf 1026943867054456918) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 6051225685288554807304) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801099) (lf 7453277323980437848090) (lf 61030076801099) (lf 61030076801099)) (lf 1053958870366240852))) (node (node (node (lf 1237127) (lf 136347495612440) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 138001461182526) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 8781650052977196253192) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121024600) (lf 1044925280483409956) (lf 8121024600) (lf 8121024600))) (node (node (lf 9731940489) (lf 8043735279319965663286) (lf 9731940489) (lf 9731940489)) (node (lf 8523358271) (lf 137999715794980) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 84672328106010) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 122058139484240) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 9150539933640156676168) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1130531063107223622) (lf 125908377215173) (lf 125908377215173)) (node (lf 486445941139210276) (lf 6051252714582900473878) (lf 486445941139210276) (lf 486445941139210276)) (lf 125353654517784)) (node (node (lf 125355869642884) (lf 9371999951612480929882) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772377291) (lf 7453205256490795139080) (lf 15772377291) (lf 15772377291)) (node (lf 1648378493627121710) (lf 6125057710773940551712) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 139647305891926)))) (node (node (node (node (lf 548875) (lf 1144042957273284714) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1103475376321282056) (lf 3154485291) (lf 3154485291)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 1949872) (lf 7453340377673756033056) (lf 1949872) (lf 1949872))) (node (node (lf 1155211) (lf 9371765739143089799212) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 137998776270870) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769429) (lf 7453160222693544607756) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 7969903258232626429990) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14228299922) (lf 8634103147273783115830) (lf 14228299922) (lf 14228299922)) (node (lf 1581121) (lf 1130507971483648042) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 90169886244900) (lf 140202699612319) (lf 140202699612319)) (node (lf 3342663) (lf 8560199086184591867974) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 9150639012831959007304) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 693635715602530312) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847495) (lf 828755799991205910) (lf 16577847495) (lf 16577847495)) (lf 981884783653765174))) (node (node (node (lf 1597579) (lf 1116992771199516696) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 1130531058946473992) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1071957875511640072) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 6494001601647080685604) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 981879282807259180) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 1130525562596212762) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 7453376395475658784780) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 909828291610361904) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 8634031095177303195712) (lf 100065692762246) (lf 100065692762246)) (node (lf 869299194305052832) (lf 1130531061630828592) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025212121) (lf 96766956011568) (lf 123710025212121) (lf 123710025212121)) (lf 3309929)) (node (node (lf 2617548835) (lf 9371954912317672259668) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 5903633718300100444168) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 8560289131788860375062) (lf 1908965) (lf 1908965)) (lf 109960223178824))) (node (node (node (lf 10000375941) (lf 1144024264971190296) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123788) (lf 1130525561656688652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530389) (lf 8560181037701221892104) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 101166076264484) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 8043645207327418089526) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 1130531060557086752) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 82473304850454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 1044939579503476798) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 9150593972437638709312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 138001460625470) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 999907978860281926) (lf 1859779) (lf 1859779)) (lf 105562176487448)) (node (node (lf 368677) (lf 1117018059967332438) (lf 368677) (lf 368677)) (node (lf 1044953874296258696) (lf 7305604282303086018568) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407411765419) (lf 7453340374375221149722) (lf 131407411765419) (lf 131407411765419)) (lf 119855827861590))) (node (node (node (lf 1140924421) (lf 1053962166686400536) (lf 1140924421) (lf 1140924421)) (node (lf 12819243183) (lf 134704671129688) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907479) (lf 738671712144752652) (lf 65427317907479) (lf 65427317907479)) (node (lf 1121531563521933528) (lf 7453250308979743342630) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456905) (lf 9150539923744552026166) (lf 11879456905) (lf 11879456905)) (node (lf 4228309023) (lf 1130534359360454692) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 747685509006147616) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 891817185193279550) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1026930672914841672) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 1130525565817438282) (lf 14295801989) (lf 14295801989)) (node (lf 1099005867797004452) (lf 7305631311597431685142) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 136348770959384)) (node (node (lf 10846928735012479320070) (lf 9371972933313251541088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 8560009900915381501960) (lf 13624713357) (lf 13624713357)) (node (lf 1958123) (lf 6494001599448057430048) (lf 1958123) (lf 1958123)) (lf 1053962168901124186)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181000739) (lf 1130507969201946632) (lf 7181000739) (lf 7181000739)) (node (lf 14966972619) (lf 8191120055436793167880) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 891800692518862880) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 7822320301741961707564) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1130491477735243802) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 7453178237092054122508) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 1044926379995037734) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 17044108140563) (lf 9371999931821271629878) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362469408) (lf 1130514568553513002) (lf 4362469408) (lf 4362469408)) (node (lf 9371954918371161129118) (lf 101166211039270) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342667) (lf 8191327255104513048646) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293657) (lf 1008922871206690900) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 792714907404861448) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365787955398) (lf 972878684648833046) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 1053942377691824182))) (node (node (node (lf 7158066364012550996100) (lf 981890277923356696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1130488178260787212) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 7969849198544423469064) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 747687703466000420) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 9150566939844758159404) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 1130494776672829472) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7453367408067613327408) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 1008911876090413120) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 134703463465030) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 111063023648842) (lf 123709958095064) (lf 123709958095064)) (lf 3285391)) (node (node (lf 11208532131) (lf 9150639019429028773972) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 828744803935240200) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 6493992588950267789338) (lf 1908937) (lf 1908937)) (lf 1008916277022687304))) (node (node (node (lf 13221666949) (lf 1026937269984591896) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 137999045263386) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 8560199052099731406856) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089207) (lf 882795692287361060) (lf 2089207) (lf 2089207))) (node (node (lf 3288473613) (lf 9150449851752004452406) (lf 3288473613) (lf 3288473613)) (node (lf 4228210715) (lf 1130500274499485732) (lf 4228210715) (lf 4228210715)) (node (lf 6241869909) (lf 738675011216506906) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 108863999836230) (lf 3326231) (lf 3326231))) (node (node (lf 2214813709) (lf 9150639008433912496192) (lf 2214813709) (lf 2214813709)) (node (lf 13490495683) (lf 1130525565414785092) (lf 13490495683) (lf 13490495683)) (node (lf 1876069) (lf 127553281785936) (lf 1876069) (lf 1876069)) (lf 116557292929048)) (node (node (lf 6778363941) (lf 1144050653250650198) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500754599946) (lf 8559982879317617229832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126030764498567338) (lf 7453376403172240179226) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 123154631229526))) (node (node (node (lf 79791760533807327459983364) (lf 1053965465221333016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 138004682408046) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 101165003014156) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 882806693175001126) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 1026920777310191670) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372703) (lf 138001058676774) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001951) (lf 855771900063236128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 972881979022901310) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 8265123239698251857992) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 138003608223824) (lf 1630279) (lf 1630279)) (node (lf 16040927459) (lf 6125057705276382412822) (lf 16040927459) (lf 16040927459)) (lf 94567328825388)) (node (node (lf 3288653861) (lf 9150639028225121796196) (lf 3288653861) (lf 3288653861)) (node (lf 13557596300) (lf 7231862342004387381256) (lf 13557596300) (lf 13557596300)) (node (lf 2089199) (lf 747685504442744864) (lf 2089199) (lf 2089199)) (lf 1144034161448697946)))) (node (node (node (node (lf 1335429) (lf 1026915279751708696) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1103492968507588616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 855785093397463048) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8191264183819008819232) (lf 2056437) (lf 2056437))) (node (node (lf 9731940485) (lf 9150485875051465343020) (lf 9731940485) (lf 9731940485)) (node (lf 34638307581975) (lf 1130500273828397082) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 828753600296828940) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443547838) (lf 909828291207708714) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 47830836371475) (lf 8265042170506912530496) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115691389105) (lf 1130531061228175402) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 91269397872678) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260753) (lf 1044957166320730192) (lf 3260753) (lf 3260753))) (node (node (lf 123708011454609) (lf 1144030862041071700) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 891794099207192584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787725990) (lf 7969885235038023893014) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 900825487650652224))) (node (node (node (lf 4630585349) (lf 1116998268757737496) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1130496974353940492) (lf 95119232770189) (lf 95119232770189)) (node (lf 981901281160872082) (lf 882780299124572168) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 7453250307880231714852) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 9150593961442522431532) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 138001058627616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 423388948615282714) (lf 747680011448008726) (lf 423388948615282714) (lf 423388948615282714)) (node (lf 3293453) (lf 7969903263730184568880) (lf 3293453) (lf 3293453))) (node (node (lf 48380189523976) (lf 1144019866924793920) (lf 48380189523976) (lf 48380189523976)) (node (lf 14161584323) (lf 16443179088) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 909831588266197054) (lf 123709823844512) (lf 123709823844512)) (lf 3187075)) (node (node (lf 11476983971) (lf 1026940568519524438) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 7453160220494521352200) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 828753601236353050) (lf 136904835899593) (lf 136904835899593)) (lf 1144024265575612488))) (node (node (node (lf 188423) (lf 119852807929880) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 137999850569766) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1044909887320621064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295513) (lf 7969903257133114802212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5435957257) (lf 8412616117599299239990) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1103490771363348516) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 101165405732890) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 999910180299456586) (lf 3227943) (lf 3227943))) (node (node (lf 6174228492) (lf 8043735289215570313288) (lf 6174228492) (lf 6174228492)) (node (lf 125908377182403) (lf 138001997496390) (lf 125908377182403) (lf 125908377182403)) (node (lf 486445941139456068) (lf 6051225692985136201750) (lf 486445941139456068) (lf 486445941139456068)) (lf 119856096296984)) (node (node (lf 125355869642914) (lf 9371954915616207143002) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 828750301493461000) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 8191264180520473935898) (lf 7315693613) (lf 7315693613)) (lf 136348502523990))) (node (node (node (lf 109960357789828) (lf 1117018059967332376) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 1130494776001740822) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 909808497985142796) (lf 48934106603545) (lf 48934106603545)) (node (lf 884828) (lf 972878685722574886) (lf 884828) (lf 884828))) (node (node (lf 10403111059) (lf 8265123229802647207990) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 1130514568285077542) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 972865490375082016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195205) (lf 8191246189211708604484) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 9371927884122838220872) (lf 14966595743) (lf 14966595743)) (node (lf 12027628456416746422278) (lf 1130531064717836382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040927431) (lf 7453223278585886048278) (lf 16040927431) (lf 16040927431)) (lf 1116987274916986924)) (node (node (lf 7046832167) (lf 1130480481410842632) (lf 7046832167) (lf 7046832167)) (node (lf 1695823) (lf 7969732104954111623176) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 7453277327278972731424) (lf 17114718383) (lf 17114718383)) (lf 1117015860944044039))))))
set_option maxRecDepth 524288 in
private def p34300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2adc54d9093141a04d440e5093809201fa836c1e704fe183c804827d201a425c82f8ffd205219ec33b86791fbe0c14186830f0316424c53f8af120da2c0c02f82570d5641ce207840b20e5424e13f81f50b02007c0db807f212628bc1018aeca13309f4806867714be01a41568fdd061a07d405e801f014a424284bc677030e0abc186500984fe183c13e8677030640241868031003a0ab403f8a0d03ba42561018ad2a0a3039c8285093840a08245068a0b036e07727f2c0b7017a3f92848ca59146a055c52b41e783ce09fc03f8049009607dc52e407f80ca01fc847c5b70c25079e0f381fd210201545004ff980ce061c7fc41e783fa07fc8408a2f0b5e079a40ec67b0292207282fd05f14f2059453d508d84fe183a845c6e103dd422610c80b1202e1b9a372c73f0dc93e0e0258f82a10f19ec33c8b171efe2c52842c1b303dd420e39e86dea10307dc0fe8a0aa0ff05f419080ed034141f60c3907b855e41da83cc73d0d6541de0338130a0eb19ec33c8a211efe2872836c0d101ba2834032906ca0e72bfc7bf8afaa0e3101c580506f80be02c48168126a0db037406b8a0d1ff628f2835c33d07f941a6065830ca0cf19ec33c90659efe2d7a831c0e101ba281a830c51b1639417e0b3816d152d41760248f6ea0b719dc319862702fa4034162830c8d771d0435d505996be41545bb50578e821b9a82ac41b207d414e361873f0d71414604780470149413e206841116b5413638786ad81621ab4366504b8d8e02c2824c0b106fe1b1c823c73d0e114116030806315f5410e19c904188da0e0a81fc67b0cee146a81ec031044940ee5948f7f16493fae0488feaa0733dfc5b1503780f201240258a5ca06b012403c5033a05a02c2378c6f1016140c639e86d2a05f11b4542502d8da61cf436346f18d923da409046ab81621b2c14386ab0de140ae8158aaf02ea29e2815c16d02e22a42814c08901162a72813c08f1fc9406e39f86ce9fd301a403c4fe79fd21aba7e1c279168f01a415681f4966319e480d4a538d0619e47f38a53011e2cc47e18279168e092c80dc1bf04492d1e7e18b471fff19dc18f82ad06093f0e5988aef14a6406c58381f91462011c7a44b3194a63f9c1228b3100a2406c7e18b0703fa3ffa7e1c06904f206dc7e181f4a04b05b40904fff9e9228c2529ca531fce408c80a8ad11ffe060c8124fff9fce408c13786771ffe0c22812c1571565408e34186792043093c129809304ea407280dcfe70d0619e433b80b3016e02e4184828d2036093c80fc253203b06e4112501b81423f9a80cc73f0e09405e3a086c4a02b05f433b826f06460c22809cfe90db14046319862700ce01a41628fdea01f02dc14a500d8cee05f41908308a017039c03c500983063f2a803c0510149400e36a87370dc14006367873f0d5d3f9e8018b47063e2cc47f38fd10cee077c57781f7160e4004802c2ad0619400e7f38677061240067e8827904de2c1c59881f703be2bba7ffc31f168d3ff633c8ff581263fd27b0c0951ec11b8e35586e29fcf02dc05e818302fa3f9a7fdc04700f13fe6157812a9fef1b8c05886ab0d953fae33d8fea9feb09d411041df83be007c0f34ff38cf63fc604881509fdf0f0c7ea4fed81223fae07f81549fd31cfc3614fe795662b440ab8a7714a63f9602780a49fc719ec33c840f08163f865b58f7f16e53f7e33b80c3018a0c327eec6771fb702dc05c830c9fb301a413c8fd7836e07d27eac06500fd3f4e22b81109fa316bc3054fcf804200d40ee4fcd81da01e27e5c67b1f9302440aa4fc78836146a7e2c6450cc53f0e1568b46860f168c3054305860e03241824fc181960c227dfc5f70d393ef6320836109d611620e1c1c1038618ea7ccc63d094e3e627ddc6410d153ee626e81930a513ede0a4815c9f6b191434a46a58d4a1c642124fb389ba14a27d8c18b0612033428c4faf8caa18f416586729f3f18f47cf4fad9ece00da7d5c64d0d293ea60cb83149f4f17043054fa589ca1a2a7d1c11d05493e8633b86510d393e7e2da866e9f3b03c414a4f9b8c7a3e662e0866e9f2f0a4c14580ce9f2b09d410e4f9384e6087a7c8c4eb06da0fca7c7c4e507ce0fca2b6c63f0ad93e3632682eb05453e2e2178442847b06e411e821c9f13106c7a84f8780ca3e1607780789f0701941e3807e9f0303ec0854f7f812a10541a183ea9efb03dc0854f7b821600c40f14f79816e02ec2894f778cee3dd616f868a9ee702ec06581a29ee301ac1c44f6f80ca03b403d4f6d800e00140008403072a119c1be81231ed71c2c7b4c7370da915e62bc85830c753d9e0dd81bd0c753d96035841507113d8e04a867914563d8620b83ea9ebf194c3374f5d8cda12d27adc60b0c2609c47acc41f019d3d5e07e843e9eab13a41fc4f539ab6334c2338d4e9ea305fc2894f4f8802109a7a6c0ed02f6068a7a5c0ed1e93019403c4f4781da01941e1807a9e8b03dc08641ab89d20ff20d2c1ab016e069233ac4a90ce93d0e31e86749e8318f432886729e7f0194077807c9e7b01941e2807c9e77108c3828f398e7e1c6228aca21097628aa288c5150196144279bc649093a199279ac27704413cce0df821c9e6318c43118f2f89d21a2a796c647091619920a7c107029d3cae32486649e5310dc21c80369e4f0b9416c4f2589aa13bc791c4330979) (ReplayFast.packedGroup 6 0x43c2879c08f0cf208ec1105071a0e243c63048b06a1df3df416450eda0a602c2875c1b903b943a636280b0a1cf0cac16a4f39816210a479c86c2a1cb09c430550e3812621ba870c0eb0529437e0ab90071481088e33c8093046e088a86ec27b0c1943660188152a1a70a3c1274fc3836e3f0a868c1571479433683c86bca19303d409050c789aa10cc27784bea18313bc4f7509d8cee4272853c0691fad42760c1826f0611424e2fc860a9fcf0a1418b4f85812219ec869497b85ce0c4a0a8c539213a05424acc6830cf2094c128826b044921be33c895882a314e47f580910cf6054435981352181054629c8f85030a060c0b180cb12f60c3c7f5867b0cee19e4442886f212605447f38a9082a314e4048867b02a21da6079815282a3036c33d867910de1da433b888500ba14e40488151053a048436786d50e7e1cdc36c86c9033613c40a98b5100660bcc1f580b116de10045bb50938cf619e44378677110a2b347f3c4f1218e21da7c2cff30a71296681886da92f714e48648feb0d6604d484d8a548d67426c52c453982a21a0c29c8a9f12f62a5c7c28a0503fa2a8454d82ad05662a8c1978a79026a1aca7c2c5392126295a4bdca5712f62814598c065132301247e6497b8a722a7c5508209156219dc33c8b310cda25ec4e98fc513a925ee29c8a9f04122ac45508b310cda05440fe8a9b056629e433d867712f614442598aaf077611b4553497b9f0a01d429c8a9f14ae080c54c80550cf619dc33c853302262abc251899109f625ea7c2c539153e080c54c82091562295c02a81fd153606dc55081e30ad62a9401f8151219a2a8c1598a7902e6096c02e867b0cee19e4442876910de13ec557817f0a663f9a598c539153e080c54c82091562295c02a81fd153606dc0f1856b0d02187c3188459022514e652b853914bb01940248f848a73281429c90a70a72295c0a886330c4e19dc33c8a5d14f20b0c16482cb06562a5c09a888511063f141038a9900aa06dc556c28f03b9297652b80f716622a6c0fc90de8a73054429c8aad14ba2cc4319862705822a6c1008ab1215319b416a4b3182a20acc5504a5d955a29740388aa300ba29e4854813504da2a5c0788295044e2cc40d050bb8e461bec3604b3194f205cc33b8679017a05fc5988aaf153a40a413090bb154e11b449d82e713a942ee0a8829d0cf619e47bf8aa9081602c436286c70d961d0439e872d0dce1c4c36987390432005400883dd024e164c27d85ed15652ab6556805d02a20a7433d86770cf240541378a970612436406d8163030e062c53c8aaf026a01dc357873f0d9e1c44092812108da002c0098aa71efe2aa420583dd09f62212556c67700ea29741378309031642ec5574a5d95461ace33b867914b914e655685390d660eb455550cf86760e2229ccaad0d0219dc33c901504de2a5c1848187031629e45578539219d1ace8688ab1155a295c55190dd0d662a6c85481f901ee437e54c90db80aa042a359c05d02a209b486c90db0d6601dc09c8aa1056629e286ecaad0d0219dc33c80f115562a5c29f852513e60b9c4a646b38d661cf438e86af0e7e1ccc3048aab156609a420385e908521a3c28e8525155e2a5c0bf81a6a1b7037c55550d9807600f451b90d79532435607582450529434630f86270b4619bc16a8aa0a19b0ab480a880ea00f023c0758245200d1ab63568722a19319dc33c8885107a42de17382da94bb2214173883c92b306fc1398224901f2a6c0fe8a9e82a3432452b867b0122203c0c2815091931474288480f85b64324464880f14e219ec33c89030cee245c27d90d0901f203c7f58a5491ab09b40fa480f853e297c34188d505c6063c197880f1fae42dc4ac81cf14b942de14788d491930b6c40788d505c61a0c33b867921aa0bc485b832f152e3fac53d829f156e3f5c55a81cf051e232285bc6770cf20b6c17888110cf642dc16d90cd21a2435c08e817b14f1435e16d90cd101e04c4868811d14f13f9e33d86771fcd435686b90d49fcf145c1ff841b15562a9c06f839901623f9c03b50d78cf21e5c33d90c9216e295a86ad0c914b1434e00e8152a19319ec864909981224262868c6770cf223e417889d4a19f119429089c8901f19dc33c880f05e21e52864c2db11aa0b8c34190c914f243348678a0500ca012403c80ef01da0cba867c13502722a8454b8aad06562a7c1048ab10cda0b42866c6770cf220b41788884a19702dc0619034a193019c07b812ea18f1a0429d50c58cf6430e7f590c182a603e452a4fd784da3f5a85fc677063e0c1285ec27d0c1d42ee33d86770cf2221443784fb10c942e60aa80f914cd42de0bc8150a16b1b2c05850b395463fac54350b19fd62a82857c3eb169942b61128b0ea1570c3c46a49598cee19e44ac50a9954618cc31382c911a9429e18f8aa092b32324178888c91ab19dc33c88d505ca0bc44ac48d58cee19e448b82e711a9429632584f50d29428e5a6840d16a9427e0488679213d42860c1830ca13f088c110803101923f2a84ec1791fe53fae0c08feaa137024433d909981f2054a84bc2f105b541b60749026a01b2a742e48aa883cf42340f3827f201a2bdc0fb81fd15b6285403fc04b00fd145628a8a04a01b09fc804c5810c25207623680f520dd079e13f81e70c1e09f484b900d2012426483682ad14fe)) (q (ReplayFast.packedGroup 6 0x43f2520c13501b6058c02e8003000a048c0fe81ed165a02c423684050816419c59447d58dc204d406d81630336062c0fe8b2d0a462caa370c6d5053a42fc37081f915b51b860a990df15411b560a981fd0daa2a7c550831f0fa91b560b181fd026a017486486d502ae1cdc3ea86e103f23f8c18f8a41200e2b6a51ec13501b6054c0b1805d14be28f40fe908b15462c8c86486cf02ae1cfc8358a430d5e01dc803803d15b9422e52f8a3d03fa036c0c780c9017a1a0c33c826503f208048458221212a055c3ea832f05ae28fc8038ad4a12b054c33c80c9017a0884814816300ba2a7c5588a9d036618245558ab3080e440a845ca3d14be063c34187d515a70a3c1974a3d82a6032451e4a5f82a603245698a3d95362be48458a3d14be3f9484a90ad85ae2bc284ad0f3047e4254579508b82a6055c54d4ad3853e41c408a906b21150a0e08a8677061e0a0c14e830515a60a7c835907121171a8c01d803d14862b7480391108d47054c55180f50112063c08a818d026a036c06580c3017a0174340867b0cee19e403b86af0e7e1a8c00b833307d614445a6853f066e0ce45a48b4b076a0e22838c0c9017a19e40d681b3215941ae5a7838b0196030c1cc83a51696433c5a44ad3861e19dc141829d060a0b9457c4283861e04d406d811502a6058c02e87d51536022486486d50e6e1b2483580b105062b4c1038203160a2bcc87890d08507054c54d828315e6401c868506b8cf618cc31786270cf241cc581818b05922be488f831121560f545798aff20e2404e7bf859c8fab054c06580bd0d0219ec33c87d503fa404c54f815103f22a64111820115621824559906b2019404e0b181fd026a017486486d50e6e1b8480981f91fc5404e02e813502c6432436a87370faa404c02e81f90402435c8458267213e182458f822315d9435e06480bd0cf206b411290c382ae28fa84fcb2104462bba809c05d026a058c86486d50e6e443a3eac13502c6032402e86b321921b5439b86e103fa07e47f190f321aa1f5456a4fe381922b5c3eac1b304be07ba359c153019207f40fc90d7153d054e80990c302f20614871909f0d66054c2098405081e3f8c3b4c59316bd1ace340808b011a2ae4843846d0a762c6c29187d482a7427c87190c302f206140c1816300ba054c5878ab901b61da435980b08ed3438c55c86810cee09a459085930a762c6c58a852308da0bcc4e646b3a18605e48718ab921b21da20a9d0c302f2054c09a86b282a7449c84f90d92186060c0b180cb017a017433d867902a600cc07983eb02421b5439b86c90e1602c41308263169a2d542c99043169544a613082571645449e0bc9118a13f438c86c90c302f206140c1816300ba2d445668b1d01b6022c130909f01621da6363873d0da61da284fc185019602f433d86791702427c5b74b81881210345b185931701436686c9013a026426c52f512580ba00fc1d48076a0e719ec33c9072a24709a45905041819602f433d8679169a3dfc1f58b4b0666410286cc29d0192030c05e867b21b207d288ec5930b022b841038b66a2370e4c1bf50c39fd60614548911303062a1c8098a7f21c62a04130817914f6036c0b1805d011602c4365872d0e721b0c39f871921862a542c0859315262a2c547839f222f148c21450c38d1e17aa84fc3eb0066054a809c0bd0cf6430c84f901302f2032402e81fd03f22aec56b910f0e6e445a862c4131fc5427e0a18151030607e4100909f218a2b7488a8b52a18b032484f817903f2080488c90131fd6060c319862703d20b240c2805d218a022c0d9910f0e6e448c88e911b21aa2baa891c179222e2b42890c60916fd2b465688acea23f19ec33b82e7120d44760bc81f9040244640a18151019606148098feb030618cc31381e9059243140d9808b017a1a0433d86790b92446c8358b6ea2370994809816300ba104c881c0b122061b1a88bc6d50ed143163408677156a4474340867715d62bb43048aef22362b9a84fc17903f208048098feb030618cc31381e905920c3c8629117156a447c56a828f213d447e0bc81850d0219dc88ec223163a2c7c3048b211636446e29d868f0a46243237bc7370ded2ad655c82231569446606d80df1591445e132901302f206140b1805d221e1cdc36a86f705ea1da45668acf0d1e2b463048ad08ed3058c05e805d0cf604d43b450c5a02605e40c18163017a017433d8ac115ba04d41118b0f221e1cdc36a87698ed20482809c14302a205e40c2818302c60174862829f15822d440fe81f9040207b406d813516462b745a98223161e022c88a830f0c122d545a784130a4602c4809819aa22b088c58780cb019202f4340867b0cf243543048b550b922d34835d06b07d544460fe9110a18b02f486251138cf619e4205840f151a3dfc545511196460a7c541510f84be06cc845510d8cee09bc850501d866a100c80bc0170162405c35346eb8e5a1baa56bc67915ae2c24049901ca2170abc85f510995820c7c16a510781ee4402882c0551ef91bd60d986f505ea0b5c3478ab10c122aca37ac6f522071cf436f81eea1ff43fc55942238372088a097c067025d44060338189025943fe16b8b20a1fb0fac59450f580ce03dc87a47018e7a1c0287dc1b9049d43e607b8ff8a1ef019c87ac17b02591c3e37d870ea1e309548798af104c6) (q (ReplayFast.packedGroup 6 0x11a430d4ad79efe2dba524c163149202c4363873d0e124102567c1eb21c62c3c0a99029019602f402e867b0cf200f40d8801704320ccc2e490ae8deb1bd43074abba09e2dac2048b7295172d440c48a868deb40240f546b38d8602c2141c5af03bd07b6894825b161d07ae0a98163019202f402e867903da0a0c0c3817b03d61bd454d8ab715f22c0c839808901b61acc57983110d56089c11090ac8d670a0c0bd86f5156e036c0a98a9b011207ac0b1805d03da2c0c83980b10d861cfc38c86b30c122c145808a7d8a460ebc21446f58dea1acc0f681fd040244845964a55965e15fc59246f594aa1acc2f1828302f6054c0fe81f904022a0c5448a7d01b61bd42028b2a8deb054c3598a8901120a0c0bd85e3150607ac0b1805d0d5a1bd2544ca9f0c122ac2541cad115751bd63598a7d165e15fc59286f5165529f63048a7995da088c16b8b1e94ab1acc141818703fa0804591860916a5292633d86790816103c5a68f7f169507ae064828302f6061c0f58a4904ca096412f90b315822c3c53e8b2294930324141817b030e054c54d8ab715f2098412d8af114aa2bca359c283030e1acc367c6cf04ce09a457c46cf960e09945aa46b38506061c06480bd0cf21acc5838b550d9e2c8411281b903f22bba367c15305ae2aca359c283030e07b40a986b316062d4455786cf147928ee81c8b6e8dfb2dbc7bf83eb16c60ccc19e911b16ad1b3e06480bd0cf208940dc81f915d51ace359828302f6061c0b1805d0d0619ec33b841314760cbc3678a49011202c4363873d0e121bf45418ab715f22bfc579868f14f12a0e06481fd03f22b5a53cc31109762522524c153101d1b3e51d81530d9e203a51dc4130d66054c0b180cb017a017433d86791476054454d8a49205240340588f7f07d61b1c5538333067a1cf45528709223529260a9822303f22a6251dc28302f61b3c51d8ab703f22ad251dc4130d66058c02e808901621b1c39e87090d9e1bf436487370e560a0c0c380c914f22a0c3478a3b09762c5c879815714912a0e0648b0f14fb43cc53dc157148528ee0b184ff0a462c6c06490f30446055c0fc8a3a94f32bc452ad0f321a11bf606580c9017a017433d867907a60fac01a8333067a0894588911b210d1b3e35980bd019619ec33c8283030e05ec209816300ba022405886c50e821c4c36783eb06663dfc363873d0e121bf45648ac314830e641bf46fd850619e433d81870826058c02e808901621b143a087130d9e3dfc361873f0e320b5c5a78b4b0deb148c1cc84228d9f022420982d7169a12ec1edc5c907b51ace141817b22310a0e0f580c9017a19e453f8283150208940dc81f914f90a0e0f58a7f05062a540fe820115061824549428383d629fc12f81ed1522444c0a98a790112058c064805d0cf619dc33c8283151a12ec2e489e70d1e2a1c82d8a7b01b602c436287410e260f6a141c0cb017a017433d86791efe0fac545803300420ccc19e8a89007e0e4c1bf87050e7e1bf41a88441021a29520f6c1eb031229fc0fe8a8302a629e40c58a8703f229f411182d7150107ae3198627022a07ac0f686b314820b8c164829f04ca054c0b1805d03fa07e410082830d9e2a7c54c82230dea2a72141c1f903fa0a0c55d82d715690a0e0fc81fd01920b5c56b8a5f065605241414a5f961a088c56d4a4183da07ac08a815301923f8c36a8a5f15822a8c04481fd03f2080459a8b230656290252fc0c9022a07ac7f186d503da416c52f4acb851e3ff252fc153152e03d4044816303fa07e41008abf15762ad45678a5f217d1ace0f5811502a603243598fe315962a8c82d8a969fc705fc0c58ac0959703d404486b3061e07b40f5811502c6032433b86d503fa07e41008a4120b60c1455f8abb156a2b3c52fc29d2232097c568841320de1194565866d221129060b180b7019201748388b2315ba2d4c14a822321aa182488a8227161e290c5aa825f01a6104c84446d596a2416c56646b383da07ac08a81530c66189c171829f0592447c85586b30d9e1b540fe81f9165a2bac1118a3d85ae2c7236ac29f04ca05fc04486d515862b240b1805d0cf619dc06f839908061f5605886c30dc31cfc28887190db7147421446d582fe02240b1805d0cf619dc33c8f7f158e14441ea851d1592037c05886c30d8e1cfc39e87190da6108c03a90c88d9f2abc0bf8a968d670a7c88f830f0d9e0b9c0a9867b0cee19e436a846d09de2a9c4868f7f0d663d5236ac67711f91b3e0a4911e83db07ac08a81530196032405e867b0c66189c33c8a9b156e416c0bf82c915f22c0c0f686cf09762bfc1f58035044a42b2367c2e5223d07b60f58ab702fe2c0c83980c9022a416c57c86330c4e0b240a98a9b0112058c06580bd00ba19ec33c81ed15e208941108035044e0fac57f84bb05060a3c57980dd04b61aaa141c67b0cee233c178894883db07ac55b80c9022a416c57c815305ae2a6a0f5c283147a07ac0f686cf053a42fc57b46cf850628f40f5818b1606054c54d813501b6058c02e90c90d9e1cfc36c819b0a462c020f6ca3d03160a0c0f5860f0c262c0c0c786810afe16dc580853b15f6148c236839912d907ae0c580db02a6058c06580bd00ba19ec33c86d50dc21f5436d86dd0e7a1cdc35486d30d9229040fe81ed03d62a7c596808901ea02c400b840b0666) (ReplayFast.packedGroup 6 0xec04e506b81621b2c833c72d0e7217aa82dc5870c15413e83c86e89483100402e83391481410602e8a40a0730c7c5a246a581621a943614b81960207f45954b67965207f457f4b499f2e0c7c8084b3d880a037c597c05d073210a4277838095c71a041fc4acf8052033a566c22903cd11be049867904ee089401a867b08320faa0f5c679162e024c4378277044a2bfc0dc81f915c5054e0a9846f01be07ac5554ac385ae2d4255dd0e316351bd633d8677161e2a0458e8b2108da1a3c4e245c78b8e2c6a0f5c1eb21c611bc06f8b1b0dea05f42e346f5a23211be0f581530cf619e423786f5154e3dfc2c98b2e8deb11bc0a981eb21c640a40b1805d02921bd40bd817d02fe2b5456780b10d8a1b243a087370e261cac53e85930cf219ec53e8f7f15762d2416b8b66957719ec33b8679161e421c5408b1d16421a3c23489e694fb29f458a46f595861bd40c5846f0cf619e45668b3d15763dfc16b90a295772dac55d840720cd2cf65668ac303d611bc37a818b15aa06240a4815321c640a40b1805d0cf619e405886c30d8a1cfc3a086af0e262d2453e8f7f167a0b5c5608b4d20d604d4576800700ed2cf616b8a8694fb0b5c5a546f583d6438c59e8a7d08de2b5452982630dea3ffc5864b3d94fa07ac37a846f159e05240a990e32052058c02e80b117023ffc0c38a53208240e455f86790cf63dfc0a981eb21c640a40b1805d01621b143a087130d861cfc3578149150a04d48278aed1679413e06580c300ba0ccc0038389071601da820c46f167140e60f58fe3a1c62c325c0c6c90e6e1cac36287410e2640a45c04fe187ae421a5c0c1630cf619e456b8b4905ae2d2c5b7cf7f16cf0f6c5a64b4985ae2d5256bc67b0cee2c3c55c8b1d16421a3c27f819310e529f60f5846f159e054c871902902c6017453e8ad70e46061c37d8ad50d9b1b340584ad595aa09841318b4b0b262d5256ad0e3161e2c542c98ac894932b245244acd83d6438c23786f5162a2b348038ad5040e161c58f4ac388de1bd40f585931586055c523900722392b5e37a81eb02a606347ff846f0b262ce2567c67b0cf22a948628b6317022b5a552c59316c610145af4a9385ae299a541c67b0cf23f8253ec46f03d616042c98b6315862d9c53e8b5e94cf19ec33c8b4b16a23dfc25d8b4c8bcb421c25d8b1c88df054c0f590e32052058c02e846f150617945598a9d154a098c0584a49961e098c5aa46e187d62a4c19e8b488bcb2dbc237815303d6438c814805d0cf619e40a481470bca063c0bd817d0dc22a1c5878b5508da098c4e085c914911796533818b08de299c529818703d6438c33d86770cf22b3c1318a81163a11b44e085e513892b3e53381870dea07ac7ff8a8302a6438c814816300ba02c4363873d0da62afc5428b5708da2d12533cb6f150611bc37a815303d6438c814816300ba2c3c5aa8ac104c6055c0588a6714861b148038fe50e822b7411386a70dce2b3a5b7ca8308de054c0f590e32052058c02e8ac901621b2439b872b154a2dbc0bd817f1fc643fc16b8a81163a1a3c23685009fc7054c0f590e320522a0c0b1805d08de2b240588149154b2a0c2378153019602f433d8679165e0fac549833d15493f5e22b84b496e70b5c5304b6f85ae054c0f590e320522a0c0b1805d08de2b2405886c30e7e1c6435786f516362ae41cc8157147e401c56a803d0846064c03b4b5780ba04d40914b2f83d6438c0a98b2582a22bbe8068ab295db17241ee4acd83d6438c55c815321862a72564c26122452a4e363873d0e120ccc02e911a949f055c5274a8b853a07d2541c46f0822100c5be446f83d6438c0a9846f081e100c5bb8b1b1556062c2e3c2d7169d11be06581eb0b02054c871902902c602f402e85c708de2dec1cc86fd084911be2e380cb0cf2054c0f590e32052058c05e805d0cf60e7c37e8a8308de2a2c1c0837f08da0ccc19c83eb151a05ec5634a8ba052058c384873d0d8e02c41308425163511be02e80bd0196058c0f590e302a640a42e3839f0dfa2a2c0bf8b1d08de2dda545ca8300ba02f4065816303d6438c0a990290b8e0e7c37e8ab9159211be130842901621474366870f08dd2a0e02e80bd0196058c0f590e302a640a433b85c7073e1bf433d8a83151610a428e846f0e121cf436380b104c2144458e446f80ba19ec33b837f067214442374a8b8dea054c555820715ce055c8038a4c9507063c02e80bd0196058c0f590e302a640a42e3839f0dfa0b8c37a80c309da063488b820715ce2d041598fd68dfb19ec33c871d0e461cf437d87090d9a0dfc0588333067209841f58b168d47148c79c45c78dea07ac0a985c715463ffc55045c78dea07ac2c085e304fe058c3518b5316f605f40c3818b07322a0c54985c716fd1a8e02e839f0d461b8437e8ac1169e05ec543846d07021c1635287048dfb1bd40f58fff02fa2afa370cfe316a205f456646a3873e19dc02e867b0dfa13b40c58a8b169e1a8c1bf86e10e09232646484288d47001c00a86a28dfb1bd40f586fd16a22bae7ff8b448dfb0e7c0b1805d15d6061c37e85c781ea171a575c0cb017a19ec33c8b4f0a4610a438e873d0e120dfc1998339215d1bf60c786f503d6054c0c68fff1509171e02e813508da048c7b5838088df032c05e805d0cf619e437e44698d1e12ec2e3850108de)))) (q (q (ReplayFast.packedGroup 6 0x33c3fb868f21fd1bf636487370e5604c4871814910de1a3c27f82d70a462ae20f5c3990db204c413690e300d20524044815300ba1a040f586fd158203c40678a85811e02541fc46fd89da2ad435141eb826209b436c867721c601a40a4808902a6017433d86fd01e2033c04a87f703d60bcc05846fd89da0e640a4808900ba1a0429d86fd14b30b5c55c46fd8cf6148c88b87e90df91b66098826d21c6054c33b8a8705c640541868fff223e0a7415d86d914b2294c044805d161a098c05886c70e7a1b4c54290c9026a2afa52cc41d1671270652c819a8db32a1c09881530cee09b418682bb06120c3c1719015223e3ffc87181490112017433d89c114a62b9c575841716d6098c05886c30d8a1cfc3a086d90e26144428e8b6f158e2a3409a819a96df0ce45764b6b82623ffc7f14ae787320524044805d09da2b9c13180b10d8e1cf4384902f0701270654381311ffe107c5a28a870262054c33b826d061a0aec20f90150d0214ec171911f21c60524044805d0cf619e45738b6b016208544f389db09ea27025b5c419150e04c40a9867704da0c3415d82e3202a447c02e86c70e7a1b4c5b58ac7151a04d407a846d02452dae36287410e2605240448b6a95cf1a0429d867b15722a04291846d13792a1e5438ae702de2b6c20d8b4a95cf2a1c09890e30bf229240a4808900ba19ec33c80b10d8a1d043898ae7160f2c3c5a58b6f16a92b9e09890e30bf22924044805d01621b2439b872b150e02ec0a4815310de2b9c16b8b03963a106c58a4ae7a1c61a3c27f82d70a3a148c0d18ab8950f04c40a98b0302de05b45738a86960704c487185f914920524044805d01622c0c36287410e262c1c5a88417169a2dae19c83d6960f04c487185f91492022402e80b116060b5c8718b1d0d861cfc38c909e96070e642fc81310112054c02e80b10d8e1cf43848b03160e2b9e5738b34960f2a1c236838096070b5c839813095cf01a415988d5006204ca56dc16f02e22d4255ac681031e148c29d8ab4956f2b041308ab8956b19ec33b867913be276c10a82f3161d07ae363873d0e12290482081eb1699297e2e48b0c9477054c33b826f06120c7c80a8abe826304c413781530cee0c2418f8af702a619dc098826f06120c7c80a81f9157e437c56d413182622d3c0988b0105ae2c6c11181f915cd1fd638c84288d971c1c1edc7410e2504c609881530cf619dc1ed851a88d3024c13580ce87b74454098d111071204c457c86cb16950e2633d8679080a100451d413182de04c488881490112054c02e867b0cee0f6c36780b10d921cdc39587f500d60e245818b070d1e1fdc27f82d70a462bc455b826b01e2033a1c4c6790cf63dfc044816f00ba02c452f838905ae1b143a08713029202242344389871601ac199838894bf297c16b806b0d8a1d0438981490112054c5828fe094bf1b0c39f87190d5e054c02e800700ee07e416b8a5f156a2d8e0788afa8feb19ec33b8b6316d61a3c3fa82d7162a2c16135912c87b7054c868827100d6182489683da94f3017435243db82de022402e83db16062c141d78af114f20984058512d8cf2024c1108ae18522033a53cc1530d861cfc38c8429222e147455b8a4781e2068a1edc20103f229e2098d1110292022402e867b0cf2030406683ff02622d445a581711efe10745a686cf16aa02c436186c50e7e1d0435c871307ae001c52383db161d291e33c9039044244b452146cb8cf219ec7bf868103f22b7480383f882630ffc88881490112017433d867902de291c36780b10d8a1d043898ae11efe04c416b84698d020f5c89190868263444402e8149148e0ffc044816f0d9e02c44378ae102a61b2439b872b0cf219ec7bf81310d961cb439c86c70e7a1b7c00a81ef05e217aa098c16f07fe19ec33b867916062bfc583868f13ce13fc28e852308d22adc0988a7e95f70cac0d04ab5956a064c2144ae195f60b5c5704a4782de0ffc06680c1011219e420c841d16b62bec13280b10d861b1439f87410d721c4c1eb800705ae2c5481c8221148e44b6113809c95c32c540fc822315c121be16b886ea2571d0438983d6a24f1474098c0bb018e18cc313813103520cac1605123a0720fe25b9c0c7025a03340608679006203dc1128b7283d70ce416b81eaa05b02c4816812294ab184c2d1857f14aa44860fe8afaa23f050c33b816520be2b0488ec2bb0619446e33d8679223302541f55115883e189c20d9094a0b313b482c511380d209b4067511186ee434486c4a4d949a40e458d50d18c5e189c868510f949a40e4884c2d71635440e1d28422a1fb025433d867907d60cf4014826d019e03ac0d550f38c5e189c82a90d0965b05bc0448b2ca1e3106c20f8b6aa1b30ddc86bc62f0c4e1682868c6090b39433e20f8b7ca13f438c33d8677213d430e0a9903ea13f2c6c1cc88c890df2c84049886f160e07e484f50b3a1662d6c2008b5ea16710242018b6c95e7096c1328af2a15f107c28d4b2d81ea0a7c8374aeb965a2baa81cc26b21e52bae5818aeb0c1d2cb659681530cee09bc81c8308a15b438c51e4b2d83fa2cb25a0cfff168142ae1cc8424967b017405886c70e7a1c24361873f0e322cf2851c26f0c1d425631785a0a1170cf407583fc959f2b3c1f54b5594a62d52839d0e316360e64862808902e2017456486a4a0e3) (ReplayFast.packedGroup 6 0x107c30482d7169e2b045a88b4b16a60e5c88b4151961e2dcc54e413182a63fcc0a881ed02a619dc13c830d055a04c455043eba13a443418f82c483db1bd40f681510262054c31986270cee09bc184830d063e42c4162415580ba055405843898812164c5a5415580ba1b1c39e86d3151604820a8c13102a21bd4551415182a20554804860e82ab054433c867b02aa3dfc1e98389224229f21c4c15102aa436409881530832446c0198fcb101d05560aa81510c1d0556098815302aa29b40a886f503db04c4407415582a63fcc0aa8131155205440988a9f02a619ec33b851b02621024046825b01ba017451d80b10d861cfc38c90ab155505560a881530cf6030420e838902aa03e45348151019a19e4060867b02a60e240aa8031044a07b407c8131083e28ec1f58581084107b689481ed161110863f28b7b04122caa1f5c15117022d9c1ff815115e604c420f8a3b14f10e26098841f14762a4420e83ff153e2aa45558aa704b61da20a8c13102a619ec0a88aa3012242e20a8c38902a61a0433d867902a21b3c8718ff3084202541f5908b22251b3e0a8813102a619ec33c86cf0dfa02547bf83eb154e00cc0aa46fd8d9e0e240a881531fe604c40a98aa7084201ac58246f582a63fca210c131164905461c4813102a219ec33c84210dea28ec53090e3159229ac37e8b1b0b922952535c0c721c629ac7f5867b0182054c0aa803101e61bd41ff88d5053a2a445bb8a8f163611b4538c08b20dd29ae0988aaa94c304c421080cd01820e240a9867b0cf21b3c5558155006203e4112906514c11bd606680c1026205440a9867b0cf2433c20b8aab16da05542e48031044a2c6a367c627071218bc1bb85a0884303041c4813102a619ec33c86f5150628ec36790e3159229c40aa80f914d6416c21046cf82621bd45418a3b07121b3c53b4a83819a0304098815102a643c482a8417150617245ad4a77819a03040a9867b0cf229c40aa803101f208945308a6b9efe29a2530c13102a2298453b85c914d529c606f83ff019a0304098815100ba19ec33c8aa715663dfc8068aa9044640e4110808d153228dc11380b1007a414c04e46f5819a03041c4813102a2054c33d867915763fac0aa803101f2089456486f5082e2a343f2c0df07fe1da453546f587122aec7f5867b0182054c0aa8031019a19e41128ac90732037c1ff813100ba28ec37a81311476033433c80c10cf6054c55d81550062089456480f901be0ffc02e87e5011602c436186c70e7e1cf438c8709165e29c23f2c0cd0cf2030433d81531576055401882251592037c1ff813114763fac33b8b21163a2a04347846d0fca2cf2546c173152a2a342e48a808deb1bd404586a495770e6406f83ff0262054402e8ab304d243648719029201a105c55d4abf8d022a12543c26515e129e65488768871304c40a983891fe62a8a1c4c13102a62a1c0988153157e0e24536c5931fe62a9a1c4c6790d0219ec8688f7f071221be04783f8871319e433d8a9114da43447bf806b157e09c4304886f04c2022c098815300ba43cc0678a3b071203c405886c30e7e1c645688b71075e29e2568c6091522178c7a78425075e2dfc2918ad0957f2a44536886f04c2022c098805d08060e648618abb94761a92548c13102a6037c543cff3155529b6098841f1476107420c83ff018221bc13081530cf62a1c5488aab02aa03e45364a918262054c33d87691552055407c8a6a950f04c40a9867b154e055407c8a6890df04c40a9886f21c63fcc54e4a4da0321aba437ca4d04e204c40a9886f21a201ac1bb857f225a421c58d8af1163e02342008265075e415451d8a7890df293413881310182106420f841d15222a0c5438a3b04ca21ba526c0d301be2932437c08d07fe04c402e80b10d8e1cf43848769155621bc7f59043151d2a0e09881530cf619e45538a8316292a4609881530cf619e454d8a8315e12a1e09881530cf619e45548b17150740f40aa4a3b82e605dc5488feb155d1da602e808d0ed104c609880dd01be2cac541813101b628ea541c13101be034c06e8b2b221e2d3a52acb5f1efe2db2098ca8314aa04c48044a838262183a52aca8314aa07f45804a8394aa04c45954a7d8cf619e481d4a558262183c0989009026229541cc8131029219ec33b86130b6e16d42d1897f1f8a25f23b4c0b10d8e1cf43848a4083d702c419c86d88263054c09890e303d60ffc53e8a870ed2431455d8b55081a2a0a55dd0c502a6416451e4a8794fa0ffc204840f150719ec33b8b7716da43f428b4a7d87fe19ec33b8403080e10041c48a830a2e164c87e8b5a8dfb2df420e8b5e83d707ac0988b410df921be20f8b768dfb07ac5a782d703d62aec09846d9a2561b120f5c13104da054c33d86770db207ac0b7911f202a146c56d41eb83d62dac09881530cee09b418486d9029219ec33c8b49051e1fbc109877883d71b64098815303d61bf44378b5120aa2d2a437d0e302a619ec33b851b14791bf6044805d026207ac56a80b10d8a1d0438990e3029219ec33c886f0dfa2c1a437c13121c6164c53e46e185ae2c520f5c6d903d604c487190c3147a2d420f5c6d90262438c0a4808900ba19ec33c81eb149202c436287410e261bf45878b5516de2d3404a86e08dfb1b64098826d21c601a40a4814302a619ec33b86fd01e2)) (q (ReplayFast.packedGroup 6 0x1fe0468061026219e41388a250d9e100405886c70e7a1b7c0f781ad03660894508407b80f6438c1c48a3f0d8604c4502807f153e2a64102858115611b0e1c4807b0262281403480ef0e250e26361807b071204c450b80ed00d21c4a3eac17f0a6d1b0e361860f201201ea361c2d70d851c4e7fd8ae28dfb05ec06746c380f60e2487181310d022844361813121c628440788fe88dc306dc0f1461f880210345be43898712187c30746d9816e02ec28d46c3808e01341fd461f80f640241c4c61f00f60e240988a1701de01a43408ae30c16011c407807c8c3f187c03d90e314ed187e03d86e100f6438c814861f07121b640b782d721c629245908b1b081a1b0c82d8b148d8703bc33d867700c602c4361873f0e322324871806907160e3403e804d16211b6687189da8d8b1d0436286cf01610e2603d85930c121bf45a68389169e1b645a5871316a51bf603d86770c3e18242c990e3205219ec0b787e5162e2db437e8b5b16e209840318403072e1f523f2c07b0c120b5c3f247ed81de3fea3f2c59321c62ae458d90b3163e2c540718713872e018c19c870506fd1b261cb90488c3f01ec871902900d204c433d867915b6187c50b8b4d161e2b045a880ef081612ec3648b55149217243f687e516962dbc38987410d8a02c406a8ffb14851b265a8840b1582438c2c98b4f0db22d2c55a806303d5187e03d90e314ee01ec30f90e3221228f4340853b0cf619dc25d82d71642295455c461f80f6438c4ed90e314b228ec2c986c90dc2187a52cc261156e2c7458d84bb156928ee2048aa48dc3438c88490e301c62962364c0630dc1187e5358adb21c640a430491090c5e187c2b780b10d861cfc38c86810a76438c85684bb05ae19ec55c8b1f0a46445c2d489d889fb024c79a407b80f604c451d8a0480f701ec53484fd15f22c8c0988a17044607dc56e44fd94d201ec5a6860f15f21b2427e4a7b80ca012c03e46c9883e2b040988a1700ca40fc05b861314f229ea27ecac102ca022459180e100c209645a8840b01621b2439b872b0976178c340867b0cee2d3c29d852313be13f43258692950703a40d04a81a06a424253ec0930d0619e480f822094d301ec307868300f619e4534809304ee088411281b904a6009c00f8a81201609dc33c8093044a06e453e4a818262402c5094a7d826242045064a79808e16dc03e4a7785ae2c5a536c6c9016129a64ed8a3b90de2b8a51bc0471e9521be02380652015088e0258f4a80f719e403d80bd0192058c4378aa315522a6c046806104ca28ec51f8ab3044640e4110840d153228dc113804102a203645554a3b84fe2a2454d8131140a07ec5358a9890df01ec51d886f14d2189c0988a17016e030c3178ae3008e17942cc4a6b80963e1a534ca3b00f618245a98af90262285c05b80c303f640da533d0cb212129860ab89fe94ab1a3c29189de94771a04891807b0d0202dc06189db1ff60fe24edc13105ae2842437c62721a24252407c3c507e517961df807c82a703bc0a9407b80f6171e81c8ae282a7009c00f807882a343b404e407b8c5e189c03d8151147e203c56d415182a22a8c8798a3a82a343cc56d407b826219ec33b8151147e01ec0a982d7142e2d345aa85c9166a17942e3851b0fcb0ddc53389da8b8f106c2e345e581de2bea0a9c15121ad01ee0a88a3f0c66189c03d82c90cf619dc5878af115022c8414f90d706ee3f1c33d8677163a1794347890682a304c41388151140a019407790d1083a1f920a8c15321a201ac20e82710d021c24077815082a709c409886811422019407790d1083a054643780ce80f701ec0a88a3f0e12054c03d8151147e435c82a837714aa2d345338b550b92276e5a88ac10d0219ec33c853b169e148c4ed4a5585ae28fe57785388b8f171c16b8b4c8b8f1a0429d8ac30cf619e425d85c705ae2b045aa85230b92276a407d0550b41054603d813102a2054c502870982620b5c50b415380ce04b400e8fcc82a309c4033815302621c245028aab152e03bc07181510fcb2afc067470984e201ec03381310e12434482a87e5145603bc067801b026228ac03380788fcb41541bb8a930d02415429d827100ce04c433d82d7142e2d3c56080ef0a461fa4067470980f6054c0a882d70db11bf65b680e3158d1b665a780e315811b3e0988a0701c6289203dc06702a640a40988a11162e2a7457880610d9e2c8420686fd00f61b6433d86770d921cdc39590610262284458b8b21081a2a74587868f097613fc28e8f4c80f704c45088b1716421034578806100ce054c03d86d981621b6458d407b82622844590840d15e201840778b0f00ce1b1c364873d0e6e1c2439587e516060ce41bf838b00f6007409647e5881a1a3c25d912709fd1bf658b86cf164210345788061153a054c8148ab90dfa1f9433d86770a361b2439b872b1642103458e84bb15ad1f9605880e31635020e02680828dfb2dcc58746cf82622844077806704e21b3c37ac0cf005604b2367cb17163610045788061026228440a99029083e107436780b10db3036451f86d3808e402a367cb17162a0ce454e8b1d0976100481486d882a7054c130825f15f1054e5438b0e82a31074822841f07fe40a405886c30e7e1c640a8815315562a5c55784218a46109a0f6c4bb1689054e1ff841d208a02c4361873f0e32) (q (ReplayFast.packedGroup 6 0x1b7c0fb81fd03fe2fec50f8c5700a20ac45d04af986763dc2579c4570cda12c2577c63d0d152b562b48dc0958f11b409346d187fe1014201840718aa311c62c818b00d61b42562c72d0bd10fae2b486df03ee07f40ff8ad507d62b1c5628be71bd23824710804b056223221f5c1ff03fa07dc5778b311442287c5fd83eb18ae2bc602a82b095df34dc83f8ba095ab07f456a8ab7146e0faa576c02703b92bae275868a95cf387420384051c461a6470f4ae39ece079256ec0dd075a2aea56dc04b1e912b5e19a837e95ab21bc5f341bd83ba06f42ec4ad186760edc1ba4ac180a203a412480a48dcf1a6413e830a8da309f406745698dbe1b446fa86e7158230241048e91040615a2565c56b06e915a62b48e349593061c83b456980a239ec57f8afd1a3a0ac63a08a77021615a407e863b056219a41684ac386760dd2560c86f0dcd2ae615782cc8da31b7c55c8ca10456035c1a08c09041239ec7488321194200ec68e90f91b120b3416a829d0cda3a3c09c8a8b0da21aec04e43419662347219fc341067e18ea55fc1710d652ae655c8e7a9577101c2124ab98dbe2ade19080e9156b05f40d04ab38caa015453b90ee955f01247a44aab81ee432c0964aa785ae3b1a552c2d71547055c7074aa185ae32aa54fc0f702592a6e09a8a8a858f0e2c25942bf857e18b416346c79b821b1c743415580d205520a8c08702a12a6607290aa8ed310243b44a9781be440a54ac405222d2a4e0468aec952309945964a8f80c64212546c40b208529e631e8f5e8e8301547bd473f80ca29e22f2c06b0bc91cf60b38b568e77100c8204739810e41c228ac1310a291cde02a81dc8e6719ec7b146758c7a19d203bc05d00ed0276043809c8433022c10c437f80c60dfa1ecc08d07b10df6031837c8707018c1c1438180c60e020f7c06103dd049e02f81268247017c091412580be0492090c05f02410f5e04683d687bb02341ee46d38cee1b4a398c0672069005e39e80168d671cfc35947118e7e1cca37dc73f0e21178637d85e08e5f1bec39d47298df61ca2391c6fb0e451c0e37d87028e5b1cb439c472b8e5a1cba393c7370e551bfe39b87268dbb1cdc36e46a78e821a9a354c7410dfd178639885e0802f1aa400b46a78d4e005a545c0f500be409246ac06911a92a263298f98950f19dc7df4a8181263e4a53fc0931f2929de02a8f80847b024c11e456f8c7e15ba0fac06903e9175633c85d4844b024c112421d8126087210fc093043d0886049822094d3024c79946a18cee1a8234ec6770d391a6e33b869a8d3f19dc34f466f8c7a19ba22dc64108b5132e33d84ca8bb319e42ec44cd8cf61332267c67b099d132633d84c88267019c099408180ca0202052c08f014904b6033812c8aeb18fc2ba45718c7e15c22b9c63f0ae51186320846088bb190422e44598c82116222fc64108bd175e33c85d68ba719e42e9407d80ca01f2338c63d0ce119ce31e8672829f02440a7414d81220532268c67b09a101fe1e9807e94cf04c483a4a618ca63e7a52fc3431ec929660258f3e94ab01347a34a31826228c2515c131145528a60988a28944b04c45124a218262288250ec131143928660988a18942704c45094a1182622842506c1311419282e0988a0a940f04c45034a038262280a500c131140127fe09889fe940b04c45024a178262285a517c131145d1c5e033871694a72f9c527c1571711290e3738df4947f154c01b4a3d83fa2f4251dc2df049528560ab8dfe8257019c0bd812a93b7055c6524991877e376c2018dd6919333ec0ab8c7e8dcf055c65046df8dbe1b9c7438eb51b9e2324707886f02ae32aa464c1f70446394a38bc0471f991b9e37387171b8d1bbe0bf81a08dcf21bc46486e71b8a32940fb8e3f0446055c6fe46e78366022c12d899105ae325c6d980d704560c4410c86e70e821bbc143499185ae07dc7a5804b1b7923260328dc11942055c6fa89911a3922e638c84268fcb05fc29981a28dbf1b7c3f248b583fa3052407c45502251f967438eb503fa30ca36fc6df1b822f440fe8dc68dbf1b1c36f871785ae3a72389c53302fe146237ccf730a311b7e0fe86d585ae3052369c5f10d411b1e16b8e6e8b8f1cb437c45398d120cb21f5ceaf03db07f4612407f80f618cc313807f1fd60faa03fc07b0cee01fc1828acb00fe07b403d90bf0d86011c7ef8fdd00fa1b1c31786270b3217942d041ed83da01ec137867700fe0c3480a8a670a7107b603d807f217e1b0c0f680471fbe3f7403e85c70d8f1a0486883b907e5171e52f8a5283db01ec03f90bf154201fc340807b202a07b485f826f0cee0c340c3818b060a0b8c586853b051e171c52786d48b8f19ec33b8213117222d427a88ae83db01ec1378677061a062c85f81ec80ff171c03d807f0d8e4054077901115011b1e03d90110da51b1637d87168b8f1b0c03fc5c700f609bc33b831f061202dc0618713053a01fc03d826f0cee0c7c184818b016e4054885905f016202340988a0d14562844205825f03660a5411382190d8a1b9a29cc131140e298429c407f8b8e01ec1378677063e0c2405b90152216417c05e807f052a030c7fd868314d6094203fc131141a284412f85c900fe28c203dc07b00f301e4098909b140101e67c2806500f202dc7f946c3826228521c4c525084502c602f806114fd) (ReplayFast.packedGroup 6 0x39ec0f68dc1065603c455a86c785ae3a1a35fc4e907e50ac635f86c70562305406f8ea485631b1c35f81ed14a637f406a82b11949294e36386bf146e329406c8ea48d8f1afc36380df1bb61afc36381ed14a6037c06d8b151c39294e35f86c701be294a52ec3290d15294e16b8ef28d8f1afc0f686c717a20ac464b80d91bb51b1e35f80d103da2a8452986c714ba2e2406a8be716123092363c2b1184a034418f8ab50d8d294e5298ba116022c5458d4b25964a03540718cb0964b326406c8e1c963732a406a8e08962b05f419180d103412c0683f88c894a721bc5d0473185621b1e5f380e318a51afe36381ed0d7e1cc45298b011d3d2c362fe869a960309bc6e2831f03f238fc86a8ca5063e055c6fe80f11569294e35f8e9f0d7e3714363873103da07e471f9007194a34940ab8a531bfa0cac16a8a77059a19541644a5382ae37f40788a5295ab013c7be4737877a01f2398c6bf03da3054374ca5d1a491afe363806103da022c0d9825f0da21cc413786bf0dd2325c01d81f9040236f46f08dc9063e1cdc6d98ddb160201dc3578b110c1235946f18167149d1cde64b803b01e20a541138b010432413c03b46e98d7e09bc0fc8dbd1b920c7c86a46bf84de04c435f816302ca05c40fc86e9167639347048edf01e20c8c14a82430d1614c40d346e98d7e1ba45888afe8dd30c7c35f816502da07e439b816304de03c414a822720f606cc12f82190dd241e458d4737961a0c7c13790d51afe2b546f446bf84be06cc030873704021afc6548ee1164a03c458a4b2584de022c59290b50dd60864113829506462c52592c6091dba101c77146bf8d7e02dc5948b2502ae2c9a594c31f04de022c85a904b0e5a40c4588830306120a743468a8b0bd236a43048daa964f03c47108e1d080e182471146bf863e09bc0458295044e086482b86eb21d21afc39c8b25996a18246588407196d2c8e20286b29643019c0c380ce8e6f09bc0fc8737063e2c368038e4c8e6f03ac12f81b30116018410090d5052a39841138609043239745868e628e631b4439886c70e6e373a580cddb07160eb41cc83a51bba375c6e8833b00b215ac1ba845307f11cde0fc8dbd19ca015412f81b3220a359414f8b010432089c39b8b1f8062042a580c25f03662c0258ec3250d152ace1d6807715471adc39184288e631b4436381f903da1cc416b8e531d8e32ac551832b1a7e0b5455982cc963708046d48d95191e00ec16a80770cda36941d68da294a705ec57d473185ae401c72946d18d8e07b439886d117a229746724717880a376a368c6d101de03ac0788a528da31c5c3688bbf20fa3092586d057080e43a2368cc250da22e24584815717cd2c2618f8ab48da30c7c0b6826f04be06cc04580610da22c1e58390e8960b2c1414a46d1811e1b4462947178e2e2c345844b178a8e15b258ac1571c112c2604b8b08961b41fc5988d368e2f1c5c5864b11830e09bc18f82af06052c3e2f885d6961b21bc584caaf11912bfe0b2816d1ae11c5e57f871719523d2c00e8ff895ff05f4137907f1b2a097c0d9806102da2bfc6544b07852a415c582c22704312bfe032808b011e4144067822707fe4222398c1ed0e6203bc07580f114a62f42398c6c703da2a846e78bd115fe35943988ce495ff0a7c1588c9715fe097c0d9822d04322c06374908303dd2bfe5358dbc954b0cac6e44aa195422a9457e82d7166234fa550c1ed15fa0ac455046fd80ce1bf257ec2d718652bc60b781651c1d2ade06481a08d8f07b46e08ab719421b1c0ab8df515a303c45214ab783da03ac1a08c0900ba37040448e6f200e38d40d882071d222adc6fa816501b6347402780a5044e18247498e8d04c6101c8444ab783da39ec73780eb1b822bfc57e832b05ae3a1c137817d052a069c1238f2e949f101c3594a4386462ad251ec2470d150d066e08a3d0682290a51ec2b103d915a60c58568942b15342ec4991866a0df23f6c5f3019d0ac603287ec83db0ac475782b103da3a7a45ac33f06e915a613e8f5887d7151c2ec41ed856237240f6815707d507b61588ca90ad20ac443781ec8dbf0cec1e2c41b1ee10ac636f82b1078a39cc6e38ca7142a41fc60e8d2d164e2ca40fc82011c922bc476043c585621b7c2b4806104b222d407083c51b8a325c04581b30456086482b8ce521f235940b390e9147a339402481ff1faa26446f043c583fa0f124edc72308550f164ed83c502ae2e245278157026e31fc659804903fe3f541e38cb4878b0f140ab8a4f991e43e463f43c580c209640d981f703fe0f1452781570072059465a8c9d19623f547c183bf19663db465743c582ca02240708157171232d464e804b19622adc6478ff91faa03cc1e24ab79962012c0b2808901ea3f541e2c3c5077e32b480e8cae916b15a436f88b51b6641fc51e48b58ad21b7c1f58dfd20fe22d22b4cdc10ad239ba158c6df10de28841588e731b8e3a7460e8ab71bfe2c045688ebc960304d469690f91b252b4606d81650112097c0d9806103f208047248ec100a22b44580803f1d6e15ac0ef81e3044e00d410c905721d20ffc2018ebb16070edc7b84b0180ee1abc3598403080e3aec2bf8ec295a32c9c1d28399075a3adc75d8ebf0ad62b442c1844d1ece078a158c86f056222d47374ad582fa41ea50fc2490d150ac656a886f1442))))) (q (q (q (ReplayFast.packedGroup 6 0x322c1168d5f1b75322e6458c91053e32525b3c63f0d151d363a682d08fdf1f9c10987ee90230254048850509991fbe05f80bd012a02443f784cd0a0a0c344088d7e8fcf024c66d87e702ae33c23f3c08f012631ca3c2ce3d1af20a7c7164773886211123a6c7730f8600ac00d810b017e00b40fa8da30e9a1e143f347c3812a02442718da68f0b1d34015801b021602fc01681f501663d246d180bd011e024c04887c3023a1e140d18cf703261f5a3c2c74d0ee600ac00d810b16ce36a23a6c7730056006c08580b31e92368c047809301221d343e1878509b213743c78b670f251e166608785032604d43c984a517491e160ae8141029201d43c78785094e2d5a660c477026e2d5c0ae81490f1d1dce3b9874d0f12137c6d5878c8f8733046d98321198d1dce3e184df0ee51f0e015801b0216368c04980910eb21f0c694c64f023a33041524cf799de2e4465d829f03fa33dc18f8cf28ee700ac00d810b017e00b40fa8da30ee634a26d9ccb918d2055c65d4da99b4602fc01681f51a531f9c04980911a52330408e829f0fa2052466c4cc199820b5c65c4d2985b605243e88d198c9e3e8a3f3c0910ebe052465c8cd9053e0b6a3b9c02b0036042c05f802d03ea02cc7a48da3017a025404884e5099a133c276842d1b66141418687e70ee60bc468c8d7f173607f41958d288fcf36a43f382f1198e2e6c09c84449b6736cc5bb844509221d726d9c7631b521f5a6d5c42f08fe11126d4c64f023a11fc23a4da7886a133a6d2c01b005a07726afcdb5053e357a6d1c0bd005604ca6cec5770c75365610982dc99b7024c0488cda90231e5c17888109b271fdc178878e9b23023c04990d29b1302540498b0e9aff023c0488d6599c234966928cf69a7f00ec03b90cd0e7134de2f8860e9a5b136433f4d2582ae31e267dd12520020482666c21305b132de0e281c70c7532d62998518996703c41958294996303d46044caf811a102c3594cad84123a0a655c0f1195305f40674ca781e205fc0674ca584d608dc650c1b9043930760be8c1c993b05f41378323060532662a185648e631cc41be4c97990604e46344c8f89760f5a62cc5c907b130761378302982b03d46354c0980be40b25fdc0590ad6078a5f3c059006d2e262a78b818cb618ea114c257036208a410c4b7f88220dfa5bec167206604925bdc18304ea0c0a5bbc42f08f211125b9c4e70d152dc62738458822703e40a6410f822600740874b6f86c211825b6c4351f792dae21a8458847b09dc11e4b67894a2d5a5afc4f116b713542944b5789c610d422d4b53886a117a5a8c6790d152d3e2de856c969b10d41b6845e96970db42b94b4989da132a5a2c5470ba52d061b3856c967b152c01b4b3b8d22178c3054b398c8a199259ac27506112cbe21a84c895c30a245704b2d8bfe033a595c47d0cc92ca62a3856e964f022404582dc964b0a3c3074b1b8be21a7258ac1b9043d2c1e0e88234960b023c07480ce95ff00740ee4afd8d120fca579c4e5099d2bc619d83b51ee12b9e88c833d03552ad602a81e2954f05e40a74aa580be11b45468f6b024d2a8631f81e2949b15342e94a43807e0e4c1bf8731949a01da0a7c4c5029d1c5e07786e9809a3cf2368c173053e0482363c0f90bd305e40a6434181b2010c04e42b1829a3fc408384c883db012c1e3807c80e307b415880711cde1ba460a83411bfa04ec09a8e9f1a4a3a9c6c890f91d4209946e281650112018475280f722023aa406d84050a461b34391842307160e941d78ea315e63aaa1a0ce9f0dd230541958d2504023aac87a82d51b2219b409c8ea680e30ac41a080710d8e0d040f6873116490d061a082b10da21c5c2f48db31bb6372467281351aca43e46e7816901ee44046ef825f00c2022c58245e98e2e1b441a082b10bd207b251fc555147d1bae25b85128bd3097c0d9806101162a8413785e9016e058c0c3818b148604d46ca8ab50dd5290e137808b154a3824375d0b5063e1baa2f4caa1148617a454f825f00c2022c57f8aa7026a368c55a8afd1b4d2a9e1378e09063e080471083090606182452945e99486441c550826f04be01840458aff154e42d43968ae7026a365418f83090d1a1a642f48daa95cf097c0458061216a1cb41378e09063e0c2434686990bd2388a553c26f154e04d46ca8b15063e1a641844aa784de2b9c704831f06112a86521825f00c2022c5788aa71542062416b8ef31c1e3bd4582c40515fb148c359871900ea10a255cc0fb01fa16262c4858f0c752a9e54f8aa185ae383c09a8d9c94872a8469b8a4315722bf2552ce1d080a387a550cd37063e2bf2521cccd026a33ea38bc34103da290c5528b0101e203240be817b02fe373c6b28ddf0e2e097c0d98061011605cc5834a4383da0d040788a43154e03c412f81b300c2022c58080c902c605fc16b8ef315423bd2375c6eb16092c566d184071b552a9e1958aa69613013c08984eb0c822972580c0f103412bf616b8d3e956b368c2028da694a7196434d46c783da03c43638b3117a2294c0d0832315f91b1e0f68d37156a1b1c5e84ab5865603c43638a5303412a862028b0694a705f457e46c781e2020451b8a6b065606840d280c902fe0a5412886890a6e12a416a4341856237041a08c0914a637d409a8e7b1a3a362487c86c6868f0d1c1a2863a94a7) (ReplayFast.packedGroup 6 0x1940138d7903c62ea40fc8d109b0b19541658670976729841768bb31b0636141cc8065072e0e34622866b005200646bc837508ae2ea26c2c06b00d2019403a8c07189e07ec0ff8bf9155a306a6bbc06b00ca35dc78c83af1899360e17680650ce2376c6e88d7787320e5c6324bb38f06019c0328dc900d2360c6c38d8d176608241038d85155a35da6c1c06700ca006401386531af21ee40f181d51b0608045d84e018b821d4a6ffc06b00ca31841cc8f169b3f01ac03383991b3e04d470c4dfd8b760dd2521c335148537d606380c30a3137be373859e9bd336045ff81351bd5378e0348067197e01a40328139172937866f08de30fa6126c3d74de3890a12243da4de18ec21d4c240875a9bb7031c0618dda9bbf030c05a8065032e06a45f642ed85da29826eec6531f35376e32885189b1730a409b8bb685db031c06182ed0a32362a6decb9919ea04d4662412783de400c0934db3804a00640884daf8cf63e926c5cdb31bb619b401280191aba362c0858dd69b1701a40338dbd1b5e362a6edcdb300ce35746ed8d99026a38326edc065185536f609a8dbc9baf01945d34daf80ce36ba690c0c3018e14640128019022201946908ba69b5f08046d74d5d818602d40d14d219a42009400c811104023572690c069004a00640888d209b6736cc17680c3018e14643368ee69ba301ac76d4db385da031c06187711b6637443a585191bae0b8c7d54dd785e23b326e8c6550ce136ce00c80270cd636ca3c0c791032e1e026e7c7b50ea6065c3cf4dcd826a333a6e3c7d3032e1e92176c2ed0cda371a6e4c11d0f5d371e3288019004e36ce6d98dc59af2078a6e1c1950ec12f765ed81ff17b9370610082091bdd36f603480651bf22fb41008e2a9b7708dc14a477d839e07543be4db580d201946818cef04022e42698cd31172e080468a4aad8032009c55682cc9b6701a40328db31b6a36e671b820117f936d6034806503f6081c6054db380d2019462f8e9703f2399a176c65105d936c60fe81f91c85364e03580690bee167a6c7c1f918bd35e603580691ae315142ce4d6b8032009c0f14d63878e0202663cf49003e07d2660c6b50e160e641be800700ed32d631a86390391328e0c0812c8fbb0cd41c7837c808f011c3ee4c93809a3fba646ce0103fa37ea645c0cb017606a2543c27922392a1632c869c8387070c0fa4a1582da03d40934811869618ea403c25f03dd1fbe0b981268fbb039c03e47d784321bb439785e68fa333042f3479395ce3d523c7c12d05911bd603386f48f1317dc3c2c6570d351de60248fd48acb0d3c22386190ac91dde2a1855e8eeb185c222475f8cb20be434f474d8c8a198211ec54707d608f42e947458a8a2d3a339c09501262852295ce6d1cf6172474244f399e201c21fac65305db16d4338421189be36aa038c7db00e106f604a808f09d60fe2038c2ed00e21dfc0de8da3017e02f404a808f0036024c016809107f213943f881491b2a20341f58d891012078418681f503a2322c3c2420f8cae2a1a086c2f1199902660e8856680e301c404c874d021a1f0c107410d80e202643a6810d041f030405e80910fa2144c3ba410d8e9a0fd2038c095012213b403884e5099901c604c874d021a1f443c480950122024c03884bb017a02cc04887d71af21d72086c7d10eee024c04882130292370a04dc6530ce102663a680c1017e02f4048852b0a260264328830d0136373476681491b25026e04d87e909ea1fda04dc4ef09f6201a04cc0c1017a14ac28981bd0e9a368c059802f012219cc08684a71ee2068c3c7875f023a358c0b88095011e02140498149028e1de43a287e909e6064c6b58c8d1ae235bc10782110132026c19c90168ebf1d7c27787628f1f02446e6878f02921d7a3c7c11d1b311dd60a48dcc821b1d342958775021a19c404a808f005e006c2dd878d86ea0fda3c4c0bf0ef700b40fa4775818202f428980910ef61de40a484ef1b9914ae3a687c307eb14ac338867309ca0fd2086c6710056006c01685bf03c204340e78d0887eb0254047877507820fd23bac095011e00bc00d85bb06ea0fea3a4c5c10ce114ae06080bd012a024431586510a3213420dec1bd0f2614ac3c787c30f12136c5bb878c8a5705242958792837b0bb43cd87750e9a1d240a481bd0ee91d263a680c1017a0254015801b012602443c787c309c2204426684cf0c5618d43398cb5021a17643f742ed85da1d243c987db89d22a120dec095011e006c04980911b86324c109822d0f2e06f46dc47498e9a1d2417687db0f861f7466387e88fbb023c049809109b205246e18c93045e19fa3edca850e920bb42748649012a024c3e284e50fd210c40a48d950ffa17642a0861a85db369c17687890f861e3c0a4852ba18e1e32176cda30e9a1d2426e82ed05df177c33f42ed8c92025404780850126024479b866509060bb43ee83eb0fb50bb626e8213199a370c6c78ca31d3e0bbc176809902ae32c4200840b0a5536a62f7860c9b4f13746c8c48f1a53111430b86648e93368c3ba87491a5135fe27088108e931dd43a68da30f861de404887490292358c08e87769af3068c0c98db09a531d24015801b012602440888d290eed357e0478093049d33de251845899e30b7c6c84cdb89c21a2a663c4e71509330639690b4992b33b40ab8c6e9917)) (q (ReplayFast.packedGroup 6 0x2e4457d8b9697430b1c1cc839700ca35341508067171a11b42078ccb00ca2ea43a18067171a05d402d8d2b1722038c2138719195e1acc5d0808707de2e0a695c477031e05043ad4ccb9a9a00a400c838b06ea114c6d982c700ca0e6450082a1018602d428e8523172235dc0d442c7854201ac1638d4b199614742918d5d19f1332e0358065173e0ebc6a88d2b00ce332c0ba840501be016c6a487469a5701a40358d1b04b2099c69586091aa535260358087011a31f41f78d48858f0b1c6a64de1973234d41cc8d389b6735346d982c71a7136ce6d980651a9a0e641638b989b67353403582c71a6935ae32386649a9b360c0358d6b1b6635341d68d4a9b670e741cc8d549ad701ac0328d6b173d353e1cc8ee4974f0eb476b4acd8ca219ba45cc67b0a35066e09b816703351dce01480190c8218fc1ba47478d6622e230dcacd142101fe03f8a2088d7135c3b942a19b060a82163c4571b650a8630d82a100d601945cf82c708d5186e150806b00ca2e7c6a583af075a01940358b9f00ce332c6a78d4d0a6633e409a8d511a6a19b46f743b199c633e40ab8c7c85430a841cc839f1aae0a841c9839907623512235c0750ec10ec67048df51a1d0a860328ba7058e0e2c15082ed1bc212cc5d242a180ca01a45ca8067171a2e6402d8dff1722059c7068ba5174637143a38403072e038c33682a108d611c430d874307622eae043808d17060fbc5d0474380ca01a45ca826704b22eac3048b968763059c53690b50dba1b8c1d8461b80ca01a40da8b948763059c0f7829d023a0b4c187819a836b06d430d42a180ca01a45ca8067171a016c3a187df05420ec4132829f209641bc823801307050ec603283b117550a86133904b208e0e0c009906f05421982706c13708ce1d6a6ffc5331ad72e941ca8ba287632e6c7e286990fc50b1e032851d07620bb46b58d83058e2e926e4c70b208e3da4825800b024535ae28e8dfe97c30e4461f4acb8a86176c2b04aad8a8a15ba2cfc68b064a0b521d8cbe10b3e0e741c983b115962ab403480271e0e35ac2b58ab49ad739940fc8e948b3f0bb46e48aad1ad50ec65658aad05da0ec470e8e0d1b92167a706c39d1c1a3c8270ec3b107160bb47eb8e1d1c3f0e4c7854e1d80d63c521d8c38b05da0ec41cf84b30b3f031c061806b0b3e3c5a6b5c06b1e212b2e5568acb1ad6383e1cf8d569c1b031c061859e9ad72b2c03580691a3608046a8459f9b2614622cdc59f0c52166a565caad159601ac6a54acb955a0e4c6a28acb06da38246b58d0e9c1301a40fc8d1e95970e2c1c98d4500d2347c56581f91a1d37fe1768dc89bfb0e4c7694acb805200645654df58ad635aa6cfc4c707f12ab606180b503462ab41d783ad07160bb42598d9f1bdf199c3b64ddf8c8a1a426edc3e70ba5373e1238294955b0bb45568dc9893212043ef4aad80d62ab40328be11895318e19081a8955b0bb45568065072e0e641ca82c718c5364e32b8d928d971b2c1eb4da185ce3ed2556c38d07320e541c580651b422ab46204dc786720f5a658c16d196136860148019071636842d783749b430e5406380c317c237fc2898b571b07009400c810a9aef190434580c3016a01940128019064e0b7c052814d1a432e445c18157171d2f861c58aad85da12ca3d2c0c3016a06a46c642ed8b6a0bb23c0cd7918451d1e035806517520e5c5cf42ed81861d1c05a8aad0352298403482ed0f021e9409a8be1094e1e7c18b827f041232325f0c7a5155a1e0409a80c30e8e02d40d48025003204446da4bc589b614a23d2c78105da030c3a380b50352298403480670f4a35d41008d688f4b01a403380250032373c253811119aa080465f478185da030c3a380b5035229840338065004a00643c08baf1b9e129c0888b8c8f03030c3a380b5155a06a4035806900ca1e0414e811d0f4a1f4c6e38ddf17b6376c14f8def17c11e060618747016a06a406380650f022fb46ed8d930a311e061768747155a29846e78781094e19546c98d2085db030c3a380b5155a06a417680c700d601a40338d771bb614646d08d831b8e2f1408e87810b3a167c31b869905912f16035806700ca2f141cb8bbc9b4301ac03383af0732368409a8e1a9b0701ac0328bef072e2f92556cd8305da2ab46bb8ddb1b25360e1768aad1bea35da5d9c6510ce12ab6530847700d6019455687608e8f298423b806b00ca2ecc6c1866d0ec21d1c556c753094e0f343ad8757069a10bc26d84428e8f360c5d982cb14c219b4176863d00d601a403280250032184c3058325155a0a3c86887470d16073c275811117260ebc6884d83976629846e484a70ea616d46c14dc99b92026a6e8c03f00ee0d4c35486b08133177c04c433185be0a3c1984dc99b922ecc17685c100d600a400c875307320e942dd83751da137262dc8bb30ea6019401480191b9237f46104dc985da01ac032838d184537160358dc507320e946a14dc580d601945cf838d1739363603380651b792ece2da8bb29af30e641d28ed09767298401280191b0a2ecc253809b0cd604446c68dc51b9208246bc4dc980d2019c65f8069026a36d41958d149b8b01a40328025003204445ca4d8d9b0a29845d984a7013619ac6c68d7903f6009400c811100ca009c6e28b929b1b08046bcc025003204446bc80691a4535e601280190222) (q (ReplayFast.packedGroup 6 0x65c18b50ad89da1e225c0c63f0a8a2e02855c9af093225a284fc9af093a217284dd09b125542761428312a137126448d4ffb80b61d4a753cffb1d4e422c42d8d6313393fee84e8ffb213542764cb89ad090e258284dc98508f6272a84ac12d057d424620b8518a117127424184991089421e843848b093e25b2843c847090e2182842c26b043d4206315844d0cdd41fe2ce859920f710747b8507589ea3ee2839c6450c92245a4e4c9c9091621da838c19302b93ade26e8eb6a0cb139c25285369ecb13c47b2484183262102830c65b20bf154431d505989f613c44e5505789ba13644ee505580ea0502828c6350c564142829c6450c8e2712828c1f10b41413e1b68f938a8a3e4a824c0970355411652f859aa087138c21a904180b2015422f503f89b213744d0503d8bc6423281dc2eb06251dde2ed8776a07313ec4e350378bc63f5a81ac47d1399230626f88c0a067446420c860aa05f13a429b502d88da3212749c0ef1d2540a60fb8c708d2313d43485025896214da80fccab0c1d40762568a60a023184c13f8316a01b16ac4b04b3d8aea15bc1b88b3ca017168c3094fdf8bc63f7a804d0e50c25400632d82c49fff1954256866e9ff711f4249896c9ff303c455b82949fe7137c7db4fef8b6a182a7f6c6510d353fa62548f9a9fc7178c3074fe18b463f7e13f86109faf16dc3054fd388ee2982408c34910213f362dd860a918336444604fcb84fe184a7dfc63f1ee93ede2ed867e9f4b15142d7856e9f3f196434f4ee38b6a3b8a7a3cf4713d93e561e4804d079d3e4e2d7856c9f0b07545654f7d832a064443a4f7b8472183a7b6cf6d1302127c43a4f6d893212744244f6b847e0ff27b2c4f5137d3d8e16f8aee9ebf03e40854f5d80b61eea3cfc05b0f3d3d661b0810b08bd3d363238e9e9e8f11e44e74f3f8c9a0bac3494f3d806600840884f3795c2183a799c41904ee3cca79ac6570b413cce11280352231260e247849313053c861b187449deb06047f64ef38b62151477142a18b620a82773c66d17bd3b8e32985969dc313c427a89948e8f148c3a34edf81ca1a9276ec5db12953b6e01081e29da310643074ecd8b7615ba763c5c10c253b0e1b881db0ae53b062de836307993afe0bc80ce96fb017c5be4ebd891a123c4c54ebb832620ea75bc19502b93ad60df827304493aae05c80b7044a00c40a64ea98ca21a7a753c48d091e11e44b94ea58b5e184a751c48310a13a8632b869e834f05e40d34e9f8906199274ec4d9097d388e06f8e229983037c6604dc181da0202646cdc119192a960ba8aa49d2b10442f34a99880e2a623b4c0df0ed10ece02083b2975701845d54e9384da331a3e7c39f0f9d3a462088380995709bc6554a9581c62a52549c40d15252a3e1318a8e951b018c5464cf789ce33da70ec0591c3937be2008dee9b6706146d94ca3830a347a64cc5db19312a1e0c38a8696ef03fc65146e783161b9a554c4db16ed1cfe073873e953b03bc2f2473981a61ce2399c1310e6511be04486790cf602345548f7f01162a74871846f21ad00a6061806500d6287433d80c70cee00a428d8a2a829f06140a74a6984e629a2747c41f04ee033a746c41b15e13a1e25185369ce716c4338866f0b32165c13c82ad08362bc42b88e6f836e07d2732c2f91509398e018801d03c5373e13680eb1b9d398632d82c51cbb18dc2ce4e538c720b12726d00100ed145e20f818b0d32145a403c1b3100d38fe273845a9c7b0e645f04e378cb615142cb4e23875a0e22710c0491e89387611b856b03c306e40f04e0f89c2383621a84ca9c1306140894dff81b2101c0a84df589b23eda6f7c33707ad2a060df8a809b8b05ec5414045808a0e8c2ae835294a70c2452983029b67105c26385168aa7154c1f285d29aef014c0524d6388fe121424589ac9abb0cd420180430682054435e811b208e0df26accf750341354e0778d629a9b02047ea80bb1a9300847b84d4389d6117a695c31f0c25347e2638fc8974317ac18f8ba099f310fc31d4ccf89ba14b2665c4e90a7d33263158639059132be0ba8c0f88da048a5f0cbe1074a0ea478a4be19df60ebc7804aed80322bb25d5c08b03661a9a5d0c68d06152bee27481a2947b030c05a81a08ee718d422f40c586da0a8202dc0c500b6360c3b9474384b21d0a3e7c39717c11dce0328dc5174500a627680c70186019c0328029004a19ec501911b1f9611b428a87ce8e87097c60742c7821633e2062c2c7074a03140358d831a950ece118809c858f031402d806b1b06350a150c5450ad9031603a82a100b60e4c062846d0eb503160338d831991016e6a6802500323f4c163874300b6383c57d405b9a9a1d0c1a684770b460ecc6d982a1058e1d0c51e838b0ee6103c2748bab02ea016c5d08d2e80b7019450080c5163a320401d80d300b52eae0338cce947b1d0c0328a0105420b1c2078db307161dcc6a6806900ce2bec1cf8d57199e347c0ba8bab19020fc406281fd1a5d031606280b5163a28f414a4bab80ca28041c587730076034c5d08d2f17562c7402dc0691a3e031405a805b052a18241138d5904ce05425d5c4531eb92e8603481fd1a3d2bee0328ba28e870a84163840f1b6635341c5806507320e5c5d48ba106da1d0c28e8f5c8e8701945d5874300ce2e340ba80c3016a016c3a380e301ca) (ReplayFast.packedGroup 6 0x204e06180b5059620023dfc29d05a11eee3b0876d0f760bb23b8cd83018e030c28c876100d6019c3b887bf1026360c06180b500ce01943ad81a319a1204e65d87711b06031c06185190e8a204c3ef805b1f361eba409c76100d6019c3dfc4f51ea51dc63a287e30ec21dc424287bf1ad6204a3dfc05b1f361efa6b7c46508c614846b74cbb99761d8288ac4850ed9366e07283169b27016c3d74d8d89ca132a6bec149218d2ede30483cc8e8b1d843a28bb71977120c24e875a976f190c3324801834636323fcc05b0f211eee3b884f50eb51d1632987448f231ebc27a87be8e8b031c061806900ce1f7c3fc87451b0e1e4428c86590f3204743b647458ff21db402d87bb0fbe1d8403380650032009c2428801176e365c10081f91b3635f41e0874503c520063ef811d0cb61e623fcc65b05a11f4e3b68761018602d403380250032042c0d1819319751e7640984f50fbd1e2e3c584f50f391ed626f844a8f2301ac0348e7908da3a023b0c0c3016a01a4033802500321fe440082ed00b61ed42e087d30f22361432a8f990ec206a40888db5222a32fe6c98cbea22b01ac032846d026a2e7a6c9c06700ca364c66a47918ff2200402d87b515121fe4400805b0f6a1f4c3c88761023a1704034806700ca009400c811119aa32fc6c9c2011719201614786128ff301ac032805b100a1ed42d38ec10ff1201602d87b50b6e364c7e28804a21301ac03480670cb6463c31b82c8a19f1514035806922991dce3b98572a07f0d9c3a24f3389d24452739c5db219d372627591089abb137c81f43b38b9e3cca06bc0d707652dae2718b6a9983017c6ae46f180be1bc2481c05f1b9123b63298e728e7b0e9401f80768e6304d466083991ed21cf400980050e611e563ca91a9120646ec47684e70a7623e427691bf89b210cc8da51bb8f2a46a448191bb11f146a627091a8a37746ec41651bd89d214ea8ddc4d71b55153e2a78f70a373194434d827d1d5146de024807ca223195c88851b5829212fa80fc5a321dd1e5e285853a8f2b083c3c485090f2e1e5434c901ea36713a4596c6770d1517f62fe8b2ca36317f406750bd84de42f25b9c67716e546be2848b0ca35b09c465351ab85fa0bec06751a98a0a14ea7d9c1951f65260e4c18965093226aa8d3c4f11f5546962ea8a690b410fee047809507f5468e0488095099d46862fd8610a33f18ac3168108a33b15241af856ca33745bc2675199a02a01ea8cbc6370c520b0a8cac48b093e1ec28c9c5910c7546460c58308a31f196c2ce518d8a9607642b7518b8bde46262fd8224923324644ad518789ea149a8c2c2e70d2545e62fa91790c1d44de89b847d092624722e5c2130b95079e50981e713fd460e28d853aa3030d7c21b845ea2ff17bc2ea516f812a45ba30dca1300f6186c505452d89b614b28bec0b3017e0a528bdc519099945ce0669172a2f309ac13885d4a2ef151c7d285ef194a17528bac04d1fa944f62a3856f227a01642b64da98b5e36a2807c0c9201d45ce05d829483cf3ff40f3822b142108ce1098232a2e3060c7e44aff80622bfa8b7c33d006d334667f8ba5026a33428b6c12322d7002c3595169851e094a8b3c2750449186e33c8ff50c3508662e48218a2cb446c03d5163a0b2270c27a89dc996311b4658491985ca24628aac2e706292d162a38b450bb206e48aa516187c60fca895c65b1dc218ea46bc2e711ad422e79588e2983330648955087a116421a8afc2e712614576162915b820618ea8abc0b9016e0c228aac5d90bea087289ec5470bb243ac2b74ee1852e3b8260cd13d18313b8614c803691af0bc446b49a19dc2268289ec20303ee3012899d13322793ac66168eb103fa3a0a855d15722aa42aa8acc6390581426e84d8925126212344a7509ba136124c247891ea2af264c4dd848d13e94556249848f130d26864cb84fb13414346868886b09f621828a9c8731b6313bc4344c199ce236c460c515180ae04428a7c0fb01fa18ea8a6c5b10ca616728a5c17d061145268a08e71040230628a3c2e705b1451621e84caa12b0b5484a514385ca0c4a8a0c1ff0412301289fc873092a25fa89ed13d126144ce899847d2266125c41a5139a27211f424b8864a26724a42458832a26344cc898849508fe25ca88ed11d1ea944f649e847f107d44ee249849f10a144e64cd848b10b12286450849308fa2262450c8a1090e225a89bc91b090e24a289ac43109ae12fa899c99d10b612244b35131909a11ec433512f879e3e547a44e6996620f2a72fc2d5057d39067208e5f0b9239a2896c419159d44ae5f98e3103fa390a894c65b0b31449e1668670a24742ec2135121875e282288fc6551fd1447620b8ae6a22f194c7f45115895214fa888c5ff0d39443e28486a0a21b271c2458874a217120c24e8862a2130d841f95105891621ea881c35b08bd43fe1a68c98a1fb09fc11950f98bbe176c46350f389e221c2878c0e5084943be2fb860aa1cb17dc7eb50e38bbe176c45450df892e11f443050d98c9613ec34a50d7895a2b32567c095159d43561668bb2a1a7129c33750d189e213d442f50cf8a86172a866c4170a25204620c88112231432e0278110a19309ec0e150c58b7e2b32739c5451ce52cee32584f51675430e84884cea17f02ec28c50b9892e34a2595c647165542ce276869ea163)))) (q (q (ReplayFast.packedGroup 6 0x474a8ebc815018202f44018519189a13d43f051d5899a334c3f851d383f6078c5fc4b6f894e2dba8e8d0070c25473e2d38fc49ef717c47bd82ec853700d4019829a8ee713ac1b68772a0bf19dc32b905e998700cc21d8af3198613228e6c4dd1255472e33e8f598b4e3d628e4c4dd09b225028e3c3df0a0613221f5c093012a0faa8e2c54b03b22d2a8e0ca2d23822de28e1c63d0c8212c28e0c39916c946ee1cc8b609ea3131c7a851b58d0a0ff28d6c403084946a60ea81cf117545760e7863f0c8245728bfd0190e4945760ea88a68c2b177c30a515981be1cf28a9c6490cc53af64c08ebd12c52b0e31f864115853d6e0658f5aa29b38043055115892e218a868d0d122a621ea884c4df0cfd07460e88acaa18b0d242619118a1670b04162818722ba04b27e8c4770ccd38265798e09099118560eb86149f7718042cb4fa18b6a43ba7acc1d50c293d4e07681a291db3e844768fec9d0f13ac1b684589c1b17dc7e84e01883e46b26fcc41f082e29325dec05d1779186e341824b0c352ef602f8063177937ce320867b09c61a2a6f4c689049d375e8b2833d00f5370e02b84589b5b0bc416c4d9f8a9a45fa6ccc0f901fa132a6c5c5ef1499360631591589aeb05a407186cc9ae713ac2304cef894a19ba66cccd918e133a66418ce902ae33fa66cccd902ae33ba675cd03190e055c675477b8ef6033a6b7c03d00ed35966c5813b026a365a163cd6502760b1a6b2cbff026e2ec266fc0f502452ad67b38ab499bb139c7dd4cd3989a12ec6234c639aae0e646a84b8f896e3f224e0c31b0d151efe03c8a048def119c2504319807601da06acc63031e139c320853f0946129422b87bf1402063c29f853b1d1a055c04b851d0d163dd418c80d50dee2e3a06ac15701aa0c3c426889f19a60c9416e90970456270218cc18f0a7e14ec74683188f7f318c0c784e70a7e115c50084a50a763a343208d6f0d160c6618c80970def06146cf8ff08633055c06a8097010e063c1878ce319ce337c0318403064a0c6466e8d6504b605a453686f70f7e0bd25c7cce319ce0e645c74cd399a62ddc66f4d6f831e139c29f8d0188ee2ce2661c1850299270666e818516ee05346808cc301e627026b4c18920ed34063a78b9699a7063c6de4cbb80b200dc1af81e498c7063c273804d0a7e128c7ea49c182ce270409047038e061b025d7c04b0ada078a569c5451d992b360df827303e92b1e0248110908306540c988349027204c4208950902706540c8887a87130e541c44801882617b23f1c3e715e51f7e270850509951f7626c91b48c2b198c30a85608fb3137c69447d3880210920f2c05903c91f360f881dc8f5b139c74347a989d60ff23d2c54d0b311e7616f8ad28f3312a4337479182f205340128b048f17100c23387dc8443102419c837c838f088410e81c70ba51e1e07f8ca2863b0c74345477182ea2b1a3a7c13519851d162a385d485db17c42ea42a589c63832063c0c7054a1f7c17687610eb612742d1866685db0bb4063875b018602d46c1880085db0a943b882ed0e8a442415282d08e8b0be416842ed85aa0a96063805b0f5e1d6c3b887450ec20bb4276869f054a1e943c38bb30e9e1e423c3c05b0b721eba152c7450ee2031c02d87af05da0a94276869f0eb6019c0328019004e3d04862874f0fb2078c0ea8de8858f04d46c042a588ee3e6a063c7710e8a1d840358067018e0a9416382ed159a3d04276869f0e9e35bc3a782ed00b61d843d485230f0e0474700478780ce36b23a7c0c3016a318a163c761018e1d3c163811d0f391d3e2419114858f0a94063829d00ce0b446cb42a5818e1dc4163874f023a1d1417684ed0d3e0b8c32782a48e9f1d8402d8753094e2aa43ab42c788ee031c32782c70cca1db23a5c2e321650b1e0638f2d023a1f4a063c2c709da030c06385130e960bb43b0879d0ec21f343a78f5d16da1f223a7c761090a35aa3a5c0c3018e0b1c28984ed05da12bc21a84e30966009400c8f58858f016c3b887610f161d2c3a782c70ebe1e0c3cc84a70f9a1e1a3ccc7ad0f310b1e3a5876103260b1a3e6c4db1b550b1e3c580b5018606a4035802500321f3423682c68f9b1e2c05a80c303521f343b8874b0e9e019c0328d6d175e080416a866d1ae91f36035806900ce35a42368df28f5301ac03387e28e9f1d8424280c3016a01ac033874f0f9a06a46b587a9032e1f8e6b9846d1c311f363af8d6b0f311d3e02d87451d520b8c3a787cd1f5e3e6c3c147cd9f361e7a3a7cfa90ec11d2e3b0805b0e8a1d4c3a58f4d1f361db23a5c7710e961f8c3e6875f0e9e3aa43fcc2e306291f8e3a5875f1b861d3a3e6c7ad0ed91eee23b86648f171d84176878b0f3b3d343b6478b85da1dc43b080c3016a01a40328f2d0f321d7c3d481a9032e0c5c5f681fd1bf11dc63b8878b0f3a1eb623b8d6a8f3b1e2c3b8847716721f8a3c5c7710ec21e2c3ef82ed0f3a1fe43d2c0250032129c088479d8f161d6c3c587df0e8a016c3d787490f161dc43ef866d018602d40d187610f23064c6da478b8ee21d8402d878b05da13d43c884a715521f323c5c7bb0f16047406380c30a321d84033879d0f7e36623c5cd830f761dc406380c30a321d8405a878b0f3a068c0338dd71a0204d4669478b81861d8405a82ed09ea1e2c40981a90f5a1e940cb866d1b69) (ReplayFast.packedGroup 6 0xc5a339c399071a3112338c55b0c25178607780828ab703bc04041e586ea00d40f244b989d22bba0dec5ef0c1502fe0ca8df4802f12e400b80951b92137c26e87db0f89005e25c81bd002e178433887b3017e156a338c4d50fb61eda2f0c4b9037a005c015801b0b4a156c08880bf0fb608cc3fd84d50fd5156e04780910cba137c2ad87c30eb246542588ce88ab7137426c87db0fd112e600b80950972156c1198dc90ece16943aa455b8fb6006c015810b037a1f9c059808f0ce219cc0c9867f18da08bc2ad85e10d821ce47a48b908ab7006c01685570ab6078c67646738126367c3fe45c5894614fa25cc01b005604440de801701261f9c25c874f1b3e1714339474f812206f4047801b0056044467480170cba1f6c25746738f8e125c3b5467189721f9c2e2c5c50cfd12e604a808f01222324672423389d60db41fd41bd817a02cc3ed81a2817f1f0c015801b0221005e0de8017017e03040178fd71ee102fe2fb80bf0fb608cc27282eb818202f404a809122f508ce40188150fe21f2c105c4f1029244d20a2c3af0752351208bc2010412345205fc017018202540478a6115e20fda042c62d0c6e165a011c5a3073e2f8200bc023002e082c32a85a3028a08cc05f8d5f0ce202f4580801b005a024c047825103c635c400d802b02160254047808501220acc15687e7022e31ac6728ce119ce338c65c8409067205cc13086c8822f1f9c16b808f1a4902fe1058145016602fc14a82070412017404a808f010a006c049802d0122077408b8e431c9236dc7238c9b1c760acc156840906720e7c0698d7b1c8a0dfc0b68261209908ce1038209041619540a280bf0166006c049802d0122168c3388233052a077408b8db71c760ab416b8e44846719542d186710412080405e80b303420bac12184b90412006c015810b0b4619bc047809107620e7c119819119e512e605e80b30342006c015810b011e02443a88cd919e60acc3a742eb817a02cc0d0801b0056042c103808f0122325466b42338eaa1e6425387630eba2aa43ac4215832233b2105c20b028a0b3208bc0bf0166006c0168295022d082e2d1809a828b168c6c284f2822f07741008209040e38ba00bc673101a008c1038209040202fc016801703ea196c0a281170f56082c10a82db216e0b8c40a8d7f0d3e1f843f884ed09b2085e21984be842b0b5c189420ba28e0b7440a81491afe1fc20a2c803028a1eac0a8c195062d0516339880d022f045c2ee8cf10efd045e339880d19e208cc3bf4017822e051400b802b012638b486d8d12828b02540158e3521b6347208bc02b1c66436c68d40178b8a008c0478091073e005c64881490fe21f0c88487ca802f0ce420482170426085402e80bd010a00ac04880d3007605140a8809d0d7a41e400b8319022e04b46b04145828a051c80b402389723e940e580230b4615148c782eb04fe07a410542eb85d618fc05e80b3011e00ac04980911f4a36946f4824f0d06436c6ac8d20804712e42d1802305d702cc00d8f2100f9008e27980c1017e02f401180b306061dec6b8820f0ca61e6c16787ab05d62052365c0bf017a01c418145278c5a3972268cc6f0aba31ea25cc4b90166006c7a444b9817e02f45a386cb0972196c18644b989a2202c40486cb168e2e1c05f80bd0b46285418684b91b0a0c2225cc54d012a023c042809301221fc440687e108ce11b462a8b8b17aa305c20483390b9205b425c8c670b161f6c606880304be1b242934a158b4616743658b4723ae19c45a384d1101620543f887db100613c461544d18d960b8c5a380950122168c3ed8a1509a218ac31a859d23ae19c440a87e1214a200a50acb470fb62e6a404cb47018202f440487db0a31202e5a391d89013202405e802b025920265c38095005e006c0488bad17862efc25d840f06720f5c38a904707060dfc231838b07222e345e08bbb0f1b115c1ba46cb968e2e1c04980911012202c6d18bb90f1a1b2c5d682d717691b2603180d90d911b56823837e8d97202c6d18bb9012602443658bd505ae305a365c0950126024436586d517a11b2e0478091142a1b2c16b8b84942b2a3438587271ed211b42078173012602445e484bb142a0bc428046cb951a411c207817300c6021404882610d96412c06c8bd2977302540488c3317961e345dc86cb18711e3604a808f0ca600bc00d85a31736445c677878c9737030405e85188d970ce420484bb0d962a32405c5a31b0a2e6c405801b005a078c049809105ce2fc43d3480b803600b40f180930122202c5f8c1d517e12e6e015801b02162e6a404c8090036024c016809103c607545fa8bf1978e0b5c5f842eb85d6307a5a3c20f0b46301c5a38bb3101a02540498c11184a17dc2e48c2e968f168c2fb80bf005a2d1c2cd4c078cae15347dd4b87812a024c04885a3188e304c5e78b871846306c33991d3101a17246038c510d32334c27287f09837401432b85f7183540168ea90052346476606080bd0a35401605f80bd0c5618d460d859d23a61a6480251d7817e02f480251d581222f3c04a91d4a3a702445e7809318260b5c6184c1b8126304c04a8c4718a2165c2e4854d1019301e3ed91d6970f02445e7808f170e02f400d8093005a168c6038d8503c62fe460d824d1602055c5f24c1ba2fa081460d4c07817e00b40fa8c070036)) (q (ReplayFast.packedGroup 6 0x9c2c98bbb16fe31f23b2c1bf18e606dc637802d004e098c64487650ad23214236859318f91d961318bbb191113465da8c72807303bc01c8f488337202c39186d6807331a40228c6d1866321c01c804b009a13442ba8c77055a31e463d8c8719020e8c02280ef04da02040cd83bd18fa100c19a837f0e0e1aa41a9419b990231b4643801700d2320c1e48525026e164c1c388750eca3224067853d080e06140cd8c6a85770e6406f840300c609b45bb8c6b011216041bf8c89208e319c15d8c7904d205bc8254c6783ea00c40974ab381e21bf2395c069057218ec19f81031e5210fa111c401066e0f62022cab318fa1cac643822318de01146404ab38fae1cac64380ed18ee088c0408c6f077a081463a8e9306560ad47cd82d48faf31c43958c870fae2acc63a4c5b8c1231d25f3cbe718e909ce640827318e6022c1368c7504f6322402f8255019a032407284070d9a1cbc2f385eb0b921a343478c7f190a146c26382d718d531560b9805f053e0034825906f024f420c00881ee801b002c006812698a309e4620cb8d18e130ce0b3816918d20aec63c4bbb8b02321c05d80b7017202cc6198b8317c22eea619c581040e321a615c10122b51b9e18f86e6983704d409946a3880a1a8a60bcc771f8631ba609c0ef077e184a603c5c304492fd638e8719206245b25f8c01b012a02cc00b8c7f190e01f464083bf071231f25f3c609190d2f8603280ef019d2f7e0b4825b0d652f76045826120952e162018401080a101c63e8c7f190a322404a8e01170a31d25edc1f918ee0acc6384bd5867e2f9a5e8cc77056631a2375c0e5071a2f421c4cbc907121bac63a4bd18e3a1f4a3c5c60919110e265e88c850e2e31ec07780e30802354c7a48c83003a0e2438e90470f1644046344bd181c6100429184230e3a411c11084631aa6320a375c40101c6018c04687350dd632140b586a28dd71bac0b3816518d22f2e5bb8c6a8dd71cd4031808d0802038c87483db0d661c6437580e31016320a375c3c71f0631bc5e88c7d17961474649808118f602dc05d86eb1bdd2f462c390289797100438c8c9318f60e34211473584b2097439a8c7097930e3463d804d07163f525e1c0ed04062e0a5dfc31f18ed04ce0998c689777081463a4bb99ee202ec03e4b7f8ad240b23ebc22303ee31ba39ac58119111cae07685b701011c461958c768b5b0cd463d4045840e08145c18c7518ee1c446418a5518f629ac63785ad00ca005c7008c85066a1a94201832b160205ec634846d06fa1c1c35480448b5b1c446418a5518f60cd43528c89050e2dfc63a870d14d61cac26885ad0cba439c63b47118b4603b41bb84770e220f240404711809a3d2a379c0e508511a961cc8395071a2e0c6418a5518f50c763798c7101ca1c4438c8735208e10441cc831d085113de1598c76863b0e64208873b14820e043528c7f09ee0c74642415384c61f5a053c1530b9e3224642841304d60a5411b80a718de31c40d785c304ce179c39a908303de0a741668c7682a709ac14a8237014e31c4637822503f2054c5c147e7882e4312053cc810fce029a5dacacd175b0ab463b40a784d606fc8c58c89080e3ad42e18295047228d45198c7d0d160fb463d8335071a0dfc38690470e5a1c742f380a708492eae19c833718fa31ec1dc808297370a746398b7b18d52e360fb8c6f19021bce20880e5050e321c0fe8b831f06088c6418c6d10160e5438e904706fe0e0419c86a508c631fc3798c849717101c6404b878b86179a5c2c5930afe31c4547c1ff190d1e1e52f8c7e8de7059c0b28c6b0f0e31a218ec403151e097420185e70bd6170c3468b8502c628d451983331ec213942638c6b02de05940b68c7918da31a413c831d05760c2a352c00f04ba039420180630d490a1e12e80e50806018c1cb820903fe08145c18c7718e231bc1118fc318da31e40b4828716fe003c35242878de62e1c1028c6f04122e0c63b822318da07fc6388fc318f205a4072825d050e089c20180630e1a411c396904b1d2a022c2e18a8118e52e1e10481ff040a2e0c63b8c7118de088c7e18c6d062231e25c2c37f208e2d1e38e90f0951f1c4438c90f08de70e5c20186f30e4643c2095c403190101be208808b04ce01841bf87070e1a411c3718a8f053a01bc561904a80df036c0378c6d175603cc0954ac382c641da559c1fb14d631ba546c57d1b392a2e2fe860e9233246462083991e0d24661c6839318b5244e24f849910a9235e24b849d1351234e173895291a3244c17289548e3f0b9c17888d28dbb382c5ef81391ad90eae46b891885d30bc4468419b81c6017c09b8525075610a438e87190e3e40c435986dd15160ba40cd4a1590de0ff2464c04d07f920560b384670249202e20183889013099c6ff47fda3762dd23fdc0d31a7d1fae212871b07b60f623f0c7e10fd3190408747e1851e1f823f3c59320b51f8631e82d514c51bbe29f86ef0a6d1f2e06f8ab28f8f11f44b747c5a17610923dbc05315851e9632985ef0f491ece60489030f57004c1be479b8efe394474181f918591dfe3bf820103f62fca3bfce31040e30123bdcacd1b3d1dae8a48eb08ecf32345ee8bee8ec71d543aecde704022f623aac20703f62f6a08bcd31022e2ea40fe8d228ea304140a64117822e07fc5ca474f91fa0b9449f43178322) (q (ReplayFast.packedGroup 6 0xef452f40ab80e631c46408011080a32140c58c79031231a40bf8c6d030a30542688525026e1b444ed86d6802332040b187d718da07045c1801118f2061c0c1818b18d2305464280ab022a320c232812316061b5a08ac1c11706066c08a8c7c8157066c63e807318e202dc09b8c83077a29ec2ad8c6f03ee31d2008cc8109a207045c180ab0fae31b40398c7100c2058c132801118d206243518c84802301cc638806119021344055816304ca412c841819b18fa0a7c0f78011022a1bc40c0c137190502ae64084d1033631f40398c710196023404480ab18fe31ac1a18181030606146348c79190a31542328f71077a320a0e0c7d718da3204268807318e207040448003001631ac0c0818318d231e409a8e4d0da107060398c7108260702581c7231529104e2098c8900e631c40fe8c5a88273204268819b18fa01cc638806102c6032c2098267209641e439e8c7b15b70cec58147d7990213440398c7102c61f5c0bd817902fa2e0c6348c6b182a31e40448265053e1bc40fe82010826264663a878b190d134606f80e309a107061008c86833732040398c7100c2058c0cd8c69030e06040c4817b18f231ac6428c6d04ca022407181c117060e64351481580ee001c1bf41c183822b6a27fc38d13210706640819b18d20604635808902c601cc638806102f631b4071818718f209940c48c8507161a8a0cdcc81080601cc638806102c6066c64181c118da038c27f846d190a062c0c28c7918d63054132829f0112412c3789047026a2e0c56d85ad87160f0c2d644ff9902070463680e3080601cc638806102c602dc3988b8309fe31e40c18c6b01122054825904707020e2c04048159902070463684ff18f2062c64285230806038c0398c7104b231d440a838b1e760e0240acc81038231b420180e30e62156c5c144ff99020704636840301c601cc638826518a90706640840300e631c43eb817902fe05f45c18c6b190a31e406f846d1521066e640840300e631c4233819b18da1f5c0bc817d170631ac63c80df1521066e64080e3033604dc0398c71102a070427f4adb816e020254dcaf118f51d9665b82248dd315342e7859889ff0a7c63c40dd81c20374268cc6d008a2e0a0e0c163030e060c0c58c69182a303c6424125975a31e208ac0cb016e0ef405ecd4900f901ce05b80c9022a01cc66380bd17a1045605e8c69016e032408a8b831e92007c27b81f4822b02f463480c90826322463b84ff056639ba05ec115053a02f45c18073082604d403a8c8918da05e40bf8c15190a164c63e877108da103c36b870f0701045605b80c903ea007c0db81151e922e0c20984ff1911045606481f5003e02dc7a48072817b011463680b7017a16042c38c8918fa045409b8081078e320a08ac0b70dd231ec14e804518da3204208833501c60e343b2837f18f21c2c0c1818b1ed230543b88c84817b0454643803918ea081456d8c6e80e702f46438b8300ba058c2c08587191231f4208807318d2061c0c0818902f631e46358c8518da09a4347808901b641aa039c0bd190e1604644858718fa10445c181c100e632140c5817f0249070605e8c87019207d40db8c6f18ee07042da82ce83832e0c63b820318ea0cac18f8125838231b2039cc7d08da32240b1829d024a1b5c3878b7d070601cc00780130de209a413184d118f102f65c180c9040e08246378c7718ea39bc15982ad18d231e405e8c6d02f232cc635823710030b5c63944ff98de081c1018be68827104c6418c97027605ec636441388262a6c636441381962e2c2098c87026a31a463b866d16fe31f406d816300ba061c63c8269030231ac0448a6d0e4e42d4396904b208e0624642868f1002170c27f838b078216b62d6837e89ff32146358163019612cc258851d1c1e13fc25d8c7f22320cf421b8d4296ff0eec5788f71096612c41a284e708bd2a6e5c5805d02f205fc0be8c6b190a31e45bf82690d1e2a6a209cc7701920804638841318d20acc6334413826a31b402f841316ff037c6404b7d88da0e02209c17d18f209a40bf8c850d1e104c0bc8c6b153702240b1906a838302f46438b8301b631e40b180c900ba070414e8e6f159a31bc63985870b0231f4644841117ba41e46b783991901070605e8c871706036c63c81c118de080c63a860919121d942c38c7c8ecb058c13484110eca11b4642818518d6305404486f08ecb240c5be8707801e0e0a0e0c0bd190e2e0c06d81b70b0e31f42c08c890822290c5fd8c7a817b2e0c06d80c9017a32241038c6f1cde164c14e8c7d073e1c1c642818518d62a6c36b8f690e1e1ad403b80070e7632020dfc20918e902f65c180db037e31ac0c28c85082607040b180c9018602f402e8a351466081c6378c77036e39bc383829d056a0aa463e858d0c76041c5ea8c7b224a33ec8b586ae8e0f036c236840f0e6232020dfcb830e0e06dc0df470783822e0c5c580f50112058c064815483832e0c131825d18e631d465281bf840e31ba0d6c29d03e9047e0df8c73011606dc6378c690eca09e42368c85031606b45198b7f0e0e070463f811f1901070605d81f1037e070413c818b0aa22ed482f830c976b1754862470798de31a42368c85035a00b4013801f019e105c6408c7f023e1a9e7a48b82823f0ce4031803d14821da4383811f0d4d2dfe0db8c6f005a) (ReplayFast.packedGroup 6 0x104407f8c6902da022402f828d05ce1aaa181c16d04e506fe14e8acd1001060663c80a918fa04ac07f80a90286168c0c08bbf18d205b40448c7d00be0a34366870f19020e5c1bf833918fe0b5c63985cf1d6906068cf80850b2e18d408440a981fe31a405481bf18e231dc14f8c7903022e0c14e80110d4e2a9c63a831f06052a9e0c08a9383fa2e0a353c26f09ef07f463a41bf83022e0c054829d0062161c46a81bf190d0606054829d01fe31a4018804518da059c27b818118f113de27b8025005600441c383bf1826321c067826f04f231d4301c1ff18e113de019801d177110ae05d8f7083030a7c638811584e607d2054c0a90836321407f8c6907fe05d464084d101e60a3420a8c7f011a41bc2328c830de2017c3668723216a1cb4371841d191202ec00e838700fa2e0c09a8c7718da045464385870cda31c425984b1100e07e429a843918e607f4637845f1c3a31d208ac3af085213d42f540a980663dc42158b83015231c408a8c7504122c0a08ac6a70c0502a62158b8303023da435a81fd022a31d405486028857060436b8723008a0ef46368c810856320a08ac0ff0402321c1dd83b7192e0454640418181fe31a40c080ad02ce180c6368c75008a2e0c54984f683032e1463c80ff18d203cc012802b024206045c18c97026a0eec6368c8719562a9a5c2c0ff18d203cc0128173024206045c18c97026a0eec6368c81190e2e143018aa7840231c42c98610830301141de818118d9180e07f8c6900be0a34553826d04de09ac6388c7918e605cc0458603177e412a561d003100d2a9e07f8c69051a03cc012802b002228d451980cf17c203440788c81170631b409a816702421bc47b4808900061ad46358077020a041c1d78579190d2a4e07f8c69146a28cc0ba816702da32146368c6b154e04142ca46a797162f6a301d083100d040e1048c8681ff040c07f8c8904f631c400e80b904e2179463a41a9835231b22f2c1fd0d4d03fe07f8c6b0206179463a826f18f209ac40045e58bca31c463b82b30c05179608180b9003a07f45c681ff170631f42f28c8689ef07f4638410380562a4c27b8c710206040451a8a3317e2321c561857918f92b0e5dd8c7909ee31c45c38ac319112e1e01584f718e22a4c5f88c870206040451a8a3315192c462e68be695272eec63c84f718e2018407f8c6b01120a341ff8bbf152631f45c38ac3971a2c42549c4f718e22efc5618c7307fe02ec5dd8c7900c203fc6358089051a106c20a841d190a31fc644817109761b343628a9317562e0c0fe8b1198ee2c4463a4b879912107c20c8c8518fe07ae0b884bb03d52b0e5dd8c79170e31dc1578ac2970f03fc6358089051a0ffc27b8c7100c21b343628aa50062089464483ff01120a3403090b50e5a2e1a552c3ff0062107420f841918fa321463f84bb06722a925f8c01103fe080463a8be117052f9e6c69118979704ac63e4bbf89a232025ddc0111776196c83b4bbb81fe31ac0818101006228d4519863b0a9a089440044f789ee2eea2cac58d0b2a18ea552cc0707b9180e0089076851b0954018828d03ea2f2c6448bbf18fa2a9414680af01e6004451a8a33053a0a642c086010c0629fc6438103087a31a428d8c850ee21b5c3878b7d072e32025e5c28d04aa00c40fa8269179631e25dfc28d177e0494146826917b7164c6444bcb975a0a325dfc28d04aa2eee01881f4954b0a3412a803103ea0a345528c8904d2049259ac39917922e0a552cb350c0e106463f841f190a107463e828d04aa03cc0188011044a31cc1308c79061a2a1c14e8aa518d12cd61468255004a00ac0188011019e0894639826118f22eec60b4a7f8b16464a146cc7104b231d4008802b04aa2efc1328c79004a033c12f8c7304ce3224018822514fe0a343008b34977f31c412c8c7504ca31e412a801117962efc1844bcb84ce322412f8c7304aa00c430282248ba71a6c31485d2976f05dc56182af18f12ed60b586a2953b1724639401386161a342f5400582e6017c2688135000a2dfc35790792032406c090800b00262a725bfc4d100ee0e641d78c7d1607161c643400582e6017c2688003000e001409086d720621c3c54ec73b18fa164c644840704d2412a54dcc7902e631a40b78bca93b70044096490398fa0cd4201838b06fe411c38e8a948e2331ec63e83350806018c04a838b09a2004420b871118da240c03280ef17c211a41378c7318f205a436a8bdc920702544818c890e2231b463e8c7b07162e0c1e682bb866a100c03184d114860dfc09a870f18ee31a415d8d6916ee31c41578c6b04ce31e40448d748e23004402280f1079614cc38881a89207105c008827117c22eda215c38b0a4a134421547d78802108a3c3c41d002209c45f0801b002e2a7464346d1811a1e1a209c27d008a31b4032801101de0c7c5f891b10615086606d813b00ed066e0cd817702d631e46368bbf00222c020cdc41104c6022c03184d10d9a1c3c1cc8011146a2df4634812d20ee0a640818bdb1702398c63740bd84c60862055c90306f901ce1e2834306760fda008c073170600441c5819b18fa032c05b80bc80e70044640819b18fa032c1d683a51536320a008cc81033631f40398c710022101c64480ab170608040e0c57f190d045639e8c7a81573204008840118fe066c63e80ab1906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32240c08bbf002602a463e80ff18d2017c14680f3003a059c3988c0920962e0c09b9047070503765df8013015231f407f8c69003a037463a8c81020e31b43988f871705041e00a800d190a009406e8c751902004c07f8c69007231c45df828d015231f462a8c790056011465383230d4a2e0c20b91731d2207e463f870d18de1cb411b8a9d0bcd03760548c7d0072310200ac013007231c40548c7d01fe31a41468bbf002a322462a8c7904de314463a4015802600e463880ff18d20a34079827d04ee31e46398173053e29c2009cbbf015231f407f8c6908ce320c01c8c71001a32140848c6b004a00ac009816702e631b463c80450a662e0c00a81fd18ea329c1918c8a802b14cc05c80cd0e260bec0d34013807231c40548c7d01ba31e4009826f04fa31d45c68c888027004c0c081071911004e07f8c69007231c400a8c77053a037463c80a918fa119c641800d190a017c14680110d9a1cbc08a8c750dce0c7c0098c88822b07dc0fe81ff062231ba00ac0a918fa03fc63484671906003400a8c8481bb02a463e80ff18d2119c641803918e20034642829f002b037408a8c890302107c07f8c69051a03cc378805f2096420c823803918e202a463e802b03de2fc400a81af190e0dfc63780751f062e0a08ac0dd007231c40548c7d01fe31a402f828d020e412c8239083171a07bc63a8015035e0dfc6378c81073229ac5c14107815200e42f1800d190a04246358033004a00ac008808b011a31cc63f8417098e446406786d90ba23cd206ec0dd18ea02e401c8c71003a179206ec03918e203fc634805f051a09ac639808b1fee201a01cc03901fe31a413c8c7902e609ca01cc10918d6041c0828a351466055406e8c81015231f407f8c6901e600c401c8b8307320e043858f6903ea0a743f7812481bb32040068c85021231ac0548c7d01fe31a414684671906037408d81b5191200e45c1813518da14cc08a876918fd06d60848c6b020e041451a8a3314fd0376640810918d6041c0828a35146603745c1803902ab29fc6444039821231ac08380a918fa03fc019801d004a00ac0188a35146607d4895857b190e00e41438c7481bb03fc6348c81177e0a34079803101ba05540b98c7900620c0a0d6c41f0d321c4a08ac4171ea103760548c7d07320034642810918d60044046800318fe01dc20b84c70d6e144c39186da801b00c40068c7101ba09e40d680ff18d205d40548c7d08da0a3407987710dae1c3c08a40dd98f202a463e80f301fe31a406e87710dae1c3c0ba846d051a04565df870720dd03760068c71053a03fc634817500620452006c0ff18d2003414f80dd18f100360548c7d01fe31a40ba846d051a03cc5df800d20dd037606e8c75036a0bd42768011053a31dc18f830b1fda0b4a17ac0a918fa03fc63480f304d609bc6398c79053e2b0c3b841b581ba31d407f8c6902ea02a463e846d051a03cc0088271177e060483781b5053e31b463c832316010606018808b011a31cc0c08c7e836b037463a8bbf01fe31a40ba80a918fa11b414680f3181241bc09a8c77053a0a7c5c1841318f1037607f8c6902ea02a463e846d00be0a34079801d01ba07f45c1804518da06d464482f518121b3409b870f0707320c2d68fd485eb00c4045808d18e631fc16bc5cf231106d60548b8d18f906062e78224821302a463e80ff18d2017c146808902da060463882f518ea03740848c8508da103c366870f16fa0e0c1c5833518f607f48ba8b82821302a463e812b0212322416b8c790d3206d400883dd053a0c321eec089030231c407f8c6902da0bd463a80dd03ee31bc0548c7d051a03cc837846703fa07fc641831197063e0c64342d785ea31d40c08c7101fe31a414f82d685eb0424644818118e203fc634816d011202a463e828d01e60094015801104e22efc17a80cf17c203c45c18c6d190204d42018c7719621bc4642829d053e1b9c63c42f58212322407f8c6902da02240548c7d00be0a341ff8419083e1b3463f8c8519021c3c19c846d166a0df216bc1b501ba0424644818118e203fc634816d011202a463e805f051a00940158031002217b487490b515220b5c1ed85c708da119c6398c8519062a9411280cf0b86173c63f833907ba12dc36c85130d1a14cc17a831118d906d60848c8904fa09dc4008c788213060463880a918fa1044084818118e203fc634826f18f20a7c5df81b482132efc0548c7d030231c40848411971a31d2084c0ff18d2060463881b518ee0a7c63c80a918fa10440b6828d0112017c85a872d021200445d041b5815231f420880ff18d205b4146808900be1b3438790b50dc6060463880f30de207bc5c68015035e31d41bf8c6f071601d452c8b82821302a463e8411030231c407f814318d205b4044805f051a03cc14e8299021210b45df90b520de1b8c23881b503dd17b60548bca830300c40c0827906072eb40fa41bf8d321b620c0cbbf18f20604643857b0b0206fc0548c7d1912104407f8143233e31a40b6808900be0a340798033003a00940158031146a28cc366906f0e1e11b42338c8519060c0c63a88d51aa6320414c912b05862e0c794866d148212c463f83c10e210c0e07f8c6918f2060464385811912017c0548c7d082205b41468089216a0c0c396803105ae31cc10e8eb5044e170c2f680a918fa) (ReplayFast.packedGroup 6 0x13744d64045880a05dc359403984fa32a200ac0f91f91004e07080aa8023012439b400d81c62c8a005c33718b100160058005017602e4059800d18e209641338bf1132100360068c6d001602bc0228b83002231e412d8c751902005401c4011801602bc008400d800a03c463a800b04b631e412c8c711786305a005c00b025631f400280bb017202cc0068c711902101c6448bf103810036640812b18fa101c5ed400b801a002c6388011975a004c634800501a202e40228b8303ea3f646378203040e31d464380f10b0e32046368c7d023e1cc2005c00d002631a400280d1017602e40598045170601740fe8bf103f231d46438c6f18ee03c418f8c8118da04d40b3800b0d66412c35790470e7a004463d80070e762b6c63e400b802631a400280f118da059c0228b83026a022c0448b9b0015004600280d1017601145c1873d00ee31ec1d6839919062bc463e400d802631a400280d1008a2e0c02e8c7902e6004463a80f118da04d40068c71053e08040fc8c87014e31ba006c01118ea003463c8039808a2e0c8538c6f007a00140098c6901e231b409a8c8102e6034402e8acd18e62f7483c8b7e802300340228b83040607f40088c6f036e31c2008c005017201145c181fd03ea31c2006cc7900de31c401c808918d60034008814c8073004c6348173000a03440228b8300ba412c8238c8100e600e463a8c7b0412321c2c380dd18f900e60228b83000a02d4059800d146a28cc0398c7518ee0aa415a8039015306dc5ea4073800a01145c180f100e501be14e801318d231e40b9800501a201145c1805d00de07e410081fd18de321c63a80a78016412c09386f080170014640801318d203440228b830116002c63981211c3a3da463d86b50e7901be0098c69000a01145c1813518da03c427b4005800a01bc6388045152501be002806f04f64232037cc81000a01145c18103000a01145c18011146a28cc2c38c7d080616042c2857b191209741018c6f18ee0c747e18e6f056617ac2f38c79055231a42e1868f0c7605cc642876918fe105c2618ace8073080c637400598ea00e4643800500de161c638406f990231d4002806b002203fc03784070802322463f8271012a033a037cc750072321c3c58c75014e31cc12f8c8109a201145c1805d015a022c8259083100e0a7407f800500d6003400880a918fe0254067826f00de31e2054c0a718e6097c64084d1008a2e0c02e80a9015b03fc0538c73036631dc63a800500d600e46438011015a2a6c137831f019e182414a80951912089c63f85c902a503fe0538c7304be01145c18c771902134463a800500ba0ffc20d8415083a321463f8c8901522edc0ba8c688153172404587d0814f01145c18c7703f231bc64084d118ea00140358039190e01740088469014e387420d8415083a0cac18f8c7b190a31fc6448c6d18f20e94046826702d21a8a002cc7d008a2e0c64084d10732100c00280a918fd01be14f8132800b00140088095222631c463e8045170607e4637806f051e2bb47cb406f808a2e0c01c8c870c12322464081f918de28d4519806f0d16090c0ef856b07f901be0228b8303f231bc0538c7303363214201839909a200e4643801107da31ec19a8a4300de325c29782bb0351029e1358dba800b31f401c8c87008a2e0c1ff80050c12322464080ff18fe105c642819b014e31ca07fc04517060e6426880a98e0a2902002c28f000901ce00a8c6c800b00e46438609191201145c18c81073213448b983ff00ba0034008807318e20a0c6378c7706560c7c6368c79000a05a45668c1b18e635bc83c8bdc80e701145c1839907fe099c63b832b063e31b463c81690ed231fc20b8c85152a1a3c8338720807301145c1803900d208046384039802e01145c1800d002228d45198201040e31c46378c772226429c0db82b507fe0aa45df8bd518f601cc63e8a4300722d8c6364073882a0fda022c01100ca0114643801700e6322408480a918ea09c42fc80ce8153320408480ff18fa01cc6448045190e005c032801108060e5c083827b019e10640548c7f0e3a0ce436a410981fe31f40398c89008a321c00b8065001a28d451980b901de31d46408403072e04246388591040a31bc63b804b1cde06dc154803714fe2f54199834918f60dfc63f90470dd504260228c87017602e400b8bf0820f31c40228a8e809b01347a440ff808a321c0398c890f0e31d42c986028157097482540738bc6182c022c073191201142bf8c7c808b01cc644810718ea1cd464084d1008a31b40098c69001e320c7c18c6f03ee1604638400f8806059c09b839508ce02ac00787b280e7041c63a8735190213440228c6d002631a40b3805f080e01cc63e80ff190604dc405846717e903fe63e80ff190102ae09b8395015501ce1df86d1077e01cc64084d1080e004c634805f020e31d439a804518da059c3a341078ab61c5c63d8c81008a31b41df8c7d12060e24642871118fd01ce0398c848157059c23380aa81bb100c06e40ff8806354c64980ff18ea31ec823838d168d03fe2018c9318f603761c68ad6815301146368403083e32145e485230de500e609a8bd0802b31dc002c29d05660ab4634800518f1004e4ed800d815231f40958c8101ba322401c8c71001a3214012802b002631b40228e0109ee2e0a009c01501ba)) (q (ReplayFast.packedGroup 6 0x332c06346698ec637b45f781f91bf5030e334876701862c046c18db48cd31d840c886688ecf19a43b0806900ca28f40c887668eb717047fd4669818e3fec3b68fe906223fec3b684a90cd21d6a3b6c2d506211d6e0358065079d1d5e26f8aac86230c4403587c10eb61d5c06384a309ce1db45208a908edb1f04188875b06c21d5a3adc4410f820fd40128019157e1db43ad811108fa34ea3b6c3f50f821db255fc4770fb21db23e0c0c3016a019c032802500321f042208111034236f23e4ccc51a6a11b469e47c18f922afc79687c0957f2afc18847c986220fd43e48abf957e128c0634abf818602d40338065034202ba188c31107ea3d747fd805b00ce019405784771ad61eba188c3f51eba016c3b0818f1ff62afc3c183111e552afe03380690ff20afa55bc06700ca36f47fd479f8952031a3b0c79f0b6e1d8403580650032009c76081e28ec31d8403480650f351fb627385368ec32adc3f68760956f14740634aad88fa3e2a3f6c2d50f3e01942e084a90fd9171627385c48ce719cc62f8e1f1e29021631b862d0c6618e42ce90c901091d7613a875c8ce738f43398c4e954f16fc8694aa58bc63cfa54ec67d0895152e3148b40836f152c0db856e95371724757409181223afa370caad06e910ae19d83b90855109e37081c0813b027421344bf8cca185c25f81328e7b191c39e4a938802108c04ed0bb01392a462518a7189ce1182090cf2908bd042609081088dc31b8453881b715211b862de86e0887719ec31d843d087600da548c04b03c615145d74a8f880e10a2538c1b700960d8c0f14a438096078a370c04b0dc11f563ea853e948339a429f455580a2078a10dc5550436175251fc0931d1d23be0448abe91cb119436a4825a07227ba375c64115d511fe375847f105e11f4413447f88fe125c47d46eb904a239424588ee86af0d5c3754a3b8116095c8254a35a10e2614242884c946713a430983f901d626724edd08710ce25cc24d89ca933b0fe46bb83f2932343e446185dd13ed25de3259184929b14143c449358ad6184a48ccfa50b5e090c30949039bf2144a47ec2bb0b41234621c810a919b19bc43bc47708d504ae344812a9087064c24d90548e97065c7d4874b0a5120f616a8e0a901713c47da4807a17a0c22400c5a70b5624823f7c1330cc51fb603583cf0f3d09e608382790d991f8e17282da8fa313744d747b389be47323d2c8750bb621da3c6c8490bb6212a3c5c04722ea0ff23c3cedd12991e0616f82d48ee33aac12646a58d4a25340c888768ed306548aa471f8e3e23423b2c14316911d7631686250c6618e43b2475585e21a4a239c43309f611ca3a3c2f121491cf6324864511f91cee8b189e8801f038c007473781c6202a348c64b0d2119ce1cb867287c70f8c6614735880e43c2398c1fd195910262048dc689ff100c27f472f8b6a1e92396c4eb2205079e81181e68e2313848e3470f89d62dba18cc0d306311c361478a3a8e0f138c5974705871a330237cc5df160d1bae27291608dd30b7c8b444d189a244c214bc29720c10d1619d834508bd1b9e4b5897f09ea25da371ca5f07f1047e263811e8dbb01547d646db8216043c02b8b6a8dab05b466f46d184ee173c58a46cd8c56394a07fc0ff12320e741ca838f187d03fe07f86cd074e0e8462446cd9df60eb461d40ff81fe3bf2353c7811dad1a960c9819510791a8e1718d188d1f17dc73246438a1a2c32301c6531de635c42f6caad04f639ba2f5c4a716d9179e0bf86f88bcb297c1f945d98a8a2d2a2e9c19122a9046608d8119202d17461718f9e8b8f028488e40ff81fe3c42081c2df020516b62d88d848b2318e414b814d2335041608285e88b0b143c2e944f7819e143430285d289b70d8c5a744d189a2121c89d44d189a2122c24b895c89a3210c23e884488e34534309446989d6116217ac45705e9105604590888827015c3c64411823a04f2206c6550b6a083c2fb8bb3055a16621f6c5b51b090f762038ede8713115c087438388aa043a1c0cdf11b0e04d4602437d894a3d0a039c0730c6a1f8a1a4c4db0cfd0cb617390a4863b28fc2ec4313806a41fa188c48b0f5d0c2e21a83e71c12117a181c657235d049e20b81268017103400542f580ae3cf41ba42bb868e3dc215ac0b9156d0ace0188035167a0dd214fc3fd09ca44641fb428d8be23992143c40f0a42118c1be917f09410a0e2058c8e84e70b7c6f9427181f205e47e442678b4e263212fc2e7119908de8b189f4840b07542b141ef87ce2c3a0e0c04b1fa906d67bf86e91b3d06be28881a98316083a0cdc4eb15dd06060c0819b0eba069c2918db8834f38e41008c0083371d5410381fb181a148c6054181830237b473585231ccd06060c0819b03f237ec2918e9883372fbc2918c648303363c74b41778bea1fb20aac36f1a85054e2f78fd6826f15347bd4133a0a604cc323864911e6190c34e82f9126a0b8c8468312826717dc829412b87fa0fe4093c33d223104960198021021504866b18121092e12744cb41219ac6272c6b1849113390426084887910b611e4433411f830a433208acd3b198a04e45cc41098212437c42a4109891e3a8a083c62b0c720b0a081c28f065903fe48c83a5189502a603480a8815f359436e40ad86c235ca055c635169d029e0c5851880e70f9c2ec406f89be) (q (ReplayFast.packedGroup 6 0x106c2a7455584961554127478d8b56169c3c6480180423f523d7c1a51c1620042d385ab0f5e2602133c5ab04cd2ade6e1845a950719742d585a71d79293600b85a3205e11c4665498b893e25d24bcc4df217125b62fc83870b3525864b089cd093a21a24b0c4832209248e3af841f1cc9202e245847d10ad1f1e2518b6c8ea710bc22245c785e2469a268c3e909a2238226bc99305e242944b944d180d2264c178864d109a3e8c4b9443189ae10c422443e98b8e1f1c2688753239e0bc44c0880b07d225e23a9c5c70f8e2ce423b87528dcf0b8c0c7879c89a31344373475385e21d4c7da490389be13744b047c78f8e171a41ec4eb0fbf0b7c5a847c78f8e01a44ba80690916213a3e3c069131a192449140d582ba03540af478d8f8e258a3a9c4ed205d1b9e79580691672238a2e3c06911c6473c46f45538dce13c427d896c87d30bc47d584ed07d20b6a27bc4fb1f550fa60a182a485fb2b3482242ed85da2932063cb1b05fa17c4320867709d6016c4e08a8a80d33e8403440c38be204dc7f640698186262c034889f0bbe2adc063898f0a86407c2b040c780ce1d4c4be40c3818e0fa403480c30aa50fa67ac80c6818717c432b854d07d2362a034c677018601a425fc2df0dd5031e4b786470c9e1992034c0c700d221320d7c789035e240a09bc5090b8d031e0348849018e20647ac878d026e01946b58844818f12fc424406980d2031c4c58925130a13743e4867f05c62b3c2ed8a850be2263a063c069018e247c24e901f0ccd031e0c881a500ca12cc41e406989ee136406184e700d2262c4be80c7086a14144c787110fbe46f415a80910d8e03c422f8613069a168c3bb406989ee136479680689247169c33044f7818613dc492819115ae057227bc4f715b619fc2ed81371e5a25c227bcaeb129a030c56b8973113e190433b897d086613dc49188e10cb23cbc8d7812b150613b474e4a838cb21a7c8de830115052bae796875300d3195c2fb806912d52b6e3278ada95c3084c73949238fc636544914411832612142084ad78286052456b897c95b7262c6b5896e95af10d43ef4acf924a0b944704a5389d6190431d8811089a0fca350c6a102fa294a561c0bb01960682163c2c7158637ac09c8d6695870b1c5ec46cb85f21b2c4ed4abfa2e23f24285869e8c9f262c424848b12dd02d632780b485370a6c15d48fd8c6a18e447e4ab783ae227a090c29308d217f488740198032048251fc019147d024600c80908877006421d46dd80321b722c8c0190b2111c600c8470863b006418e42b380320aca0bbc01902ed00e600c8038951700645454aad803244aa51ec0191eb528d600c8cba93b700648d545fd803217f24afc0191c01227600c916e8fcb006477047d980322cf23adc019194d168600c8caa8b0b0064570456980322c1223ac0190ad111a600c8f96819f00640674037803200da13ac0191e5107be2ef910881873e8423a81ef018616820f7c47500ce030c753875b09be3fcc2344067803217c46c483e700ce07bc2c28f3683df17c41f381ef1bb6071c3148275163516864b089671e9a2572176ca5f0b41019e00c80cd0176032c03340c78be2141403480c70da618ac32c82ed16f61f7a3e4c19106291ee615884cc8f5f065c42444759f4211d22e3c0190fb6142c570860f0be2171c2fe479f851e1e0e2fb860e8eb713443ad4763851e34da3adc7d913151d4e0a4820f05c60b6a25fd01f0c2911d623a84d112be05244af84d912ce42b425f469b886242b43ee45cd844a462413a869c8b7b02940108f608aa7177c2ed889c89ef13a42f885530c1e13dc2848f710cae16e62a691a489ef17c429d86d30d36196460e447589a211ac4be81330cc911a6694898e826f19dc2f8860f0fc204dc79743e994be46920fbc019235e3cda088cf0d1e0a12ec6ea40c789c2141431a86290992173403440c389c21414812406b89c62d32034c5050d35019e1f484f680cb28d44ed405b8526183a014c019011e432c01b8f2906b611a2013c1f122510096615812c8033031c0148019222e3fea00cc019004a042c02d81f700d201ac0888de300b6030c01482cb004e019c03290cf0b721e0c3dc8763023a07545d841f7818e00a488b87ae80d301a401385bd03ed04460348a79005101a6035805b018600a416580c700d2019c01280190f3e129433687531b261e0c088811d197d01ae03580291e8611d43ad406b80b6031c01484a50f3e01aa013c027018d01ae0358752804f13a401347c1866a0d423bec441022116f6061806700ca04541958cd0805300a47ae85bd00b600a479687ae8b7b00a47fd40278032009c3e481dc8053031c0618029051e13a43e48d8303ed00a6274802883ef01a403287c10b7a2e540fb8b968b7b07e41018d148053030c014806900ca009400c802703ba042c3f285bd0f360c945b3877d14b63cba2dec019004a042c01381dd018600a42de877d14b62c7468447e580320094085802703ba184c2de877d0f811f2606182df005200640138aa10d151f0603480651a0a2e4c0fe8d068ec319045b944758032019c0328115004a042a188c4a91f5d02d608e847480d7016c3d780b500d6019c03280250032044455b81150fca1f22061c311018642a43b0476d89da3ee23b3c4e316a51d8651e87608ec704e40fc8cbc8ec3) (ReplayFast.packedGroup 6 0x229a1c3c3690b4617742ef83871e5611dc526832513d636444d843e9802e169c445432586c237245b68324879f005c2d388ea870f005c2d3890e86d3168c1b480c5070d0f262fc8610870f16ac00b83858cba0fa2011c0230f9e30ec1d18c48836f06dc0ee436986d2005c7068385070e16ac48d896911b20f2481d438786d2168c1c28e0d002e0e1c249847d0c1644dc46d8aa512e90f260ff8f8c870f0da470680170b562ce4845438586d2383400b85ab020a0e144b488d912ca043444b43858b560da470680170b46182c2f1838508ee197c2478a4d130e1d5446e438586d20dce7c9834d0f690da63c680170b4e16ac79588de86cb0db42ba435f86ba15b21adc0a107f1022e2a28d71067641fa00bc08b1c1a005a17fc2ff0bfe2a12183c35f060d0d661b6856c864b3dfc1e443078a8a0dcc0c342c5958614ea00bc08b1e42005a160c4e10571005e045904f002d0afe52e853a8573141c29d429f873e0e5c5d142458c260a3c305863f1f263e942fc891906ba3cbc1229164802f005c32e84b11499005e00b8f2101150a4e0e091750ae907c62ba835d0fb104162d18804802f197404582931f263e9402c85450cb618fc00b85a306da0d742558ea720fe1f940f88427087600dc5148511229e2e0439581a5020a356a122c6812236201c30983f9048a403a149cf931f4a01642a2865b0b460d7483f81f1100a0772133c80b222a26620e4c875091e215a0e3c3250c2504a641289d8824f071c2eb408b8116043c093408b8116049c2d1860b0bf2184c149812905ee201400b84eb03923f941fe41c989d6190432d805708a20d6c6eb87e5163a29fc1604129802e168c23491a1019d049e04580170b4620140de90090c26182c14985f9019e049c274819d0a76141c88e85bd1465049e04581270d1e04a41338a83167104a604585a32012184c14980170c1617e406782f7100a077c0de81270cba196c00b85a3095e44bc1c28593053e0d943f281c9059204a401b4275816e42fa093c65b0b46049c3b38d731a86182c31886350c7206f452941c98aa20722093c08b0b4620140de82b904ea049c27586130526267213ac2b904ea45d404586410d1e168c15f87ed0aa6421c5158eeb09d62c7430942bf8572168c04581bd100a114c1ad86130c160a4c2fc911913390ae604582750d1e099c6808b56839307c401384fd039107ce32d82c1058607cc09486f484eb02b415c82750116168c40281df0c82196c15f82f70c82005c2d1835906d211346498aad2126446c7fe84690c350ae605682750c82196c15c82bf8ece37246a18fd70c6218e42f788108573190432d80170b460d641b4844d0fca18ec8498dd6856f169c44042758c6a0d846a142618c8219ec21a863a83cf01fc0f340f586c20f22045c7af01160c1c2fb85f901ea09840c5808b060e17dc32e87af01ea17e413081890c8a0b5432d82bf232e0b0c0838593070d098628d87c70a3103d632e87af01160c1c2fb86450bf60b5432080170b46098407a82b903e20adc1848275002e168c3098a7f201e1b0c4378a6b12b10ae607a80170f5e197418385f90bf609842fb864505aa168c7308b210f760f3c077861281eb005c32d87af0116197418385f90bf609842fb864505aa168c1c2859322ae2c8416286cd0fca1eec07a4261802e1ebc045830704c2164c0f885f70c8a168c15c827584ea1eec7ca42b98cb61ebc045865d060e17e413082d50b26162c2fb864505720b0c1c3c6330f760e1a22ec5850c250e1e32080170b460f247ca835915590ae632082b914fe1a046eb86c31556117a130c65d0f5e022c18385ef0bf20b5432d85a305820afc6c0852716ee0e1413040f586d203d41e8426197ce37220c3c64104ea2ab207ac04908b902be2a685ef1bb5022e3d7865b0cba168c04580af0bf20e1c4b68597095e061a057c26101161ebc32e80170b461ab408484af0efe0ae415482b71b2e083c28c80b702fe06146e5808901ea3b9489782a91c16038c15b8ecb0572365c0b9829d070a164c3f28eed080e09a437880af009234ea3bfc08b0cba12bc08486ad04c21ebc2d1818705aa2d0c3bf865b041e22e2356c261011619742d186ad0eff43bc05346ad841e14640c48e5e8b1b0bfc067429f87a221bc14f42618f121914045865d021219920c3c58d0b160f3c7ca8f870c2104167ab8cd121a1022e3d783070bee17ec2fc85e30a3a0e2c32d865d0b460b540c381f10b26162c08284ed149a14bc2998ddf15d6462c8c8808b117218cc14c82b920161a2c6e782610d5a324c0d546ad879a45446de426196562172045cabd16662cdc59f8b0b02d2018c07184030852022c13086ac820b0c1c2f785fb0bf21dfc27486250c6618e429d81050996402c3458f9d048e04aa322c64515d91dfe2748017060e17e42fd865d05aa196c2d1853b0efe0b0c55986128eff005c2d18b010a75061e32e82d5060e17ec2fb818705321dfc8c882bf031242523bfc3070bee17ec32e82d5030e0a64274853b229643dc15f41878cba0b5418385fb0bf2196c00b85a305820b140c3812d1cc6184c5f0877e960316843094aed8c8e2bae2d389d095af0cec83d4acf8a32061426747af959e197416a84b3210e1eba567ca4d060e17dc680826691730b541618189117200922a9c2670b56154a2a7c59b0b32)))) (q (q (ReplayFast.packedGroup 6 0x3ddc83986628317031c320883d00e1031e03880c70516473c0c5866721ca260a145d1cf22a60a2a0c5c9b909be1dd424b8884818f1d8c06382df19e206148e78d5d22a611f43ba88f0830b13941f38daf0c4618842648af31bb606141ad8176818f1d8c6788b25033e17d43ce818b237901c603880c70c2a454c44640c78646195c0634323a39e454c191407180e2142430a88a91b4e22f2284d1cf0c2a272446088ac864718544474071a39e01c4145864922721982145c795122d01c6038865d0b1a1422090c28b1a6e067419181208a131ebc30a9153102e42e4444428ba37a13a42f88d370f2e142402d828b019d163615c890d09d20f9c7c7819f0be617d4519858d157a12c2586c2df1e6233da585c2d102052c1e37d87f4954f0d843bf490d85721f6c274805b0c1e26741ef8468833f06740cf477f89461dfa2e8c4ed0ba1228e2a68aac85db367c56682ec8f5f1854451478789d21eba39ec7db0f0d07160e2873c8a971904486434b88320d2a14cc54b154d07ce14c81f28053013c0144b0589c214fa581c0e31769197e201865e818f36240634b0189be1d4a57ec179054927261768a691b3d12763208afc89072724241849d10c9235e05c88d7065d2bf633c888a8b73297c2dc477f96d61dfa549c0d91525262e4c5848b090e213a4c5c98b10d12bb60668fc095d710d43b386c70a552af61e0853e8eeb1dd43304ab381de094a408c19d10211f56307853f0faa067e0cf8176813b036404e4aab9d8a3b241cc8c1e954b168c59482b691f7138426541fb890a41d20d3c1a7040e07ec60645c793ae171c47d4a8f99262a3a54dc4e5165916367aa856919950c06180858c951f1a2450a469790de29ac12742ed8be2195c872854d05d907de34b869903ed0bee17d911095073d1c4d9423380d608ca11ec3e70479294e2d18b17056d293626e89f08a1f143c0a59144948313744f6498d89ce26343f648d391a627e251ec9cf13662aa44f64a29894a3d024f5cdcd174513f627e8ff50d3927660be869e905f0b9441749b1867e33e2327c65d0eca193a4c6c6d90ddd1f4626f87d08f1b137c3c648a389be136445147e38fc62634793474f869a0c2a174c74f05ce0ba24c6c20d12db050c039496598c62ea24acc3610f51254626e8878921f015c02781aa826b04d45d4490d89d62d423a7c95105ca243212fc74f05e2097a47ec4df09b2269247cc1930322253a47ac879032a20fa479c67b19b51cee86089e28a57430c2654237a2c608dc39d84ef13ad0c363408dd707f907f60fe852a8317062c18648d7816e0c3245dc3931cb122e60b28167140a3fac501426d84da070a44bc4bb18ad04d6681813519a9209e207840518912096019837485fb17bc6c582fd1b3d16e62f785b889ef0bc427b47dd8fba209a403c825180901960329087100d222e2738f74827339fc09c8d86905b297c35348279db2353c61448259cf20e6473e4811833e17f2396ce4b0732393a0f2c56b03c907f640881fd0e59204674d8a9b1d65160e2c182ba8ce72fe45fe838d17ed008e01186729017289450c838d14391eee3dd880b075e0e8c610480b985a0e9476a47d9939e278427d89f88d4f1a9c3ec8dfd184d201e403849b89361204433480790f212244e547dd8fba309c1ca8c228fbb0e745d3413f80ea04fa04dc5b101351f666bc838d18411f3e06690688f773ba461383a91da51dce5f78ee717d508ce11987728f5f04dc29d423384660db4275918107fa014400c91c5014a02ec88c8f908f1b13644d34787a05e332c2db84708eff139c23087ad14821f547e34765893e121c431455186c215422c9c4df0b25112630c84488e7b18b48c4875d0d391cb66128c2f0b923042395c0470e2e094a378cfb30eca3ada055c6f101561bd4416848b11f111fe33b83610aa21baa055c6f501560adc41383cf8c8e198a055c6f50de2197423f86f10dea0f3c24e849f091611dc46d80ab11e90f3e37886f5093e122c23b88db079e13645b688f2879f3edc1e740ab86ce02ac5b8471f89b226f2382c4dd09be215237ac649056e198a378c2b70ccd1b3603489688aa333dc57e87e70f5914167be8ebb12950ae627082b8826f141409b447381ca2a3a159c64b08e500b601682b2869718d41a540278aa2009a364c1831fe1152e2df854a87c713941f14633817618ca2a4c06913190d7e2a4835e8d5b10dc396411980be046232fc0870d91164614c859087bb09741ee464581b21c12159c01f05650c2e272830a82d703845ef400d82d600321a5c34b162118ce0608a3c8c4b1a942ed8f7d1d761e1a2cbc49f0b2d17fe31588fc8baf127c24388648b7b028c02b83fc8b2f121c41a459389ba26aa2c5d10b2219154e26e88748a33137c42b448f886613ec3ee43cf91ee122c41543698c8e192447b41299eca04a2192d09f091e40d215bd01f056e3c841b442b7864a0adc00b873d0b460f3c30585e30d250ade5758f2d056d0c960828324810b189404241c991ae072223ec90d091e23c2228c4df09ba23a215cc19d0571109e02a8036879f005c2d3871e870f438c45385dd13610c961b48f21070e0da42d383cf064a11dc79543258b460c9452683e989ba137c4d443cf802e137c26e84d9079e24243e38900870f19fc1c383e90c92169c3dd83690b46293419288bb1b22) (ReplayFast.packedGroup 6 0xfa47908ea70ccd058e0b181cf044e0c3c0ef810f034a08543824163844e04ae790879481cb1a2488e82c50255024e6888ba903f2348a03fc3e107f101063178ec300820d7c2b7856d06c64744341807f00fa178405c8a7d049d01fe33d8679206601ec0f38fc30d8501063408163008215ac7b540418cf2058c75a807908de1a0c33d862f044e15cc1b1835d0e561efc5058a0d00c2024c12989ff00fe01041d98733144a28c40b88808812719e475a8a0d00c2024c1f780a1047601ec5108a251426100407282591fc628c42bf8475143a07ac51541638c5e1a0c33b822702c609442b9824b07de1c5c8cc807b00fe28445108a0b0d9e07b41718a870c1206c430f8b5514061724131805f0829058e340856b07fa058c050818d081618bc30d418d8d0215ac1f9818d200e183a0f6c8b9140d063633d867904fa44b20b1c6810ad619ec33c80cb02c600cc88c83f282c71a042b583fb0c5e3b0c34189c9070a401c20f8163065e0bdc27e41638ad6401c20f80cb016e032434083fb00f211bc31783f307a60d0c0f681631642186c205416380f2401c2e681630c5e19dc0c68305053a183430dc4db008d183603c846f0262299c3df8a11142628ac50188270d9e095c40e45cd8cf619dc28841ed816e032434086770a3a332c29d81ed031246445338a13142e2ef44058a25140e1b3c201816b0fe913f626d800a883f05f47a5840b8f7e1c2450843858ad61a041fe430d8156255c17289148593095c58141c59d6a0bfc0e289230ebe173427e82c9031206e43ce85690dd10a4e54e856484f7064c667401f803e2c7a12fc4b70a2106ce20f853a817b0f846c5403983aa00ba01ad0f3110d00be0e788c280170084019802f006a19e433b867b02620c34149827b141a01841c2807b144201fc1828fdd0f9e459c8b8808d14260c3c50887430c3606cc12f8fcf044e002c13e847500722c84515902b20c6102c355400b844e2844518860d017a15ac3768a190d8a002a1c2c67b0cf2008401980351efe2274405427b91aa07d413d860e8527008418680350526168c1c2867b0c5e189c33c88db202601fa46dd00b05250e1646a90dd03e90a4e1c28021061a0a4c26885b5145d0c3633b804700fa02ec7ed830c852719ec149897d0292236a149c5bb052628ba1c2c679070a0adc46d81490cf20adc33d86771f8a25fa46dc0790b5e2ac244cc3590b463f12422cfcf0f9b15142d8865320fe39bc066827b1ee23bca2e5c5dd0b9510c60c98df483b7076c4b78a7f0bde10c45798972886310c448e81db00d225d437a87b184fe25ea37ac5b50c2510c62da880503b601a44ba8a7f113210c446d85ef021a25c2218c1db12de01a44ba8431123a1bd47e283ed12e51bd62d185a71b0a25ca218c899050a0c5c42241db8b5e1bd432d85450c7e1ec43e688990ade46342b681db069a03143ba895d087610c44b547cd8dea089c3ca46e18cb615141af80c50ada0dc483f87cd0dc11bd646d8a7f0bde17ec2d78f93152246340fa808b0ca61bd44b94a9191b629fc2fb89750bde2a444b84a7f957a362c6cf8a5f14fe16bc8228e37159929fe53f8abd15fb15346c58a5f1dc52bce2ab8069118225d255ecabd00d225d44608fef12e52af670689751f9a23044b94a91821a226253fc97312de01a48e789749467052485b49c983b6076401b4983859a195416a4917983e39d41008ece921f329430648fb94fe1604154808491a319b430948c98b6a0bf2453c1cf114d1cee329912682531cec09489d091830adc7e2483d907a0e441d48be4917b16bc17e429b85363dc2456c213104522a679d80dc9147100454b47ab871a46b2207d01b203211b420787ab195d036e01f807722b2036c6fb473b82521cea447c12f20ee007405b8f48911b05f40bf8ea89113210443045e98a6617a447d483d9c220e7c5f141a7834e39ac63281f91d31209600e8824902f3a2461c82011df11f1e4378ab3010117ce31585f28f73005c7e247af9a7234cc1c68d3484f3129c7d741f1a31a00dc0ed81f0820f09e408347ad89be13644d987c713c11e5632d8f930b5e3e9404580590f991e162a38dda8eeb0d741b887e48b8b19e427386410ee916e62dc85c48eeb128c2e28a5d0fa91b4e26e84df11490d1609283448c470b640b0820d012e093a303c1250d59179e2f38afc8beb140c1ef87b8864712947d740ad894602b448783228be718d431c90b28b7311c43d6458d8ad2093a295ce551cae0e64339449789c6125a286c0cf1da22672284ccb508b1027e04f83fc892f10d4295412787c2049a1bac5b91b150d6e33c88a28613011c464807c8037006c017837507f5041e184810686473ef446880ac85d31434303878484bf00d476d417785be0612038c5a700e20c8c0558067035e1e1c09b86d3193a34da038c07102ee0d6c7e282e9092e06547a6825f0629125e4a48149218e097c16d42e985d2277c18ec14905b50906051837482ef02ac191814b8cf217bc6cf860f0fc208e479740738fb613a41f381851f1e0fe402980a1048e09043078073063a052c0bb4323864611f617680aa86b702bc055428b8bde15346c5860f22f2376c1f0900f1f3a460a038c5a700e1062e1b08b0c818f13a41b087ad094633dc548853f0fce41b41fb407180e2176c7ac407180e2031c275818b0c82)) (q (ReplayFast.packedGroup 6 0xd74736408d81ce30140758cad1ce1003605d8af515ee00340468c9f01ce03ac3b5408d80023a340108e7d01a2023473880f101de301410a8abb1d0a025c0008af515ee16240f383f6842b1c7483c832e83cf130c0d58f78811b2bdc57a80bb001a09fc04683bd0ed5023615d858f0c2100361dd8582800339f405d8af515ee3a0400085230a3e37c473f80ed01e23014738800d1cf21cc41dd857f0bfe15e2006ce81001a39ec05b80b9017639f42918df10ad2327c04380ed180a01740788e71080a00840468227046208ac7188e6d0da22c5474285c304ba0f7454c84f9158a1c82046c0b7017202ec73e85231be215a464f80ed180a101401080d10f8a1ce2006ce7d0a4637c40788e71016e02e405d8569193e03b4602840500420ce400687390d7a1ae482386fb044213bc1eb400d9cfa008406880b9044e08c41158e311cda2c542e187ea80033a040008e79001a327c0f38df101da03c404682291cf502360768c0501e239c40468e7d080a008406884230e36306435d8739044e08ac12741e7810e018c73e80211606023473e84050042079c60280ef1ce2095c73682eb0e3a1c6c82383db0d76085473d833904420a0c1eb846d1b7e12dc77a8d86842b035c71881b905ad079e73e8405004203440ec871d08450766036818f004202dc0ec408d9d0a023473880ef180a03c46f880211cfa02dc54a871d03b341e410a408d810e018c73e84050042034412e84730e321acc477817503b100360008e791d02003473d833901d639c40738c051cfa3a0401081e7011a39da0f3c03f11461c7438d914104061c041ed83531596088a046ce7b011a03a46f880eb1ce2018c73e802103ce0b2473641e780a603ac07380b9183208fc58a81e10ad644f2006ce7d080a0084068842901d237c40738c0500c639f4202802101a21c64140800c80033a04000823b1cf6079c64f828181ce03ac738825d04ae3a1473680a10da230620f3ce811cfa101414086bd0d8241e439181e71ce203c40778c05065f0cbc68b42819d02000411d8e7b068602cc1408c0501de39c412e82571d0a39b42e78f7f01ae13947188d171b3206e42134281850239c4078833d1a2d0a061408738867b39f4202802101a22a8c197c06d004202dc19e8318847739f42028021016e0bac38e871b20f20f6c1978e7101d603c4077823b193d0cf654f8380865f39f412d825d1cea3a141978e770afe1cc42158c04865f37bc25b84bb0d9236fa175c0211cfa034421140019cfa3a042028001193e039c07580e91ce2079c602805d1be239f4202802101a21c64006c00d11de0bac1c0400d80ba1c7438c9079001a000c03b41e780421bcc73e40019cfa3a04202802101a2021c0008d8700be05d479c40019cfa3a0420280d1000237c40768c0500ba079c47782eb96ee36fa114cc05007639c473e802101722a4c113822b183200266508e6c8003021c73e8e81080a008405c818f03ce1bec006805d0002002460280ef1ce208a473d8a9307b2089c118822b0b8638c458a8e6c845301746028a5f077a0efc29e888f1d063d0c00b87fe83cf008473e80d10fe9008673e80bb0716008473f83a1072a39dc57c8e7882cf345c019c2c51cf5008673e80bb03ce008474183a3006500860f3857f03ce02ec742802100672bc473b402180423a0473e840701a20e9460280ef01ce03b47388c9f1be20cbc2919122804339f420381e70716034405d80b71d1a297c73b8e7b1ee20e940468033004230147b780ef01ce04b46f88e71193e361c197825d00be059c87641e79cfa03444038e7901de039c076806308060e341cb8e71193e37c473b8e83010e0cbc35d82291d0a09740f390e8845303bc73880631cfa100c0768df101ce327c043832f0d7205ac73a86c10e461bec06883851d0208a473d8409096e145c28e8f4e845303bc73880ed1be2039c64f808702d639d457a8af7067a0d74736822905d50e160778e7101ce327c73e80ed1be20cbc360872308060344210435d8b9e1d743f38a8c84531b940438e7d0176095c1148157001a170c6df8e81098e4462197c0d705d73e0c71842c582ae36fc07c8d1e84c7328c6df42518ff6035c113822b1c62093e3688e6c847b0e048838d168477301410ac31903d60e020fcc1571b7d07ae54f8d1683cf05940b381d99b7e2ddc6c341b18e32388a0c6c40301be108c38e904720f220520b8ca7514e61a2a0b1c27f1d8d02667e78aff087d01be04c817107d201c403781630bc63e9c48185a91f0a23242c941638132058c3e884510c9a1d520b8c09908a2058c3e8864d05e21a4c0b884d3031a01bc6ae867b1ec61b4c0b187d1013211442f18785021a164a0c6c1630fa2357433d84d316ce3f14552823d056d05c604c84511aba1ecc0b8806f0fc602aa0b8c7b30b763f2c04c914308a1058e0b18e0d07d1058e04c80711f4201ba04ccd5d02c60fa433d84d301322bbc8e5806e82c7357433d84d316ce02660b187b305be026434787d0813302641f485ad0f7201ba04cc6d31aba1ee40378d850b4602640e8834d1f1e164a0b1cd5d02c602bc2c9416382e2134c6ae81630da6063417587d103620fa40ea897b159609fc2d48ec7120506c632d86870a8a0a8456987751d86076421d418d82e206341f48545081906360ea901f159505c603791cb002e) (q (ReplayFast.packedGroup 6 0x46dc602803f22b21ac435487c106a239e419b801594be39ea008c001071a0e9473c80111809004e0008aae8007000c73e400d821e042c07e8458800700540018df100022bec00a800d000637c457b817d0026069429c8b091a2d005600080031be2005400980250341004e006886f002639e40018df102f6361c0bf8e8108da301440381391a2e043c25181da804b00340018df1004a41b468b402595ee2bd400080031be200540ce8d58802b000c6f88001034605f40d2800d1a2e040c8364013801a21bc0068c050026345c0128ad50272297c00a4025801a000c6f88d1720da013c6028013000200940bd8dc51e8a2c340d14025801a301409c83bb0ed60086803879a802b013c40783f2802700340018df100022bd457b8d1720da0fc46ac817b071204e2006c0150026003473b8c0502720e2468b4015801a39dc000804c8027000c6f890f51a2d0036000800d07160e940408c04801b327c1a6800d002600540018df1001e036401082270f8a0d02010c0031be22b4473a800f180a017406c8ff9084a1c64010819d0652003c06c808715ea2bdc23480251d0a09a4359804502e605bc7408d871b7e140c77a402592be1a2c29a902e8043000c6f88ff906522bd46028af7148e05ec09c8d1707061a2a00ac09507ed004e0068c05193e39c400a8701001a30147388c9f0026005635e87150e3a1ce406b8735044e08ac7188e851cda06e43688277043e39ec2e18222802739c46028043010e000c6f890470e62306468b80550026005473c90f500ba361c09c83bb00420f742bf8e848043046c0ed40159a2e1df43e040139a2e017407b80f91b0e36fc0b683dd1d0a15fc73c833508060dfa006c00d0092345a007c407080a3a144af8e80800700040018c05155e345a006c0011e910026085804f02ae327a001c06d031e0e040018c9f16ee07e2001c06d031e345c56a83808003002468b80011be2000c05b81570019000668b80b7017202ec2b48c9f01da301401d80f1000218b431c80211cfa02cc57a8af701f6003c00981bb0dba0ccc3b581e303ba155c2b582271cee0d043818352802703b40788c18801f03c407680551831000e00180010c72363400080b70ea1000e0018009993e345c0278f810001000e00080031be202dc0ab87511b7d000e00086370c5a02ec05b8af515ee03b460280031cee002401281390e2614cc68b8457095e12b41e08bb2801302cc05d80b90eb639c405b8569193e03b4602802106321ac435d800101721fec06b8227045638c473681bb0439000e05980bb01721d6c73880b70ad2327c0768c05000218b431c802101a22bd457b80030ff6089c1188d171c6203ec02a86dd15c60ccc2ab8dd08007000c6df80b7017202ec2b48c9f1cfa021c0768c0500ba02cc3ad8e71000218dc316802115ea2bdc0128d87027205b468b83dd1d0a06b473a825b001208c453b8e30801339f4010808700ba0f747428af7000218b405b863715ea00946c386451cf215fc39840038d8e345a000c0131cee002473f8063180a00cc64f80e91be204ec73e852501d639c402e80010042034405b80b315ea2bdc0468e790806036c742825d08e6003c3e587191b0e000c01e816b0d6641dc68b8e311cea059407b82bd1b7e0cfc36e84c50029036e73e808d1cf2100c0198c9f001239fc0318c0501d237c40758e710002008405d80db0432000c06e8e750d3206fc58280a681bb01740b581b081b739f40468e79080600cc64f80091cfe018c60280e91be21adc3918e22811b004c73b80630066327c07580bb06763dc41db876a8027002473f8063180a00cc64f80e91be204ec73e852501d639c40008021069a004c06d86b70e4611cc4518e851cf6297c2bf83d08067018c6028009016e03740468e77016602ec00080b9006637c43ad8e7100c630140048e7f004239f418c87fb0d5e1adc113823104561bec3918e311cda2b7458a8e850b86173c1118e7a811b02cc05d8001017200cc6f8875b1ce2018c6028021011a1fec1138231045638c4736805903c215ac39840dd83d604e2046c063180a002409c8d17016e2a7a019c063180a00ec0048e7f0002008473e852504321adc39180211cfa034405b84231a2e10040194063801239fc00080211cfa034405b80e701da327c6f8852500c639dc0ab8d171b7e0b1400a8e7b096e10045838dee80c7018c2158e7880c739f40768df1001239fc00087370e360f6c0738c9f01da37c468b80b7011a055c25b800d802a36fa004ce7d01a2003473c80091cee1eac38e904701b9002600480ef1ce2018c64f8e7d001a39e4201802101a2047c71887c501ad047e00483c301de018c64f800d1cf20004010811f126a01a208fc0ed1be239f4201802101a209d436c851d096e108c38d83db011900260318c9f001a39e400080bb017202cc602811f1be21d6c60c8df11cfa100c01080d10f8a02cc05d80b90eb639c439c82270456002208fcc9f180a39f4201802101a2076438a871d084614747bc84b7011b02dc204816680c7003400080e701d603a46028e71047a004c73b8053183208247418d170782115c05081e48027039c6028e790042034401f808d00ee1abc35b90790e4639f40748df101d639c420180630042034457a8af70fa610a473d851d023e36fc044816502d6004c51d8e751d0a) (ReplayFast.packedGroup 6 0xafc803805107f9026e121804116cd02567d2863f205e14c42388613012a466452e868b048645f203fc471205d014680a807b0832375a008c3eb0a8e136c028807f0c26183c2dd8dc1033e026c1b6856b05aa043c008409b80a218fc2748b510a8e15cc56081aa80ff18fc2748b510a8e01fc7bd80da80ff014427486790c7e29742a391791f39014602885470c7e13a45a8807f048e401c075857306e2029203fc0510a8e45e431f84e907d619e403f80d7019e1e5c06d8295163a026a06dc63f09d22d442a38245047218242ea409b8a8e06ac1b684db1996026c25840d789d20fe41f391bd199606ac1b6854709b61b642f88fcd096101462a380511696136c30985bb0962332a028c6131a6e46f431f84e916a215ac7c781ab0492014436c80a481a714d4298902e81a3243c3a240b9a2ee36a2046c8cb05ce2252044c1d5039e2312043c03915b1004e0ea801280ef00e452d406d88ea183a031c3a3173900fe0cc8d9b0a5900960278f5e80430084031803f00c6439449589af004a018c2e087b10c25018e03180251ffe0082031c5b50049017e0e087c680ab0d7c3e6402180422294012805500bb16d44024055804a011632985b5224d010e2dd873a807f009401dc2cb0caa1d22012c9ad004a23a4324803b1352198c2d182b7162e0d8c806403b935a01c4012c025135900ce2d7880480530a3c16f82f912461d7c32c82ff051a1e740bf81c50b19009600b86630c8e265a010c0211352177c01540218052009449582270b5a194c7d28021108900a601489af135a1ee44d6822711d23e4c7d2805921d6454c6cf82b680533834012892b00520a344d480711f4226b2014c9ab006626b415b81cf159600a2019c9ab0066168c2dd81d1135100ce87290d6805701bc33f40299c1a26a2012c285062e2152010cf9b0b7e3e947c9854506d60ed40db859c802b100c4544013839e207a008cd091a4e080c5cc400f8756380a004cacf0a2100060008d16800f297c35f40038b6e0f42000c01100aa00046c380f71cfa000c7108c05001e00aa001c4e721ea14fa000ce7d0026301400080211cf2001c73b8af515ee00fc2038ab91d0900060038e7700aa39fc000800307160e9c00a4003804a36fc00180091be1000e0038e7700aa00440008af515ee000c740817f0a6239f45988c05001e00fc64f8407204e3a1450f8a3f219614240144003804a36fc02a8e7f00221474001800108ca239436b8f690e521ad425084410066000c18c802ba196327a012c00700aa00941388b6b021d009601280550a7a0042012c00700aa00440a78b71021d00860038e7700aa39fc008851d00060e3c010844109ce116407e80251b0e119c37b87252032406c20782210daa3a041318e7a804b004401084e7000e015422c80fd088239dc19a8e7f071e000c87a8df1050e440474040218042327c01280451b0d009600080551cfe001c73b838f06ee119c0ed8aaf079500860089049000f39f40038e7900aa39fc0018001072a009438e9079004239ec1f78c9f063200ca012c0071cf2015473f83950806004428e8013180a037c211402180aa39fc1ca904700760882003c0570002001c0128c04800f39f40038c9f0042003e00180551cfe0eb418c86b70e461ac435d80d3002214742118405080e10047408e851cf6328c04a82511b7e39c40ab800f1be1001e02a8e7f0006000481383ef1cfa39ec200802b180a037c1d680430e3a1c6c83c83db1ade01dc7188007200e08fc1ec876b0afe07f2015c057000200961dc807c80430cec02a8e7f0006000407980f701f2361c6df816d0056327c010802502461b5c391804301063012021ce7d00aa39fc008851d01be0eb4021402187720edc7418021229100ae07b8d8701f236fc0b6808900be00ac19d80551cfe000c0008af515ee01741c583b9180a39f406983190d5e055c80d8df111ca3a040bf841b1572033c7428255149d017607b8d8701f236fc0b680f300aa39fc001802502463da435a81571be241746028319075a39f202ac01109d2015408784a308ae179202ac00100222abc602851d000639e473e8807031901262978a1e807f004428e8003007d010e1f78042808b03dc86540438fae39ea01fd1590d6e1c8c54b40118022043a00ad1b7180900460018e7d002239fc01f8045002a211a012c465004900560218e79002a0cec73e80111cfe00fc28f8025878a3a0200ac049180a39f40088e7f007e010c73c8e7716d6009400191590d6e1c8c4518014809300fc00091b6808b00041d083ad1cee301402b807c8087004473f8e7d072a00fc01d81da807f004473f8e7d007e0d8473b8b6b008a39e401d8042808b000c1df8c0522b21adc39180250afe3a142038a96808700441b08b6b1cee00fc1c58e7f1cfa110400180431cf20efc60291590d6a1bfc01284a080870d8473b838b002239fc73e844100060ddc27f83cb0e161bfc25085250a3e37c4740817f1ea500fe00880f500220d845b584eb1f7a18ac0da83f28077118c2338e81220e361a012c5250a3e37c47c48e80802339f4220800108ae113c73b8025002200ce5578c04802300440018af515ee037c01f91590d621adc35487230f820d441aa8e7906660cdc1dd8e7b1d06025455d855d1d0a38c455c858f0db9009673e84571cee004422080030002))))) (q (q (q (ReplayFast.packedGroup 6 0x13a407e8055107e0b7c03e810f020a19ec4798fbf0309041602a883f01fa21c40a481051f7e3dd40c2c87f03aa296a082c07914ad01f602a883f05be03f40c586eb1be601e4438814914ae28140f2807c81fb07dc01a8883002221fc2a185db0396015441f81050ac100d60c280af104603f443c887109aa06bc01a820b10b619fc2ef887f0292151c2608b4b07a62d120d7c0fd035d082e07e88790416221a0c2c0fd10f2015441f86790ede0b7c0c287630dd621c4443820b10b503f602a883f0ede004443f84e901fa0864411849d051e01cc42d87d510ee21c210cc5df1b3e17bc10690fd0c1d03f600880fc842b02843c94055842a220c10c887f0bb60154696887084330c3c008904f00cd085610a88870be2086402a831d10e108661718a85105d085602a887105ce4364433406785aa085202ac06710fe0864443821b086a253402a8e8684370864443894d10f2216c554886680cf0864443821b0cfe176c033888284370864443894d12a10866173909d10460c3c16a867b0432219c325832d0d2a21e4276807319ba01ae03591bc84330c3c42d8215221201cc00888830bb621fa10ac10f034a05f467a420586420692101c2e10dd501fe25485c100fe14fa0fec9eb19f907e687d8252801f0c1400741e3a082078a0f5c52b0ce60e9445d41e589d616f203ec047156601f20bec8f911e904564d2887109222772078ca6314ca1a2a009d1a90326004a072c06f082236ac01040d3a2ea1de423040b383aa07aa054c63d1eea034c1984091868a3dc2035c2df034a0244054853301ca10d482185e9054a00c407c806b03c502a604882430d060b7c0d286890c8207940fc8a711c7e18ac31c8437087214dc377898d01e2440405980a9139204540cf8cc8822b38fc21c86890a6e440416f80ab059a05f408a888310fe45247c241f981220b7c0d280110e8107960488b5716d60db43a0409185be0ad456181a5012203943e182a50a0e1d6c2998569049a2d5c11280310db503a64c18cee81cb0b7c07480e5034905f62528a29131903c60d2868914aa0792074c68305be0ad456181a50c82023c07485690dfa05f40bf80f10f02154430380a31b823dc488c81f906da1fb422681fd232e2ab20fec0ab09a22aac75083aa83f30b7c35f81a481e30b7c83281a4812302443c880f10ee107de00881de83e3002c8b241eb839e22c2032c2b703e20194084cfc512c1019600881f1021201943b28aa703d507c6084806503e2162c81f908683e304240fb81f08213019408484830bae07ac55381090bae07ac24181f788fe0192084c2b71f090196032913902123edc13341098cba004408441eb836a122c0ed4065a39601940f581f18022193a0f5c06508ee1cf2032c4dd056e01941e7871e80cb11dc32e806516da01ba0f4c50b13b21e5a0f3c5fd019e428c34e41e581da1bba0f0c34f052503de24091868117005c331405581ee12ca016c5450b620bec2d680550ae2022c01681f4801b003423041bf8b6a06fc0da865314c2039c67784771042206c2ed81d50ac906fe0df81dd894a29820dfc1b5037e16a40ea8acb03ba216441980c300e62174519885283bb07541a785670ac619f430c8fd30885071626f81ba837f043c16f805f140212e20ddc449040906d60da81c5109a005c0dd81bf1c1a045a0dac1bf022e16bc0da82fd109507662d181bc837f06fc42681c5836a055c42541bf8b4e155c03481bb9f8a213a0dac1bb0bc63fbc0da41bb837601a442781bf106225dc0ed41bf837e01740da41bf8376045c2a185cb103106ee0ed8011108e3834348884e836b21340da884f036f383403441b58b8623020d8c54706b1040e41e8102835b16042f6417799e205da0d1c641111504064a68abe81872534061409b8202026a0d0c4e315d5067e28581f6833b01640f2419989ba41c20c6c5b10ae905ee79681da80ab16c402a416d930a264c1968924822f15240c68adb0a9205b41f688df0c9a0bc415181e90382077c3a0828f0b6a045a0b6cadb0a9205ec0b68faf08ee0c8c4b18b0103b505ee56d854911be36b4106870d113605ec4648988831f083416c418d92420b9c3e4884882f704342a4416d9092076c0fd898081a30344594416b851e3b1a0b3c5b500aa3e920b2c72d17e5055e2da81bc8117194c2d8808b0ae1053e09a82af1a8104ee6ab83a51a8d04e61af81f0824719547cc411f8bde086a08dc77b0e5d03162dd80c48207386c70a839317dd03ee82b867e81ef128c25380f712a203ec33f40fd83aa21fa07dc0f7094e03ec07b84a701fa40fc43f40fd894e03dc43384a310f211dc32085db110613ac1b0830b10e213bc5ad81950fbe20fa07dc8230bbe177443f80df110503de07b8fd10b46005c07a807110c620ac8778747110103de23b84a31ad6218207ac36714a5037e1b380de81cf17bc57e40df8b662c5a06ecfe90b82036e4c1867481af16c453c40a5959a3f6412540498ca21e6437088ed0c02151418186510f322ecc337863d0cee3b341508af101160ab447d8ea90fce01247aa409b855604ba04ac30d05b50146857860e80233e9402891bd0fb613a400880a5012a0fe40d5911d082e15ac1608613013611a417040a580a246f4008863f11e6447404ad0071d4901462d780950c16402430985350a663e9431f809b1f3a) (ReplayFast.packedGroup 6 0x3c437180d7007e17840958399163208b4572412b941e08b450440f1812e46d206bcadf045a2c4a043c1c91505005e2db801680d31a14077804d90de01341fe40178c82021c31e86850d0e01a41688017021e05c2043c63d0c7e19043f081df0072043c52d40738c7e18f40ef808680d31a143438641021e03c202cc685061101261d28b58807f01640398a61036a01240ed820307da00fc03981db036a129410888d880b301240da85d300e6194c01f85b519de03440ed821103690126024807302ce01a401f812b02c501260ed8073009216d40ed8073007e06d432a8cef04221b32024c073007e19542d882a101ae33bc1a68477009225a42178446809316c4024403f807e01640bd8073036e3614493821d02ee076a0dbc5b500e501660db817b00e618f433b80690b5a2b4c2d8854505421e8402c919d21022ab201fc21d036e05ec03980c500d206d40cb915514c211dc01f421d82f601cc7d083f50b6a261c16581db123e192c4bd8fdf230908362ed8348836f4074039417b836a076c0db817b130e2374101c2f11a3105ee20881fb11c505de039816d8b6a2cea0b1c07314c212940da81db1b5625a2095c07314c2137426f812b12d103a6074837c825712944c3411780ca01c2039c07302f606d2039c117113e01cc0088033130a24940ca91551c1a264a039c07300d2264c4be848f03b5045e08b88e109a2383400884d71309045e113812b00e625f408b85df1a5904361718ccc80e705b44708073113e058c4c98dad021a425c106896d131d058e706816282db058c039812a82c701cc44f867b022e058c0f7820312cd058e039889f022e075c17784dd130a24342f18ae10432263a039c7bd00e605b44c9816304fe0a3c4bd892482c701cc0b1898f022e05d630985a31f09058e3de807302da0044019816282db139403485af000204e432c850f0c861172039c1b702ee01cc0b1c16d03b503960ba846d0435020e4b2829f010502a6336857f1bc100ee01d865703ca26cc4a689a301ca0344530847710ae043c4cc84330152229c0ef821d1a120b2c47540a994c219dc14788d10151039601d894d1346215c0c88df4807700ec0f280e5136500ee0f289b302c60344530803b0959058e42b802103ca26cc421831702c601a2072c235018a215c07288ea846b03144cc42318456199a093c605024d08ae24989128453207c2ee887c83cb019423e402383ca008a0ffce0d21ca07fc87742218606195c2fb87db035907fe32b868f0bee13cc0d683030d1e01c42d18f6d00e20da433041ad8d3a016c4ed40c59e4203141108a608107352c5cf83af1aa100062d7918d000206b446a8610800300cc0558229060a0eac79085450b5e00cc16780010106245a000c2cf1d9e000414881ff1d5908a63c4817d9c1a2464008863f1b5e1442007c17d001d087e24c848d1349078612c8214807f02fc01f84e3086a1bc2061c94d0185067e0ea81e081b7036c7f440d1843e24c406881530445034610f893101a2004449687a3045222440cf91cf1265067e107819f0f1108a610f893101a20044496891b0b4a185210fc0d10ca63fa448d8157125e00440c2892c81a3034410f8fa100ca24c210fc0d11c1a24b40388fa11261034610f892f02ae087c49785ef126624c48e7892d0b5e034210fc9330b86087c460893084470194055421f926600842da821e84430044256421f967624a210ec0b509da1a8c34f410985fe033c545892322e5020e53d80830ae5019608480170cce3f140328153131504260848017043a199a084c0170cce042487290868213005c0848666843b19648d7847700ca17c46c48b1b0c1e16846654119964e046210dcb2720dd085659386aa80db01b48de41cb8d1a056c1c581af835e083c2da83f503960ab486a41a983521e220d7c20f035e0fd2105c20b032606444a0420b906e065443541f78c0e44620f2c66d0d4d030e32891af0f0e04dc06182150fb622348dc80ce839719443c485f70b6a153a0d7ca610cda34aa0c5c49503c1056e0ad808a82e7270c4d28dab0069056e70690e500d1048e0ad823481cf214c47380e51329022e04589e901ce25fc54481ca81eb022c4f480e712fe12a425380f4807f022c4f480e712fe00fc4a4831104f203d64d3806f035d00fe04589e901ce25fc01f80f513c500fe593808b13d21954073897f0fe616fc14c88730f32269c03789df0922065c09e90b1062a00fc2968bc502e6096c2028a6d0e4e36ac28040f583ca048c4d3408b8116005c073897f00e2278c52980f5069a269c3ab89c48117454c48390530115039e0fb80e713d216ac33340e781ce07dc0c589a7138a10bc150834d088d062e06280e793c60e2c073818a83f3005c33341f790e612244e241e583aa11043fb81e5035e19f4269806f00fe44fc2b2897e83cb27a48e590b910e5062e4f3818b0397269c3c681af938a36ac439418b94c2129c4bf81858b523e1207ec1f9148501564f291bf13a501064fc894d13d900d60208035209e21fa01ac0351106176c03e89510cfd010601a88830082208c2ee807d0055010603e806f10b600d44418055107e0b7c33f85db10fe18fc0208f210d163a9c272846b10e101f607e8035110601f441188ad031606146ca815b0bb21be443f418b90b6137c0c2c035110604162ee867e80fb)) (q (ReplayFast.packedGroup 6 0xe0128f2100062564051836109d60fcc1fd8607012e006433c854d023e061a00cc00d0946129c4378f7f22320f3406680cb07fe10647b9808b003e117c8288018803f005c1e9829d089e007c085822501e600dc16a82df0aaa167c18f87330d9e299c52480e5140500de00b86c3200215ec5564025802e000c4ac80a1014613ac1b083fb07e619ec5b68767086a17ac1ab83df09460a5c01b84bf05aa07cc180804a80070d84001876712b23e3c063802521ca3f9424b40038006181c4ac8dc9223202ec813801709d6000c4ac8dc90c0e446405d80cb011e04241b0808b012e2a24027845f0c5618c404e860f1382167c161409d85aa041a027c04f000637243048ed103ed013e027886f12b1013e0018361079a3dfc6e440039b3e000c00b84eb06c2117c38783f30b9e19e453485f30b3e183a001c01706c213ac1f983fb12b20f94027835b12b20d84437844f0005025e31c87e5009e350a025c4351f62012c1528d990299022e54f812d0872117a044c1d5114d021e3dd803e80b3139401e4001810e016415b8001007e00441184087917a0162000c0590b5e005c02c919d00020d946d28aff0362021c31a862f0c521b74119408786b20162000c0590cba00042d781b080b301c4026c03f009223dc2438d6a8097029c0c184ca80571104015403d80b2013401e807d011200f402c804d00fa012c41b81cb0116021c414903b207a3cfa043c04d00b200f403e81dd00b2013401e807d0caa214c0f78fe9037d01de1a7803e80b3045c01e801110da013601e804d007e056c3468aa7010e00f402c8076810f01dc02691cf02b501de026803f007a01dc02580dc80ef01340ad804b0ba6251a026c04b009a01dc4a381911386122482a40778266127c3324059802225e44d1404d94c200f40258477094a01340c880d1033e03144a1404d80ea11dc0a0403d8096082c01e808b22aa013201ec1cb00790136025803d018a250c8e4804d1f6e2512026c157007b012c01e8941128e088c026804b1b4e034406f803f09323cac03288ce807b00f44ee8223007a277402c8077007e04cc3328487137901de06f804c80b3008459589bc807b00f482b81950ed20c54045815b05c60b944828f9f09da126c294403d80ca00f4706808b167245542908da0809b019401e404b80960164032804c80b30fb4025404d809a00cc4f080590fe201dc24e89e51f0a168c2d485b9007d0166026804b005201644f0905713ba013416f804b053a022c147803501f6064c2ed89e50c46152c0ae816103f605bc17989a5022a051c2968529027a101406c821a80b300cc026c8b7009a00444f085df03ae01644f282131b2a048c33f40598022278410c88b6809b415c02682ef13c1013605c810513c9012e02c804d009601de47e817280b30164026c04d007b01c401e890080b3013402589e100b20b7c4f0807720ae3edc2a589e480ef0a3c24e817513c9016602587f1116e075c02c822100ee00fc2e2877f21fe279203bc1d70b52074410c89e480b3012c45b905705dd0136026904f009600444ee89a51e4200fc10f8372809b013415b87ee809b07fc790808b0a8e226401f801104562ce2025ca6100b21294025803f08ee01344ca80c50f6a0d3c4df404d94c211dc5808a6100b21294025803f08ee239c026885280b301dc02c808681130314436408794c2072c07a4077809600fc4de884310bd016602c81fb0e8e20a202cc04b007e298423b88ff10d6013608e813e809705ac53084a709520e2c0ad847701ce012c0268059085e23fc05a886a80b32aa4073404d937a3ee442f404b8d1a01bc4d090d11b5622bc0f780c5137d012614e803d815607648a94017809200f431f8687002e012c0ef8aa103721a5a00bc641021e005c343808904a6013431f863d00ed013601e805901da1a14026405980b200f4342878a80b301643f48a6f010e13b432081e50bc61a146ef853f0649016601e83c700b10226437803c810f022431e8641095e02243f4864103ca18fc31e8a6f010e473c19240898d0a14ea039c5b7007d01a61d0803e8093005c307403d809200f202cc0170c2500f6034803d007e01641ce83ad16b901a600b86130afe183a02cc03d007e005c309860f14460e542bf8a1a8093005c847403d802e183c309863d0c8215fc02c803f0c7a190425887fc802f00f402480170c7e18f432087e103be01a45048039114201662588a26807b005c01e8a5f0d0a025c371403d8092005c01f863f0c7a190402c8b5d075e0eb45b28b6109561f84304851d03be2da456f80d7080e00f404e4059802e00fc31e86410732058a024c63f044e077c00b804901de0162024c22700e6035c02480170c7e18f42d1803f13fa288c504803903ca02240788a1b072a1d3206bc017007e1a1406b8a4b07321b8c52240d7802e1a1409580d7002e00fc31e864116ba058e1ce84b116e904ae00b803f0c7a19041cc83ad01e212c45b040f1802e1a1406bca5f012f1edc1f94049802e00fc04b8b7914a2011c8e08a2d0f6e012204bc017007e18fc31e80d71b3e0adc01c8a3915ca011c890407381e2089c04b80d704d6005c342863f0c7a19040398cb30a7e3a9c5748667007101ce0398017007e2b645a1849322b903c600b91c281af005c310861d0b4606f48428a810625025e3428017012e) (q (ReplayFast.packedGroup 6 0x4382014d01f004600a40168011004a1e0c019834d0eed00ce3ed84e9035603ac32b91af03d2079a014c0230be200a400c860f0f0e04dc14486a08053362406f812105c100661478cf101320064015802920460284051806d06423dbc3614029803200ac33c82df01ce002c147879d00f63b44573810f146e280200cc00b013200fc16f8035096a3a9c02f810f00ea2e92005c2730132002c00c80290a22040416f86eb05be00cc51580650f8d006604c800b04e600f416f828f061e089c2738cdd00321d84098807900c20bdc8108051008e1b0c28a8a2b20fa0c841568f7f104e0102005c27305be015c2738cdd00321d84005406180f63b443039164801700b404c8b0b001600f416f828f061e089c81187cf014a011c88c86c314262834510832104b201841ea906303da085202bc273007a026416f828f1616183c13e85170bee17e427580492142002c811911b008e145202ac0f7007d00b602a8057005a02c417387c9006901360088025809a0092082c04d0b8d019e0268066806b013401a408d809a023201cc04d00710406026823681ff013447e40fd809a264207dc04d22bd03d6026905881db013482b40e1809a200a061c04d139502d6026894e816301344ab40ad809a22aa054c04d117d027e026895a812f01344eb4095809a27d2039c04d137501ae02688b280af01344fd402d805a015c01e81491bea1b9c16d40578cf6025c016c04d00d600944c88095015200f403989d3086a138433d805513f620341f1890d0e2200d415c85fb08d2080c2868613122a168c2bb857d0156061c0168057013d01ce02688c700d6264401281d7012a02a401e84e1101a26dc15c85f508d2184c2d18567069e01ca054c04d00d626446964095809a293433f406b809a00d402a89fb002227c40fd89d280ab013402a8957101a195c10785f705c60b6c0a4803d05d206b202ace0d009a0c3c012806b118e015452682ee80ab01344a6803d0292015404a85d105b501ae02680a913e201ac026894d007a1a6c4db406b8ec204dc03540a9832a1fe410740a7886a00f2032c04714b203f2026c065014e045c11181530099029e05c822281330a3c847409785be139402440838ece00f203ec3f904820fca029c4c90079013e152803c805b10d43e187670d5a05541a687e5005a157a021ca5f20f61c1c7f681288083281c45c8a13141a02c407081e0805f11ec01f4025804a26cc26f80410cfd00960128953008600f4139802e80870104696402f83be00bc01a804f09ce010433f87ad007e010c03a878b17250106020804f80a600d2012c04f139e009432c803500fa254c04189ed148212143a54025806a0094041c94d008234b401e407d80fa0a34176407d8f3e230c4fb810d041d013e18788d30f9221fa021c07d000600fc273877900ea010c01781df009e00f421a87110122273c2448bff05ea19ca027c4b7213205245e3404380061de402181a305be039c3df81490079010e03e8003007e01d43bc84e705aa273c2448c2905ea20b41f9404190fe010c020803d09ce19f40a48df50322254c16e815f045e273c4618217009e1f62020c0430a3a21fc33d80410ba6254c0d189910bde2432021c87f0cfa010c4d9405393da10c40cc803d028627b44e78a3d090a1db415240439b56273a016c54104c100ae27480a6804716d453084a5021e008c254803f005a00ac74680828057043c015402d951e037a011ca6100463fb432884a9007e014c649802d05ea010c0549126808713a429d87db10223fb2016c02314c21294254802d0085014e5308fed095200fc029866d0afe1a9c6e091bc80a7008c328869f176634ac89340239fda194434f8a61095200fc04b80ad0cda014c338802280a7194453080990c6e12a47f684a50cee031441280b50202014c1a58f54815b02647f685771765026653084a90ca21a7c7f684a50186253433b80ad01322ecc649819d0c12160460c40998cda0a9c00780ed013215bc41240ad8cee194453084a9094a3fb4056869f012e00fc4a6802301ea03ec153800f1faa007421f40fb94c212a401f86510d3e3fb404b87ae81eb2984254803f0ca21a7c7f680971002008a04bc6510cee15fc83d8bb3054e025a056c03f1e7a02b483d9151158e008a074cbcd097630f2031c0ff079600fa015c02b028a018c5d1402b82762ea2000c0f5127200040ea81570b6a24ec41a802b126e03a407d80d1031600fa015c5db0a3a0614015803f0006034203fc4d300fe000c03740fba22e000207ac0c5000324f432e80012266079459c893e8003000c01f80010b2e07e200bc017153503ce00b859e81e3005c14d40ed802e26c2073c01711e5039600b826c81bf005c8d940dd802e0aea06bc0170b29031e00b8a8c8177005c55a40b5802e22d2056c017229d02ae00b8296814f005c7ba409d802e070a04bc017068d022e00b8b8880e3005c797404f802e3dda025c0171ecd012600b868a801f005c31d400395123c8400180ad009200d400180ad001e00f4872843100950126038804906d2242474f88f68097242c4e584f713e900de00b8b2c801f43940074025922227b420889ce801f00945b684a306c21d9c00189590b6e00dc0258fe5100a003a025c113092d00de2f381a0804b0d84185400f81560b4c007401f8552149a00cc01716a1) (ReplayFast.packedGroup 6 0x12ec5e740438026298425684e90f16010c08380708063004c0878a0100161a04530803107862852018c00b0d0619dc6c280310087004c0878a008063156c0408dc111ad004e0058a61012e02a40058a61012e19b433582cb010e114c22684a700262ddc6b4809b025e41dc5648031019202dc06581f103ea2be4007859b06962672009c00b14c2129c04b82cb03ba004c1028f73064e07c40cd40138016005c0438a61012e19b433582cb03ba002c253917508ae11340098a5f15e20cec746803d018203340258051026a028c0628042809728ac025809d034d004e0059175010a180c04a8103001e077c009854d017202f40518e5b1806033c73340bd8aa608a433f40b980ea2e4a054c66d1009012e57f804b1469025e1fa800a810f002c2da800b14c2129c338800b14c2129c04b866b010d025e0058a61094e025c3448d85017202a40658a5f083600f41588072812f002c53084a7012e1baa05cc09701e202a603580a9015a3c2a054c0a9016b024c04c8c4880d701ac05780a101ce30ea035c06b188a03ac62740ad9e2a036462f40a9987e080410382091d16395c8538eb8812f28bc50c80a1144902560808a2e80e701cc0468095012e024c04fc10b17a5025e78184bb1ba5025605780a101d1023604680af0142310a046cc5d01263c22039c105022202c4089406b8162033c780405b8ab2112a028c0511b6221ea028c4fb00a1014e2da800a80a313c4430403994c2002a017c5c1001500b67898f1d018e3172015c0c5001500962e989cc80330774005c00b209e00ba008ca5f0079002e00c80110056002c07e867e801700ac00b8d8b00160f4c02d80f3097a185c2198695012d002e01784eb00160a2a00cc00b002200ac00b802505de0232008c02f000600940518019002e0094008802e8033002c00b802f0006009400c809f012e3e14016814b012a014407980ee80330b9c005802f0002005c0128f85005a052c0288d7d016900467c282db005a052c0a480508017005c005801900a600bc00180110071014e08a800b005e00ac0a4815f01aa4122028c0bd00a1002e017800b209e000c035865b06ea00e601680250072014a035c06b005a362c1e9805b005603dc0798f2280d700bc005904f00720094001805381462b2a028c4eb014e016c004805b007b029c029402f821200bc00b80a9007a009402880732156030a028c03d004a176c0168051031e367a028c0a901720064017803d004a19f407d82e700ee426c225402f815200f401285df00a202b4070802f00d5038601285df0cfa009403b8f8b00d5030e03b87b4817302a401e80250bbe02b403b806b005e1ed2054c03d004a176c0a9802c80a300f401285db029600b201ec011023e005c06181210022005c08f80b9005a177405480c302fa16bc09180e1012a02d409c82e721b20b6c02c80510079048e0088017023e030c33e84790245030e06180970ed20002091c0170ea604860108073065a034208fc0b9005a177400c8011015302a40358aa9015904763b98be901be2f9203eca5f067601f208bc6370c5a166420e8526822b016c6c541139bca3c7c25d8f1a821b2e8c6ab80ab1a95042e62984bb18b903e607c8b8e821300ac33f410787ea298433681c6820b319444b8bd68207040c70b8e2701562fa2081c103019e039c5f7410397ca02bc70d4101943a039c51240ff9a4202ac1d84053809a014a07bc105018503d6053804d08b503ce07a809509de025a077c0671f6500f60a1803c807f0de401f40ed86f600fa075c38d007d039e1cb803e81bf0e5401f40d9872600fa067c399007d031e1ce803e81630e9401f40af875e00fa055c39f007d02961cd803e80eb01d401f40a38b5200fa050c3a3007d02661c8803e81270ea401f408f892a00fa03cc3ad007d01b6244803e80cf120401f4065896e146a01ec4cb00790186266803c80bf133c01e405b87ce00f202bc5070079014621e803c809b138c01e40418cf600f200ac38d002900ee01d89b4802b036400a402b8082013426c803d0082155c028800307c610d43888f71007e134c01582d10f16015a015c4d9007a01042ab805100060f8c21a87111ee200fc269878b00560b5402bc7dd0d4e104c6f0402b89a60144001878b086a19ec05581e300820f8c3888f710f8600fc015890d057200e423481eb0c260dbc2c880c680a30104026805700a200b202bc0af01fd014602880ff0082150c26f805701a203ec16d815922a9015e33d830f0056243402b85e30b95015e056802b01a1014602080ff129a137c03940418082413c0374041804a01bc076867d000600fc2d481d51f0a159c3a7802c806f043c0d2850519fd00d6703866d1c3100ce081803e8037077c334809300262e4c1008d04802f1e0c01990e503521e240148677035e005c00c801b0dd6019a00dc68904863e9400d841707f1006e2c285130f86006a00bd0e5035e17dc107878304de005c18d860b0b5e00e40ef868900660a54077803f0cee1b8c0798164802f43940d7820f0f0609bc3c485f7005219dc375801700b61b2c0938ff5082e383401684ab1d4e077c01c8e40802f00a400b820f0f0609bc3c48f79052900ce2fb860f0bee023c305873f1f42439410781a90f1200a433b826f01d6033c20d80330dd600dc25583f100c500ce13782470636)))) (q (q (ReplayFast.packedGroup 6 0x3192025c51d010e02fc00040479c4a38ac0508e128067135428e80c700aa03c2013c03908a600c48ba844d01120024019851d04be01cc02380910182044c20e807b004e01fc18381e30301011e28e825f0206031c277804b0286431a019c51d00e60f4c52f803322ea040c79280c68067297c0398061008e1ea2004c03900e6002401e8a5f008a022401981030a3a2cec0634009814e013401c80730a3a002428e8045007201cc044804d014e027c03084571b660fbc04540098c66002204fc41b14be002204bcf5f009d022628e806480e301c40fe408389ce022429f407f816a025a00fc01f012d01f60a7809680e7027c04b402d81e6021c016404380ca010c079401980a60062030c3cd00c50066032802b0072030c00c80ef0a6614d46e0807314be01fc03e806080ff00e4039808300fe2bc2041c039018603bc0398a5f1b8214d4299806180c205e4158407f81d20f22039c0c301de00646e0810f010601c603880e7015e2e7a038cba9019e3542035c0e701563172025c04b00e63c7c0558f1280cf033405e8020805300a4072807112f6220200ac10f039e0054037802b00ca089c0ef8ced05de03f200ac09700ce03ec04b8067002a01ac14281cf044e043c01581df1a0e041c04b81cf09be332c23b809f0106112c0508d1080d7025c08580b900d6137c06b80a5010a02b4038c07f00e1035e5548000815b00ac054406b817208440004063812e018c04f806b0159031e00081910211022e07f8cea80e7012c06780af1e1e3c6425d8dd880c301cc0304037811600dc03c80df1861022e61a8eef018e3bda01bcc37019e3bc2005c5a3006e01e4067800a805b00b40458c4d01be3182045c079019e3c5a043c4ef09f6017201ac039012e021c01a806701061de4512810b013e115c22780ad0116115405a81170121022e52f808b01ba0f14065803d01f201ca056c0ad022902d615480d6815b02d40564115987e3c2c0558efa817715ac05d4035821e020a005c035001500de08e800a800b001401b4113800a2bb2088cddd001504360df800a821700144c14109800a2222083c0051ff1041600286a48203001431240fd800a141207dd11f001503de466800a81e7419400540f1800a204a077c799001503a6002917281cb3ccc00540e19fd2002a06dd081001503660028fb081ab3e6c00540d1800a0b82066c4a900150326337800a818b195400540c38ca6002a05ec4a7001502e600280d0816f00143d340b3800a252a054c005107502960028838813f19b4005409d800a224a04dc00512a90226252800a810f002c04180310caa3e640874083801602042e080050016021c0418081012e008c217808900de260c04e8f9a8113002c00280db0101021e0058081018a355c0418087011211dc254806f0042271c02dc05b0cfd02260058ddd0101021e002851d034a00144208cfc810b445c005408380161c3c040c00b012e02046ab866d14c1020604180811a5e02146a280930ab62e8a042c5a301060cec83d860a8107168c6a5810d014a02646aa8c931a8902060408d45012635345d1408195ae3f8203fc00b0b461e640514067800a0b32000c0050001019600281a48067000c002800b009a029c01984590022011400c81a510260192019c00b000a129425381a5102601140338083024a00cc52f83c5007900ce00584770066168c33680350ee603647024067801600142538045094a204c0d2801100cb16d408140118dbe004202ec00b018a27bc051800b018a27bc7c2815713e501168ba87790105010e0028ac302fe0192006c4eb001900c600280450015008e0058005008a0056002800b0086008401180d1223e00c40c880148063002c062885705de06fa00ac00b0086008488f80c5002a017400280d11fce002c01881be80bb001406891550075010e002801501a214740ca804300ce043c0d284ad19fd010e021827f211d010e002815101a1008e002800b005601bc26c804109a6008c28c875915de01fc0df822705c1008e0878023002900c603680750281008e00280d1062e002c03784d304fe447c005806d0f1601d45d288d11731005600a802300dd005600a82350015008e002800b01a2008c4cf85d310a1006e00b899e802b004c7db899a8027055c0054005801629840098477012e19b41658043222e001406280150f6a00840188b3b1332326408d899a802b002c00280c500ba0212002c00b00360054002816d0061006e0058089051e03140028081010e004c021911700de26642ac867e800b002c00a8089051e031404b801b05963a4c535831f0656010c53083bd10de004c0878aa9016600146858d0f1a0a34340438ced02d2099419a865e802b002c044828f018a006c535804314c20ef443791170026043c8d480051a1e005468640318016005c02191170026008404b82cb10ba23c4208899e80370d3400d80890016025c1658a610cda00c433590a701ca10b40c6809b0016004c021911700de298404ec4770889026e00580130086445c037809705960a3c3bd83870cfd006e00580130086445c04b810f14c219b4044832b018a0a3c00d40898dea002a021c0430015021e005809703be004c0878a610cda3442042c00b14c211dc3da808080bb0174005408180260222038c0770375012e082804b01ce027a025cc4d188e) (ReplayFast.packedGroup 5 0x3e0cb84f50a510026004801a800f003c003401b800a00e400b80cd002a21a400e8aa910f5005600280cd002a00ac0118013003600943d2867e804b001481b8690803700ac4318ff310c90056002807300ce2cec00a400580560012001c0030035008600180208047000c037401f8006266200ec00310b900560018850801b000c4dc4007800600ea002c0030046005401880c5021e0014274878b0102001c05887b4800f137c0008009174a01cc00c8fcb00510016001810f000e008c0008015002e00147be806500e6340c006801d0f6a22040498008801b003443a401d9a062d7c3da805901261e2c5c8401588ee00e2003c0030032014c01c801509d2184c8de855b021e001c0308095104a01248808071021a089c06840079d1a001a00ac0030046000c037803908ee004c02980190023016c884800b8006043c0808d028003000c05c800b0186014c0648477000201dc05181c48003000c05c8085000201bc3a9400b8016005c04d400b8152000c05c8019018602dc0298015001613a4309860b237a06cc2c280f700ad002e00180b30172030c00580530032004408780fd04f605040578d02802b000c00a809c8023038401780b316760002007c9d1155227ba006c0750011002e23b80d5011d00260c881408007005c001800900620314006804d014e011400c808300ba002c064800f00c6115c00884ed003e01c4430801d0149007e5bb81892122017a00ec64b05ce1a52008c0c50192011403184570106013c0a18b7700e242dc052400f814e013452f809f0079002e004801901060174018800d008a029c0268041018a01cc07a84590176004401a800b01c6003c06c9107006e0b9c1798001014a01d403682c71782312c0e681d3007e03b408c400f809a029c0398ab7012e03d2006c0430012020c006808700a20094000400d8106003412f8e25001e009c709807300d202c427580d317d5003e041800d04be38948ba800f17da01cc03c8e28801f00c48ba80090106017406280c901b6115c007808700a20004173807d014600ac4e3400fa2ea097c02e8a2b001e2bc403f801d022600041738816801f003c0358f13015e3132007cf1f18ca033c78c400d8062002412f805d018a031c043800d22ea28ac02980c901b60074062801f001e2e042a680fd020a028c7c2401d88ee0ddc159400d80620314013807309d6034c006802d08b2024400e86390b0e032c089878e804f009c78f8f09011a02646a68f12804f009c050808d01ce353477f40279e1a02c40758c651a9a3c62004c51d011200e4039800904be009c0258047006600ac07e80a303aa3c3473580b10382)) (q (ReplayFast.packedGroup 2 0x2140118fb68007001c0098017000608344ea4009800a005408840078056001400b8085000e00140158001010a008c0888009002a003c00582091b5642c44e3400f800a00ac00080850046044423b8021001e007a005c005005600bc042801300460064005867e8013001400484770221002601580090001) (q (ReplayFast.packedGroup 1 0x4c0428023022211dc00c80110041000e0028017010a008c001887b004236ac4e64003800a004c00b80850046000c00588851b560032005c005000e) (ReplayFast.packedGroup 0 0x3001200140158007000200bc0cb9010800f00ac0028007005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34300 : (runProg 6 (evenMask 217) (s34300,get4 s34300 0) p34300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h115 h120 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u154 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s34300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z980 20),(R Z5960 u10 10),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1981 7),Z6803,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u115 Z2862 115),Z7442,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4893 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1183 20),Z6188,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2247,(R (R Z6896 u10 10) u104 104),Z2247,Z2247⟩,⟨(R u126 Z3198 126),(R Z7594 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5482,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1598,(R Z6432 u104 104),Z1598,Z1598⟩,⟨Z2427,(R Z7079 u10 10),Z2427,Z2427⟩,⟨Z3635,Z7801,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),Z5687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u51 51),Z6708,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2646 115),Z7211,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4780 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u93 93),Z6008,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2024 u104 104),(R Z6840 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2951 121),Z7477,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z5268 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1361,(R Z6256 u28 28),Z1361,Z1361⟩,⟨Z2264,Z6965,Z2264,Z2264⟩,⟨(R Z3261 u128 128),Z7654,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z514,Z5592,Z514,Z514⟩,⟨Z1638,Z6492,Z1638,Z1638⟩,⟨Z2461,(R Z7104 u10 10),Z2461,Z2461⟩,⟨Z3694,Z7849,Z3694,Z3694⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5761,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1829,(R Z6742 u10 10),Z1829,Z1829⟩,⟨(R u115 Z2665 115),Z7276,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4837 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,(R Z6064 u28 28),Z1110,Z1110⟩,⟨Z2136,Z6859,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7508,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5297,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,Z6316,Z1389,Z1389⟩,⟨(R (R Z2319 u61 61) u173 173),(R Z7041 u10 10),(R (R Z2319 u61 61) u173 173),(R (R Z2319 u61 61) u173 173)⟩,⟨Z3380,Z7721,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z5625,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u65 Z1695 65),(R (R Z6552 u28 28) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7143 u10 10),Z2507,Z2507⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R Z5792 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z6760,Z1858,Z1858⟩,⟨(R u120 Z2709 120),Z7326,(R u120 Z2709 120),(R u120 Z2709 120)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6124 u10 10),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6878,Z2188,Z2188⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7555,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),Z5452,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z6376,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u126 Z2377 126),(R Z7059 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,(R Z7757 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u30 30) u142 142),Z5665,(R (R (R u14 (R Z678 u10 10) 14) u30 30) u142 142),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u142 142)⟩,⟨(R u102 Z1749 102),Z6638,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2582 u58 58) u178 178),Z7175,(R (R Z2582 u58 58) u178 178),(R (R Z2582 u58 58) u178 178)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z913 u84 84),Z5826,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1900 102),Z6784,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7386,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4688,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z989 20),Z5974,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1990 7),Z6812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2911 120),(R Z7447 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5212,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),Z6204,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2251,(R Z6900 u10 10),Z2251,Z2251⟩,⟨(R u126 Z3209 126),Z7602,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,Z5488,Z436,Z436⟩,⟨(R Z1603 u93 93),Z6452,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2435,(R (R Z7085 u10 10) u28 28),Z2435,Z2435⟩,⟨Z3645,(R Z7809 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),Z5694,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),Z6725,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u115 Z2651 115),Z7221,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4805 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z6016,Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z6844 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z7483,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z5273,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,Z6272,Z1369,Z1369⟩,⟨Z2285,(R Z6995 u28 28),Z2285,Z2285⟩,⟨Z3321,Z7675,Z3321,Z3321⟩⟩,⟨⟨Z531,(R Z5608 u107 107),Z531,Z531⟩,⟨Z1646,Z6512,Z1646,Z1646⟩,⟨(R (R Z2477 u64 64) u176 176),(R Z7119 u10 10),(R (R Z2477 u64 64) u176 176),(R (R Z2477 u64 64) u176 176)⟩,Z3732⟩,⟨⟨(R Z809 u76 76),Z5768,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1834,(R Z6746 u10 10),Z1834,Z1834⟩,⟨(R u20 Z2682 20),Z7281,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4843 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z6080,Z1119,Z1119⟩,⟨(R (R (R Z2161 u10 10) u58 58) u170 170),(R Z6864 u104 104),(R (R (R Z2161 u10 10) u58 58) u170 170),(R (R (R Z2161 u10 10) u58 58) u170 170)⟩,⟨(R u57 Z3022 57),Z7516,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z5309,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z6332 u104 104),Z1393,Z1393⟩,⟨Z2342,(R Z7045 u10 10),Z2342,Z2342⟩,⟨Z3386,(R (R Z7736 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z5631,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u65 Z1703 65),Z6572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z7152 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3984 u76 76)⟩,⟨⟨Z859,(R Z5798 u107 107),Z859,Z859⟩,⟨(R Z1865 u104 104),Z6767,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2735,(R Z7356 u28 28),Z2735,Z2735⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4875 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6144 u10 10),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,(R Z6884 u10 10),Z2202,Z2202⟩,⟨Z3106,Z7563,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z362 71),Z5466,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1558,Z6386,Z1558,Z1558⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7064 u10 10),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3521,(R (R Z7761 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z5671,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z6650,Z1753,Z1753⟩,⟨Z2590,Z7189,Z2590,Z2590⟩,(R Z4035 u76 76)⟩,⟨⟨Z917,Z5837,Z917,Z917⟩,⟨Z1911,(R Z6788 u104 104),Z1911,Z1911⟩,⟨(R Z2849 u56 56),Z7405,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4720,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1028 29),Z5984,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1996 7),(R Z6819 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7461,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5237,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),Z6224,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2255,Z6919,Z2255,Z2255⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7621,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5497,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,Z6464,Z1614,Z1614⟩,⟨(R Z2448 u107 107),(R Z7093 u10 10),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3661,(R Z7823 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u14 Z770 14),Z5704,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1821,(R Z6733 u10 10),Z1821,Z1821⟩,⟨(R u115 Z2657 115),Z7232,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4826 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z6028,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),(R Z7491 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5279 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,Z6288,Z1374,Z1374⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7022 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3352,(R Z7695 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5615,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1658 u128 128),Z6532,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2484,(R Z7126 u10 10),Z2484,Z2484⟩,Z3817⟩,⟨⟨(R u1 Z817 1),Z5775,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z6750,Z1838,Z1838⟩,⟨(R u115 Z2694 115),(R Z7297 u28 28),(R u115 Z2694 115),(R u115 Z2694 115)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4859 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),Z6094,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,Z6868,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z7529 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,Z5436,Z334,Z334⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6348,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R Z7049 u10 10),Z2347,Z2347⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5637,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1734 u38 38),Z6592,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7156 u10 10),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z5806 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1870 u104 104),Z6773,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,Z7371,Z2764,Z2764⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4881 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1165 71),(R Z6160 u10 10),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,(R Z6888 u10 10),Z2209,Z2209⟩,⟨(R Z3119 u128 128),(R Z7578 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z5472,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u29 Z1566 29),Z6404,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2404,(R Z7070 u10 10),Z2404,Z2404⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5676 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1757 102),Z6668,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2610,Z7196,Z2610,Z2610⟩,(R Z4046 u76 76)⟩,⟨⟨(R u115 Z958 115),Z5848,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u102 Z1968 102),Z6794,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 Z2853 120),(R Z7413 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4772 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,Z6000,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z6829 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7470,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z261 14),(R Z5249 u107 107),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u121 Z1277 121),Z6240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6940,Z2259,Z2259⟩,⟨Z3257,Z7630,Z3257,Z3257⟩⟩,⟨⟨Z497,Z5508,Z497,Z497⟩,⟨Z1633,(R Z6474 u104 104),Z1633,Z1633⟩,⟨(R Z2452 u107 107),(R Z7098 u10 10),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3689,Z7830,Z3689,Z3689⟩⟩,⟨⟨Z778,(R Z5755 u107 107),Z778,Z778⟩,⟨Z1825,(R (R Z6738 u10 10) u28 28),Z1825,Z1825⟩,⟨(R u115 Z2661 115),(R Z7254 u28 28),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4362⟩⟩,⟨⟨⟨Z35,(R Z4831 u76 76),Z35,Z35⟩,⟨Z1104,Z6046,Z1104,Z1104⟩,⟨(R u121 Z2119 121),Z6853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7498,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5291,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1381,Z6304,Z1381,Z1381⟩,⟨Z2304,(R Z7037 u10 10),Z2304,Z2304⟩,⟨Z3372,(R Z7707 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z5619 u107 107),Z555,Z555⟩,⟨(R u1 Z1672 1),(R Z6544 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u128 128),(R (R (R Z7132 u10 10) u28 28) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3824⟩,⟨⟨(R u65 Z843 65),Z5785,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z6755,Z1848,Z1848⟩,⟨(R u115 Z2700 115),(R Z7310 u28 28),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4864 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z6112 u10 10),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6873,Z2183,Z2183⟩,⟨(R u121 Z3057 121),(R Z7547 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5444,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R Z6362 u28 28),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7055 u10 10),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z656 14),Z5649,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1740,Z6622,Z1740,Z1740⟩,⟨Z2572,(R (R Z7166 u10 10) u104 104),Z2572,Z2572⟩,(R Z4012 u76 76)⟩,⟨⟨Z897,Z5817,Z897,Z897⟩,⟨(R Z1894 u38 38),Z6779,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2770 u118 118),Z7381,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4887 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z6172,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z6892 u10 10),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5477 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1586,Z6416,Z1586,Z1586⟩,⟨Z2411,(R Z7075 u10 10),Z2411,Z2411⟩,⟨Z3611,Z7794,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),Z5681,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1767,(R Z6682 u104 104),Z1767,Z1767⟩,⟨(R u115 Z2642 115),Z7203,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z4224⟩,⟨⟨(R u20 Z973 20),Z5862,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6799,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u120 (R u115 Z2857 115) 120),Z7420,(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z982 20),Z5964,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1984 7),Z6804,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u115 Z2863 115),(R Z7444 u28 28),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4899 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),Z6192,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2248,(R Z6897 u10 10),Z2248,Z2248⟩,⟨(R u126 Z3199 126),(R Z7595 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5484,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1600 u93 93),Z6440,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,(R Z7080 u10 10),Z2429,Z2429⟩,⟨Z3641,(R Z7803 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z745 71),Z5689,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u51 51),(R Z6713 u10 10),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2647 115),Z7213,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4782 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u93 93),(R Z6010 u104 104),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2052 u38 38),(R Z6841 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2952 121),Z7478,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z292 102),Z5269,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z6260,(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R (R Z1363 u25 25) u28 28) u155 155)⟩,⟨Z2279,(R Z6972 u28 28),Z2279,Z2279⟩,⟨Z3317,Z7661,Z3317,Z3317⟩⟩,⟨⟨Z515,Z5594,Z515,Z515⟩,⟨Z1640,Z6500,Z1640,Z1640⟩,⟨Z2463,(R Z7105 u10 10),Z2463,Z2463⟩,Z3696⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5762,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1830,(R (R Z6743 u10 10) u104 104),Z1830,Z1830⟩,⟨Z2666,(R Z7278 u104 104),Z2666,Z2666⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4839 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z6068,Z1113,Z1113⟩,⟨(R (R Z2157 u58 58) u170 170),Z6860,(R (R Z2157 u58 58) u170 170),(R (R Z2157 u58 58) u170 170)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z5301,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z6324,Z1390,Z1390⟩,⟨Z2332,(R Z7042 u10 10),Z2332,Z2332⟩,⟨Z3382,Z7722,Z3382,Z3382⟩⟩,⟨⟨Z599,Z5626,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6554 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z7145 u10 10),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5794 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z6761,Z1859,Z1859⟩,⟨Z2719,(R Z7333 u28 28),Z2719,Z2719⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4870 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z6130 u10 10) u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z6879,Z2194,Z2194⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7556,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z343 7),Z5453,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6380,Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z7061 u10 10),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7758 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z705,Z5666,Z705,Z705⟩,⟨(R u102 Z1750 102),Z6644,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2584 u58 58) u178 178),(R Z7178 u28 28),(R (R Z2584 u58 58) u178 178),(R (R Z2584 u58 58) u178 178)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5827,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z6785,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2825,Z7387,Z2825,Z2825⟩,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),Z5976,(R (R (R u20 Z991 20) u28 28) u148 148),(R (R (R u20 Z991 20) u28 28) u148 148)⟩,⟨(R u7 Z1992 7),(R Z6813 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7449 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5216,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),Z6208,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2252,Z6901,Z2252,Z2252⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7607 u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5492,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1604,(R Z6454 u28 28),Z1604,Z1604⟩,⟨Z2437,(R Z7086 u10 10),Z2437,Z2437⟩,⟨Z3647,(R Z7810 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),Z5696,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6728,Z1818,Z1818⟩,⟨(R u115 Z2652 115),Z7224,(R u115 Z2652 115),(R u115 Z2652 115)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4807 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z6020,Z1079,Z1079⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6845 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2956 121),Z7486,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z5275,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1370,(R Z6276 u104 104),Z1370,Z1370⟩,⟨(R Z2289 u107 107),Z7003,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z5610,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1649,(R Z6516 u104 104),Z1649,Z1649⟩,⟨(R (R Z2478 u64 64) u176 176),(R Z7121 u10 10),(R (R Z2478 u64 64) u176 176),(R (R Z2478 u64 64) u176 176)⟩,Z3754⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5770,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1835,(R Z6747 u10 10),Z1835,Z1835⟩,⟨(R u20 Z2686 20),Z7282,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4845 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R Z6082 u104 104),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2162 u10 10) u58 58) u170 170),Z6865,(R (R (R Z2162 u10 10) u58 58) u170 170),(R (R (R Z2162 u10 10) u58 58) u170 170)⟩,⟨(R u57 Z3030 57),(R Z7524 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),Z5312,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,Z6336,Z1427,Z1427⟩,⟨Z2344,(R Z7046 u10 10),Z2344,Z2344⟩,⟨Z3388,(R Z7737 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z638,Z5632,Z638,Z638⟩,⟨(R u65 Z1704 65),Z6576,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R (R Z7153 u10 10) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3990 u76 76)⟩,⟨⟨Z864,(R Z5800 u107 107),Z864,Z864⟩,⟨(R Z1866 u104 104),Z6770,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2741 u61 61) u181 181),(R Z7358 u28 28),(R (R Z2741 u61 61) u181 181),(R (R Z2741 u61 61) u181 181)⟩,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4876 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6148 u10 10),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z6885 u10 10),Z2204,Z2204⟩,⟨Z3107,Z7564,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),Z5467,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,Z6392,Z1560,Z1560⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7066 u10 10),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3524,(R Z7763 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z5672 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z6652,Z1754,Z1754⟩,⟨Z2602,Z7190,Z2602,Z2602⟩,(R Z4036 u76 76)⟩,⟨⟨(R u20 Z919 20),Z5839,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1923,Z6789,Z1923,Z1923⟩,⟨(R (R Z2850 u51 51) u56 56),Z7407,(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1032 29),Z5988,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1997 7),Z6822,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7465,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5241,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),Z6228,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,(R Z6922 u28 28),Z2256,Z2256⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7622,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z5498,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6466,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2449 u107 107),(R Z7095 u10 10),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3663,(R Z7824 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u14 Z771 14),Z5707,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1822,(R Z6734 u10 10),Z1822,Z1822⟩,⟨(R u115 Z2658 115),Z7242,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4828 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u150 150),(R Z6030 u10 10),(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨(R u57 Z2095 57),Z6850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),Z7494,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5283 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z6292,Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u107 107),Z7023,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3353,(R Z7696 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),Z5616,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1659,(R Z6534 u28 28),Z1659,Z1659⟩,⟨Z2487,(R (R Z7129 u10 10) u28 28),Z2487,Z2487⟩,Z3818⟩,⟨⟨(R u1 Z823 1),Z5777,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u164 164),Z6751,(R Z1844 u164 164),(R Z1844 u164 164)⟩,⟨(R u115 Z2695 115),Z7301,(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4860 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),Z6100,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2173,(R Z6869 u104 104),Z2173,Z2173⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7533,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5437,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6352,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,(R Z7050 u10 10),Z2348,Z2348⟩,⟨Z3425,(R (R Z7743 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5641,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1735 u38 38),Z6596,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2550 121),(R Z7157 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z5812 u107 107),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1871,(R Z6774 u104 104),Z1871,Z1871⟩,⟨(R Z2766 u118 118),(R Z7372 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4882 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1167 71),(R Z6162 u10 10),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u171 171),(R Z6889 u10 10),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R Z3120 u128 128),Z7582,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R Z5473 u107 107),Z387,Z387⟩,⟨(R u29 Z1568 29),Z6408,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2406,(R Z7071 u10 10),Z2406,Z2406⟩,⟨Z3551,(R Z7782 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z5678 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z6672,Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z7198,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4048 u76 76)⟩,⟨⟨(R u115 Z961 115),Z5849,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6796 u28 28),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u120 Z2854 120),Z7416,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4774 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,Z6002,Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),Z7472,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u14 Z264 14),Z5252,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6244,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2260,Z6948,Z2260,Z2260⟩,⟨(R Z3258 u128 128),(R Z7633 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z500,Z5588,Z500,Z500⟩,⟨Z1634,(R Z6476 u104 104),Z1634,Z1634⟩,⟨(R Z2453 u107 107),(R Z7100 u10 10),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3690,(R Z7835 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z783,(R Z5757 u107 107),Z783,Z783⟩,⟨Z1826,(R Z6739 u10 10),Z1826,Z1826⟩,⟨(R u115 Z2662 115),(R Z7255 u28 28),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4832 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z6048,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z7501,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5292,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z6308,Z1384,Z1384⟩,⟨Z2310,(R Z7038 u10 10),Z2310,Z2310⟩,⟨Z3373,Z7712,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z5621 u107 107),Z564,Z564⟩,⟨(R u65 Z1689 65),(R Z6546 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7133 u10 10) u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),Z5788,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,Z6756,Z1852,Z1852⟩,⟨(R u120 Z2703 120),Z7311,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z4506⟩⟩,⟨⟨⟨Z88,(R Z4866 u76 76),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z6114 u10 10),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z6874 u104 104),Z2185,Z2185⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7550,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5445 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R Z6364 u28 28),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R u62 Z2360 62),(R Z7056 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R Z7751 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z661 14),Z5652,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u102 Z1743 102),Z6632,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2573,(R Z7167 u10 10),Z2573,Z2573⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z909,Z5819,Z909,Z909⟩,⟨(R Z1895 u38 38),Z6780,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 Z2777 62),(R Z7383 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4888 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),Z6176,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R Z6893 u10 10),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5479 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,Z6424,Z1588,Z1588⟩,⟨Z2413,(R Z7076 u10 10),Z2413,Z2413⟩,⟨Z3613,(R Z7798 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),Z5683,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1770,(R Z6684 u104 104),Z1770,Z1770⟩,⟨(R u115 Z2643 115),Z7204,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z4228⟩,⟨⟨(R u20 Z974 20),Z5871,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6800,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u120 (R u115 Z2858 115) 120),Z7421,(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z983 20),Z5968,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,(R Z7445 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z194,(R Z4900 u76 76),Z194,Z194⟩,⟨(R u20 Z1193 20),(R Z6196 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2249,(R Z6898 u10 10),Z2249,Z2249⟩,⟨(R u126 Z3205 126),(R Z7596 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u93 93),Z6444,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,(R Z7082 u10 10),Z2430,Z2430⟩,⟨Z3642,Z7806,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),Z5691,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u115 Z1794 115),Z6715,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 Z2648 115),Z7216,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4803 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u93 93),(R Z6012 u104 104),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6842 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2953 121),(R Z7480 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u78 78),Z5270,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),Z6264,(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R (R Z1364 u25 25) u28 28) u155 155)⟩,⟨Z2280,Z6976,Z2280,Z2280⟩,⟨Z3318,(R Z7673 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z518,Z5596,Z518,Z518⟩,⟨Z1643,Z6508,Z1643,Z1643⟩,⟨Z2472,(R Z7112 u10 10),Z2472,Z2472⟩,Z3725⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5766,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1831,(R Z6744 u10 10),Z1831,Z1831⟩,⟨Z2680,Z7279,Z2680,Z2680⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4840 u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6074,Z1114,Z1114⟩,⟨(R (R (R Z2159 u10 10) u58 58) u170 170),Z6861,(R (R (R Z2159 u10 10) u58 58) u170 170),(R (R (R Z2159 u10 10) u58 58) u170 170)⟩,⟨(R u57 Z3019 57),Z7513,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z5302,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z6326,Z1391,Z1391⟩,⟨Z2334,(R (R Z7043 u10 10) u28 28),Z2334,Z2334⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u29 (R u14 Z602 14) 29),Z5628,(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z602 14) 29)⟩,⟨(R u65 Z1700 65),(R Z6560 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R (R Z7147 u10 10) u104 104),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3942⟩,⟨⟨(R u65 Z854 65),(R Z5795 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z6762,Z1860,Z1860⟩,⟨Z2729,Z7337,Z2729,Z2729⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4872 u76 76) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z6132 u10 10) u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6881,Z2196,Z2196⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7557 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5464 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1554 29),(R Z6382 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7062 u10 10),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3517,(R (R Z7759 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),Z5668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1751 102),Z6646,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2585 u58 58) u178 178),Z7182,(R (R Z2585 u58 58) u178 178),(R (R Z2585 u58 58) u178 178)⟩,(R Z4027 u76 76)⟩,⟨⟨(R Z915 u90 90),Z5833,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1903 102),Z6786,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2840,(R Z7390 u104 104),Z2840,Z2840⟩,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5980,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7450 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5218,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z6212,Z1222,Z1222⟩,⟨Z2253,Z6902,Z2253,Z2253⟩,⟨Z3211,(R Z7618 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5493,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1605 u93 93),(R Z6456 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,(R Z7088 u10 10),Z2441,Z2441⟩,⟨Z3649,Z7815,Z3649,Z3649⟩⟩,⟨⟨Z754,Z5697,Z754,Z754⟩,⟨Z1819,(R Z6731 u10 10),Z1819,Z1819⟩,⟨(R u115 Z2655 115),Z7225,(R u115 Z2655 115),(R u115 Z2655 115)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4809 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z6022,Z1082,Z1082⟩,⟨Z2083,(R Z6846 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z7489,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z5276,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,Z6280,Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u107 107),Z7010,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3328,(R Z7688 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5611,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1654 u128 128),Z6524,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2480 u64 64) u176 176),(R Z7122 u10 10),(R (R Z2480 u64 64) u176 176),(R (R Z2480 u64 64) u176 176)⟩,Z3756⟩,⟨⟨Z811,Z5772,Z811,Z811⟩,⟨Z1836,Z6748,Z1836,Z1836⟩,⟨(R (R Z2687 u51 51) u56 56),(R Z7283 u104 104),(R (R Z2687 u51 51) u56 56),(R (R Z2687 u51 51) u56 56)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4847 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R Z6084 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2164,Z6866,Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z7525 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6340,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2345,(R Z7047 u10 10),Z2345,Z2345⟩,⟨Z3390,(R Z7738 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5634,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7154 u10 10),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5801 u107 107),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1867 u104 104),Z6771,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2757,(R Z7359 u28 28),Z2757,Z2757⟩,Z4586⟩⟩,⟨⟨⟨Z141,(R Z4877 u76 76),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z6152 u10 10) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z6886 u10 10),Z2207,Z2207⟩,⟨Z3117,(R Z7568 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z365 71),Z5469,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u29 Z1564 29),Z6396,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2401,(R Z7068 u10 10),Z2401,Z2401⟩,⟨Z3525,(R Z7765 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),(R Z5673 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1755 102),(R Z6656 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2607 u118 118),(R Z7192 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u20 Z922 20),Z5841,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1955 102),Z6790,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2851 u51 51),Z7409,(R Z2851 u51 51),(R Z2851 u51 51)⟩,Z4633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u29 Z1038 29),(R Z5992 u28 28),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2016 71),Z6823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7466,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5245,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z6232,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,Z6923,Z2257,Z2257⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7623 u104 104),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z5504,Z493,Z493⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6468,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2450 u107 107),(R Z7096 u10 10),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3665,(R Z7825 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u14 Z774 14),(R Z5753 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1823,(R Z6735 u10 10),Z1823,Z1823⟩,⟨(R u115 Z2659 115),(R Z7251 u28 28),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4829 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u150 150),(R Z6032 u10 10),(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6851 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z7495,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z5285,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,Z6296,Z1376,Z1376⟩,⟨(R Z2294 u76 76),Z7025,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3355,Z7699,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z5617 u107 107),Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z6536 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R (R Z7130 u10 10) u28 28),Z2493,Z2493⟩,Z3821⟩,⟨⟨(R u1 Z827 1),Z5778,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,Z6752,Z1846,Z1846⟩,⟨(R u120 (R u115 Z2697 115) 120),Z7307,(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4861 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z6104 u10 10),Z1129,Z1129⟩,⟨Z2175,Z6871,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z7539,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5439,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6356,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z7051 u10 10),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z7746 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),Z5642,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1738 u38 38),Z6600,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2551 121),(R (R Z7163 u10 10) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5813 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1885,Z6776,Z1885,Z1885⟩,⟨(R Z2767 u118 118),Z7375,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4883 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1169 71),(R Z6164 u10 10),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u171 171),(R Z6890 u10 10),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R Z3123 u128 128),(R Z7588 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5474 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,(R Z6410 u28 28),Z1578,Z1578⟩,⟨Z2407,(R (R Z7072 u10 10) u28 28),Z2407,Z2407⟩,⟨Z3609,Z7784,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z5679 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z6674 u104 104),Z1762,Z1762⟩,⟨(R Z2612 u118 118),Z7200,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z4196⟩,⟨⟨(R Z964 u84 84),Z5852,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6797,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u120 Z2855 120),Z7417,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4776 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),Z6004,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),Z6833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z7474 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u38 38),Z5254,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨Z2261,Z6953,Z2261,Z2261⟩,⟨(R Z3259 u128 128),Z7637,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z503,(R Z5589 u107 107),Z503,Z503⟩,⟨Z1635,Z6484,Z1635,Z1635⟩,⟨Z2454,(R Z7101 u10 10),Z2454,Z2454⟩,⟨Z3691,(R Z7843 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z794,(R Z5759 u107 107),Z794,Z794⟩,⟨Z1827,(R Z6740 u10 10),Z1827,Z1827⟩,⟨(R u115 Z2663 115),Z7259,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4834 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z6052,Z1107,Z1107⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7503,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z5294,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,(R Z6310 u28 28),Z1386,Z1386⟩,⟨(R (R Z2316 u61 61) u173 173),(R Z7039 u10 10),(R (R Z2316 u61 61) u173 173),(R (R Z2316 u61 61) u173 173)⟩,⟨Z3375,(R Z7718 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z5623 u107 107),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u65 Z1692 65),(R Z6548 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7134 u10 10) u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3854⟩,⟨⟨(R u65 Z847 65),(R Z5789 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z6757,Z1853,Z1853⟩,⟨(R u120 Z2704 120),Z7314,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4867 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6116 u10 10),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6875 u104 104),Z2186,Z2186⟩,⟨Z3071,(R Z7552 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z5447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),Z6368,(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7057 u10 10),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3472,(R (R Z7754 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u30 30) u142 142),(R Z5663 u107 107),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u142 142),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u142 142)⟩,⟨(R u102 Z1744 102),(R Z6634 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2576,(R Z7170 u10 10),Z2576,Z2576⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5821,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z6782,Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z7384,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4890 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),Z6180,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z6894 u10 10),Z2245,Z2245⟩,⟨(R u62 Z3191 62),(R (R Z7592 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5480 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1589,Z6426,Z1589,Z1589⟩,⟨Z2423,(R (R Z7077 u10 10) u104 104),Z2423,Z2423⟩,⟨Z3632,Z7799,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),Z5685,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z6688 u104 104),Z1787,Z1787⟩,⟨(R u115 Z2644 115),(R Z7205 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z4230⟩,⟨⟨(R u20 Z976 20),Z5954,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6801 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u120 Z2859 120),Z7428,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z986 20),Z5972,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1987 7),Z6811,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u115 Z2868 115),(R Z7446 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4903 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),Z6200,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R Z6899 u10 10),Z2250,Z2250⟩,⟨(R u126 Z3206 126),Z7599,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u93 93),Z6448,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2431,(R Z7084 u10 10),Z2431,Z2431⟩,⟨Z3644,(R Z7808 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),Z5692,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u115 Z1797 115),Z6724,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2649 115),(R Z7217 u28 28),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4804 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z6014,Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z6843 u28 28) u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2954 121),(R Z7481 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),Z5271,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1368,Z6268,Z1368,Z1368⟩,⟨Z2282,Z6986,Z2282,Z2282⟩,⟨Z3319,Z7674,Z3319,Z3319⟩⟩,⟨⟨Z519,Z5597,Z519,Z519⟩,⟨Z1644,Z6510,Z1644,Z1644⟩,⟨(R (R Z2475 u64 64) u176 176),(R (R Z7118 u10 10) u28 28),(R (R Z2475 u64 64) u176 176),(R (R Z2475 u64 64) u176 176)⟩,Z3729⟩,⟨⟨(R Z808 u78 78),Z5767,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1833,(R Z6745 u10 10),Z1833,Z1833⟩,⟨(R u20 Z2681 20),Z7280,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4842 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z6076,Z1116,Z1116⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),Z6863,(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,⟨(R u57 Z3021 57),Z7515,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),Z5308,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z6328,Z1392,Z1392⟩,⟨Z2336,(R Z7044 u10 10),Z2336,Z2336⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),Z5630,(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u65 Z1701 65),(R Z6568 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),(R Z7150 u10 10),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5796 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,Z6765,Z1864,Z1864⟩,⟨Z2731,Z7347,Z2731,Z2731⟩,Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6136 u10 10),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6882,Z2198,Z2198⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7559 u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z361 71),Z5465,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1557 29),(R Z6384 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2386 126),(R (R Z7063 u10 10) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R (R Z7760 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z5670,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z6648,Z1752,Z1752⟩,⟨(R (R Z2586 u58 58) u178 178),Z7188,(R (R Z2586 u58 58) u178 178),(R (R Z2586 u58 58) u178 178)⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5834,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),Z6787,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2848 u51 51) u56 56),Z7398,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩,(R Z4620 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1025 29),Z5982,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7455,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5221,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R Z6216 u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2254,Z6911,Z2254,Z2254⟩,⟨Z3231,Z7619,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z5495,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨Z2443,(R (R Z7090 u10 10) u104 104),Z2443,Z2443⟩,⟨Z3651,Z7821,Z3651,Z3651⟩⟩,⟨⟨Z758,Z5703,Z758,Z758⟩,⟨Z1820,(R Z6732 u10 10),Z1820,Z1820⟩,⟨(R u115 Z2656 115),(R Z7228 u28 28),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4811 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,Z6024,Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z6847 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z7490,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5277 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,Z6284,Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u107 107),Z7016,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,(R Z7691 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5613,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1656 u128 128),Z6528,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2481,(R (R Z7123 u10 10) u104 104),Z2481,Z2481⟩,Z3799⟩,⟨⟨(R u1 Z814 1),Z5773,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z6749,Z1837,Z1837⟩,⟨(R u120 (R u115 Z2693 115) 120),Z7290,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4848 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),Z6092,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2166,Z6867,Z2166,Z2166⟩,⟨(R u57 Z3034 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),Z5435,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6344,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,(R (R Z7048 u10 10) u104 104),Z2346,Z2346⟩,⟨Z3422,(R Z7739 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),Z5636,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1726,(R Z6584 u104 104),Z1726,Z1726⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7155 u10 10),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5805 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1869 u104 104),Z6772,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2761,Z7364,Z2761,Z2761⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4879 u76 76),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u71 Z1163 71),(R Z6154 u10 10),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2208,(R Z6887 u10 10),Z2208,Z2208⟩,⟨(R Z3118 u128 128),Z7572,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z5471,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u29 Z1565 29),Z6400,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2402,(R Z7069 u10 10),Z2402,Z2402⟩,⟨Z3546,(R Z7777 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z5674 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1756 102),Z6664,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2608 u118 118),Z7195,(R Z2608 u118 118),(R Z2608 u118 118)⟩,(R Z4044 u76 76)⟩,⟨⟨(R Z943 u51 51),Z5842,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u102 Z1957 102),Z6791,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R u115 Z2852 115) 120),Z7412,(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4769 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1041 29),Z5996,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2018 71),Z6826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7469 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z5248,Z247,Z247⟩,⟨(R u121 Z1276 121),Z6236,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6926,Z2258,Z2258⟩,⟨Z3256,(R Z7625 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z494,Z5505,Z494,Z494⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6472,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2451,(R (R Z7097 u10 10) u28 28),Z2451,Z2451⟩,⟨Z3670,Z7827,Z3670,Z3670⟩⟩,⟨⟨Z777,(R Z5754 u107 107),Z777,Z777⟩,⟨Z1824,(R Z6737 u10 10),Z1824,Z1824⟩,⟨(R u115 Z2660 115),(R Z7253 u28 28),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4830 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,Z6040,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6852,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7496 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5290,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,Z6300,Z1378,Z1378⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z5618 u107 107),Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z6542 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7131 u10 10) u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),Z5784,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z6754 u28 28),Z1847,Z1847⟩,⟨(R u120 (R u115 Z2698 115) 120),Z7309,(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4862 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z6108 u10 10),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6872,Z2177,Z2177⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7541 u104 104),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5441,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1461 29),Z6360,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2354 62),(R Z7054 u10 10),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,(R (R Z7749 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z654 14),Z5648,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u102 Z1739 102),Z6620,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2560,(R (R Z7165 u10 10) u104 104),Z2560,Z2560⟩,(R Z4010 u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z5816 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1893 u38 38),Z6777,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2769 u118 118),Z7377,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z163,(R Z4885 u76 76),Z163,Z163⟩,⟨(R u71 Z1171 71),(R Z6168 u10 10),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R (R Z6891 u10 10) u28 28),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5475 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1585,(R Z6412 u28 28),Z1585,Z1585⟩,⟨Z2408,(R Z7073 u10 10),Z2408,Z2408⟩,⟨Z3610,(R Z7787 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z5680,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z6680 u104 104),Z1765,Z1765⟩,⟨(R u115 Z2640 115),Z7202,(R u115 Z2640 115),(R u115 Z2640 115)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u20 Z971 20),Z5858,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6798,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u120 (R u115 Z2856 115) 120),(R Z7418 u104 104),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4778 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,Z6006,Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z6839 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z7476,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z286 102),Z5256,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1358,Z6252,Z1358,Z1358⟩,⟨Z2262,(R Z6961 u28 28),Z2262,Z2262⟩,⟨(R Z3260 u128 128),(R Z7646 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z506,Z5591,Z506,Z506⟩,⟨Z1637,Z6488,Z1637,Z1637⟩,⟨Z2459,(R (R Z7102 u10 10) u104 104),Z2459,Z2459⟩,⟨Z3692,(R Z7846 u104 104),Z3692,Z3692⟩⟩,⟨⟨Z804,(R Z5760 u107 107),Z804,Z804⟩,⟨Z1828,(R Z6741 u10 10),Z1828,Z1828⟩,⟨(R u115 Z2664 115),Z7274,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4836 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z6056,Z1108,Z1108⟩,⟨(R Z2131 u107 107),(R Z6858 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7506,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z5296,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z6312 u28 28),Z1388,Z1388⟩,⟨(R (R Z2318 u61 61) u173 173),(R Z7040 u10 10),(R (R Z2318 u61 61) u173 173),(R (R Z2318 u61 61) u173 173)⟩,⟨Z3378,Z7719,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z5624 u107 107),(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R u65 Z1694 65),(R (R Z6550 u28 28) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7139 u10 10),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5790 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z6758,Z1854,Z1854⟩,⟨Z2706,(R Z7322 u28 28),Z2706,Z2706⟩,Z4510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4868 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6120 u10 10),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6876 u104 104),Z2187,Z2187⟩,⟨Z3079,Z7553,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z341 7),Z5448,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z6374,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z7058 u10 10) u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3501,(R Z7756 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142),Z5664,(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u142 142)⟩,⟨Z1746,(R Z6636 u104 104),Z1746,Z1746⟩,⟨(R (R Z2581 u58 58) u178 178),Z7174,(R (R Z2581 u58 58) u178 178),(R (R Z2581 u58 58) u178 178)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5822,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z6783 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u62 Z2790 62),Z7385,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4892 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,Z6184,Z1182,Z1182⟩,⟨Z2246,(R Z6895 u10 10),Z2246,Z2246⟩,⟨(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R Z7593 u28 28),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u65 Z424 65),Z5481,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,Z6428,Z1597,Z1597⟩,⟨Z2425,(R Z7078 u10 10),Z2425,Z2425⟩,⟨Z3633,Z7800,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),Z5686,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u51 51),Z6704,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2645 115),Z7209,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4248⟩,⟨⟨(R u20 Z977 20),Z5956,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1977,Z6802,Z1977,Z1977⟩,⟨(R u120 Z2860 120),Z7438,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34300 ok34300)
