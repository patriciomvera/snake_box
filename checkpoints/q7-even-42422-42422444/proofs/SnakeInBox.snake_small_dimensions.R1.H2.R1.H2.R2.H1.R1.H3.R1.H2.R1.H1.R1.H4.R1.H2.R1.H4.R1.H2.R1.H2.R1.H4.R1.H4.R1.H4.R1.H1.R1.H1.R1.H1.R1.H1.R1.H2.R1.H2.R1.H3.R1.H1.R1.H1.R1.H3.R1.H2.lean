import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060384808) (lf 127556637884486) (lf 90117)) (node (lf 55528088969221) (lf 1035930175722176552) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166948361) (lf 1035940071327039564) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 828747003763834900) (lf 2023543) (lf 2023543))) (node (node (lf 9740205152083120300038) (lf 1008906381149601846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 918828889097732140) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1103490770423824406) (lf 6510223433) (lf 6510223433)) (node (lf 3260681) (lf 792727002972241942) (lf 3260681) (lf 3260681))) (node (node (lf 3422724115) (lf 136348502523990) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 125351439925300) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 74772159660040) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 118759067680800) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 1026922976736215098) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 1044916486805815308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3285391) (lf 972878685722574886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597573) (lf 94561490010123) (lf 1071961172301447230) (lf 1597573)) (node (lf 30239724216359) (lf 1117004865827602472) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296242312) (lf 1117004865827848268) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 25233924214) (lf 7305658332095684329492) (lf 25233924214) (lf 25233924214))) (node (node (lf 80999653353768227677749252) (lf 1026922978950807610) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879678096) (lf 9150611975841031946284) (lf 11879678096) (lf 11879678096)) (node (lf 12544182333624451366932) (lf 16443113552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 7453367393773962166294) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 126450951569419) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844155546) (lf 8412616117599299239990) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101313240) (lf 909823890879496200) (lf 15101313240) (lf 15101313240)) (node (lf 3227973) (lf 127556636950560) (lf 3227973) (lf 3227973))) (node (node (lf 1302559) (lf 85769021194268) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 9150503900445091135552) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093896) (lf 765688905285763084) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473785) (lf 891809494651682858) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 1071965570347958342) (lf 4630585349)) (node (lf 162730472685576) (lf 819749693805723692) (lf 162730472685576) (lf 162730472685576)) (node (lf 5436448781) (lf 1026943867054456918) (lf 5436448781) (lf 5436448781)) (node (lf 2105589) (lf 7305793440084505690132) (lf 2105589) (lf 2105589))) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 900825483422728244) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882121) (lf 828739306377019400) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 1044957169407737878) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488019) (lf 774704903586414620) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148527) (lf 1008906379203444790) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542276) (lf 7305793433487435923464) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 96768029753380) (lf 3342673) (lf 3342673))) (node (node (lf 14966841503) (lf 900814488306286632) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 1035933474525855808) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927727) (lf 96766419140620) (lf 7449927727) (lf 7449927727)) (node (lf 123154362793995) (lf 972881984928546878) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 13221798021) (lf 125351036878859) (lf 13221798021) (lf 13221798021)) (node (lf 164929764409380) (lf 8264979109117012951084) (lf 164929764409380) (lf 164929764409380)) (node (lf 5302214727) (lf 1117019159479009382) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 1044953870738587668) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 1117004865827602443) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 1008918473160097844) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966939803) (lf 1044916486537379848) (lf 14966939803) (lf 14966939803)) (node (lf 3244331) (lf 1044943975536443418) (lf 3244331) (lf 3244331))) (node (node (lf 118759605059720) (lf 8412535038512355262492) (lf 118759605059720) (lf 118759605059720)) (node (lf 175926223028256) (lf 9150485882748046737466) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 8781650052977196253192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 8191327236412815376420) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 126450682724392) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1008916274136924232) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 972854491232206860) (lf 811091) (lf 811091)) (node (lf 1008892087498440732) (lf 999917876343980120) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 155655) (lf 123154362794024) (lf 122058139484240) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1008911876090232872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1026932871938097228) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147447) (lf 1044919785877618708) (lf 8121147447) (lf 8121147447))) (node (node (lf 900799099506311300) (lf 100062672109575) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1026915279752036396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 16442327072) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 96767090229270) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 1035951066443415563) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 136347495776308) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338137) (lf 792724803009429512) (lf 6510338137) (lf 6510338137)) (node (lf 3522875) (lf 12348686368) (lf 3522875) (lf 3522875))) (node (node (lf 1946378253) (lf 8412616103305648078876) (lf 1946378253) (lf 1946378253)) (node (lf 13356277955) (lf 7527172407557188288576) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 792716007184711692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457393) (lf 8191210143922015158310) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597575) (lf 837764092583575559) (lf 8781541999571487998020) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 7114227752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 7114244180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956299961) (lf 7305676346494193844244) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 86321394720901) (lf 102263910383674) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 900819985864507444) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 16443572408) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 136347495776263) (lf 10537312403) (lf 10537312403)) (node (lf 12685107373) (lf 8265060179407863906358) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1071953477465128968) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 15569911840) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 1116978477548617756) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1035933474257272896) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 909804095509102604) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 891806190077001770) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 1116987273641295883) (lf 1044957172628963398) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 94563637559340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1117018059967332438) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007229) (lf 7453376399873705295892) (lf 2007229) (lf 2007229))) (node (node (lf 385031) (lf 109960223178824) (lf 385031) (lf 385031)) (node (lf 30239992635415) (lf 1008911876090232884) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 5534689829625983565832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 101165404782618) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 9150359765465805717532) (lf 14563860629) (lf 14563860629)) (node (lf 4228309039) (lf 9150620988537844842550) (lf 4228309039) (lf 4228309039)) (node (lf 128108474425541) (lf 8781532959386884407304) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 855785095276511268) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516225564) (lf 1026915279751708712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026932878649892996) (lf 918844280918343752) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958118) (lf 855785093665898508) (lf 1958118) (lf 1958118)) (node (lf 774704900767711243) (lf 972885283463430212) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 188423) (lf 9060565044) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 864785692227010604) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1103489669972656136) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 693636811356061718) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 125353386082388) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 5772050484) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899822746) (lf 7231799291609604079624) (lf 14899822746) (lf 14899822746)) (node (lf 3391789) (lf 90165322481696) (lf 3391789) (lf 3391789))) (node (node (lf 10404098780955983101962) (lf 7527109337371195686940) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421873) (lf 8486421110491804434490) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 6051198665889813790732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 855780697364217894) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1117002666804428872) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 8191327223218675843084) (lf 2007267) (lf 2007267)) (node (lf 85770967531548) (lf 130857454403694) (lf 85770967531548) (lf 85770967531548))))) (node (node (node (node (lf 286739) (lf 126450682626059) (lf 127557845844056) (lf 286739)) (node (lf 125355869642914) (lf 109956800512040) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 8486511192379956658252) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798679) (lf 909808493555613716) (lf 7986798679) (lf 7986798679))) (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1008900880974135340) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 134702523793446) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 855785094336987158) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814563866) (lf 9150422830154240180278) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018337) (lf 1044926382142177288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 891820483057057824) (lf 3375425) (lf 3375425))) (node (node (lf 86322065875085) (lf 8265060165114212745244) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 900825485704495168) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1044917586317459468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391859) (lf 8191246172719034187814) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 94567060373548) (lf 1071964470836330564) (lf 1335443)) (node (lf 127005875298467) (lf 1026943867054456872) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 123152416637012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956185305) (lf 891809493175287828) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95118293049477) (lf 105562176651328) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 100062672109620) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 134705745264708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 909809593470238742) (lf 3162395) (lf 3162395))) (node (node (lf 47830836371475) (lf 918820090991149084) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 100061330178102) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 909828288926007304) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 1071975465952673824) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1026926274868330560) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676909) (lf 1044925282898968588) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 108864000622662) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000343173) (lf 102263909990452) (lf 999917870841004112) (lf 10000343173)) (node (lf 837764100167843978) (lf 94565113954348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 8486529217773582450784) (lf 129756131049612) (lf 129756131049612)) (node (lf 210014640652382) (lf 1044943975133790228) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 81605370723245044590002182) (lf 1026930675263766600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 1116998268757737524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987481672) (lf 792714907404632072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863))) (node (node (lf 12416360585) (lf 85767544537116) (lf 12416360585) (lf 12416360585)) (node (lf 106115691372703) (lf 8265006138411358617658) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497435301) (lf 1044943974328483848) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178841) (lf 7305766427282834440228) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 102258474123304) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 918844282260521032) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040902862) (lf 127555697999884) (lf 16040902862) (lf 16040902862)) (node (lf 819740897712504843) (lf 108863462965318) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 1237127) (lf 136347495333899) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 9150449846254446313516) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 82468741054486) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 136348502523988) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 7114227764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794653) (lf 8191029983444245594120) (lf 794653) (lf 794653)) (node (lf 3375413) (lf 91264834125856) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 837755299711893532) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 1008908577555513402) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 828743704692031500) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408231) (lf 972874287676063782) (lf 3408231) (lf 3408231))) (node (node (lf 1351717) (lf 1026920777309929512) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1026930673317609544) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 675621310113693716) (lf 2023635) (lf 2023635)) (node (lf 1116978477548142603) (lf 127556101013566) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1106053) (lf 9329000488) (lf 7305793463174249873470) (lf 1106053)) (node (lf 125355869642884) (lf 112155823800360) (lf 125355869642884) (lf 125355869642884)) (node (lf 972888033719779464) (lf 1026932872340865100) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130743) (lf 7305649324896429572116) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 102263910203450) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8486511174787770613804) (lf 7449600047) (lf 7449600047)) (node (lf 5973385285) (lf 134702926528574) (lf 5973385285) (lf 5973385285)) (node (lf 3260687) (lf 127555698081814) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 125351439925259) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 9150449851752004452406) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510223393) (lf 101166882029576) (lf 6510223393) (lf 6510223393)) (node (lf 3522881) (lf 127556502716448) (lf 3522881) (lf 3522881))) (node (node (lf 103364630364308) (lf 85767679016988) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235375299) (lf 8265060184905422045248) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 7010456379322219577356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 1071947978161913894) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 1026915279751708679) (lf 1044946177512521798) (lf 1089541)) (node (lf 126456052375686) (lf 1117018059967332392) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921869) (lf 1117018059967332436) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445854497302812360888) (lf 891813891221798932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6346382602072256233604) (lf 1008911878707740736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 102260219002932) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 16443572304) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 1071939182068891670) (lf 3326235) (lf 3326235))) (node (node (lf 10256777044238822162438) (lf 1116978477548240924) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592315) (lf 1116992771199762486) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 127555697967112) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 101166882258980) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 1008911876761583680) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960551) (lf 101166882062348) (lf 7449960551) (lf 7449960551)) (node (lf 85770966892555) (lf 15570763952) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 11074117765) (lf 9060401204) (lf 1071978764487606352) (lf 11074117765)) (node (lf 102266058326154) (lf 9150404810258172526636) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436465227) (lf 9150621011627589025888) (lf 5436465227) (lf 5436465227)) (node (lf 17249018081) (lf 999880487445594132) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 1008918476045942860) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 1026930672914726964) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 7305577260705321746440) (lf 16711885001) (lf 16711885001)) (node (lf 3457321) (lf 101165405175834) (lf 3457321) (lf 3457321))) (node (node (lf 101165137297544) (lf 7379517370382741323804) (lf 101165137297544) (lf 101165137297544)) (node (lf 105565935550622) (lf 900822185693216826) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003074083391570215076) (lf 127552476282888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293529) (lf 1044943976207532068) (lf 3293529) (lf 3293529))) (node (node (lf 6644097059) (lf 5637570600) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 1026930672914825288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 24696963152) (lf 891789697402585100) (lf 24696963152) (lf 24696963152)) (node (lf 900805696441352220) (lf 111062486220874) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 40134926016521) (lf 900819990092513334) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 134701986775060) (lf 53331750412361) (lf 53331750412361)) (node (lf 3383707) (lf 1044925283570057238) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 123151745466379) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 7114244148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 96766150311944) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 104465416306720) (lf 3522869) (lf 3522869))) (node (node (lf 12550627475) (lf 864776896133988380) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119024) (lf 1008908577555529786) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608413863) (lf 7453151215494289850380) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851))) (node (node (lf 24741763391493) (lf 918836583665713192) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120453641) (lf 1117002666804592712) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691)) (node (lf 102263641554984) (lf 1071964475802632260) (lf 102263641554984) (lf 102263641554984)))))) (node (node (node (node (node (lf 155653) (lf 5637472267) (lf 1071965575314260038) (lf 155653)) (node (lf 29140078338053) (lf 102261695397928) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852041) (lf 112157300260940) (lf 48933703852041) (lf 48933703852041)) (node (lf 991351) (lf 7010456383720266088468) (lf 991351) (lf 991351))) (node (node (lf 9731907717) (lf 1026920777309929479) (lf 9731907717) (lf 9731907717)) (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 1103490770692259866) (lf 5436416017) (lf 5436416017)) (node (lf 3293449) (lf 855780696290476054) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 1026943869403299936) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1117018059967332404) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 972852292208558088) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 15570698272) (lf 3391803) (lf 3391803))) (node (node (lf 2214830107) (lf 9150449837458353291292) (lf 2214830107) (lf 2214830107)) (node (lf 5033746499) (lf 9150611983537613340730) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 8781316788803793485836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 999900283486847014) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138823) (lf 94567328546860) (lf 1044953873557159998) (lf 1138823)) (node (lf 56628003282983) (lf 5772050472) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 123151745466452) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 747678907372978196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000833945388945089052676) (lf 1035930177937129530) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 1035922479409578028) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 134704671359064) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 882787995705966614) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931262867980292) (lf 1117019160485757030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846779546229620890) (lf 900819988146356278) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589668568) (lf 96766150705160) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342661) (lf 1071965570347876384) (lf 3342661) (lf 3342661))) (node (node (lf 2214846491) (lf 1116978477548601372) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 105558888316992) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080077512) (lf 96766418747404) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506553) (lf 972874287944499242) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 162730472669192) (lf 864785690750517292) (lf 162730472669192) (lf 162730472669192)) (node (lf 5167947789) (lf 123152416637014) (lf 5167947789) (lf 5167947789)) (node (lf 2105581) (lf 882786896194338836) (lf 2105581) (lf 2105581))) (node (node (lf 385041) (lf 918844284206678088) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 918839882200645684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 7231754255613330292744) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 1071984264730230806) (lf 3326241) (lf 3326241))) (node (node (lf 819742003734659206) (lf 8264916049926136627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341815) (lf 9150593966940080570422) (lf 4228341815) (lf 4228341815)) (node (lf 195719848542244) (lf 7453367386077380771848) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 972874287541846052) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 918828887084204072) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 9150620994035402981440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909391) (lf 972874285931233292) (lf 909391) (lf 909391)) (node (lf 136348502523915) (lf 127556100948030) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 164929764409356) (lf 837764095804915756) (lf 164929764409356) (lf 164929764409356)) (node (lf 6375989323) (lf 1103463281693196296) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 1044957169273520148) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 9060401236) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1026932871938015284) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161633435) (lf 8781316786604770230280) (lf 14161633435) (lf 14161633435)) (node (lf 3260715) (lf 1044953871141240858) (lf 3260715) (lf 3260715))) (node (node (lf 118759605043336) (lf 819740901202378780) (lf 118759605043336) (lf 118759605043336)) (node (lf 175926223028256) (lf 918836584202731578) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 5534689831825006821388) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 1071984265669754916) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 7113965608) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 1026930672914841672) (lf 127007486189767) (lf 127007486189767)) (node (lf 811059) (lf 999876089399083020) (lf 811059) (lf 811059)) (node (lf 1026906486276390940) (lf 127557845778520) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 155659) (lf 125351036780551) (lf 15570763856) (lf 155659)) (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 112157300277324) (lf 128107668906183) (lf 128107668906183)) (node (lf 974951) (lf 765693303332274196) (lf 974951) (lf 974951))) (node (node (lf 1138699) (lf 100064618692662) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1035922479140995116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 134701986906148) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 972874286602321942) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 123154362876000) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 7379535399074901999670) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 828753600028393480) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 15570763808) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 900805694495195164) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 900825484228100160) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 7231799293808627335180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 882796791798988838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 837764092583575563) (lf 1044946177378304068) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 136347495596072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 136347495612500) (lf 13893214411) (lf 13893214411)) (node (lf 136905775456473) (lf 765693305882492948) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95118293082253) (lf 1116994971229945914) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 100061195714612) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103490773108179006) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 10537312389) (lf 136347495776267) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 8412634131997808754742) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 855785093397463048) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 130849266335776) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 105560230494272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 76971182915596) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3416479) (lf 1044943976610185258) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 1071984267951456326) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 94563771777068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 126450951569494) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941693) (lf 891794095449096212) (lf 1941693) (lf 1941693))) (node (node (lf 385055) (lf 109956934729739) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1026926274868150324) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 666607513789169672) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211559) (lf 855768595756744730) (lf 3211559) (lf 3211559))) (node (node (lf 12416376969) (lf 864776894657495068) (lf 12416376969) (lf 12416376969)) (node (lf 96111964126363120197550110) (lf 1116992771199942710) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 891787498379329544) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 891813892295540772) (lf 3359063) (lf 3359063))) (node (node (lf 10625756967207516225552) (lf 94565113888808) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 891813890684928012) (lf 16040902862) (lf 16040902862)) (node (lf 774704907143184412) (lf 127556503601220) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 7113965579) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8265006130714777223212) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 1103490769484300296) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 1044919786011836438) (lf 3285391) (lf 3285391))) (node (node (lf 2214731789) (lf 126452897726548) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 123151745450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 14094516378) (lf 7305586267904576503816) (lf 14094516378) (lf 14094516378)) (node (lf 3440941) (lf 127554354970656) (lf 3440941) (lf 3440941))) (node (node (lf 10404224882845061103626) (lf 837755298235498524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 918836585679126586) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 6124985642184786214924) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457381) (lf 882802295128490022) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 100061195714600) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 8412724213885960978504) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007251) (lf 1044953870201716748) (lf 2007251) (lf 2007251)) (node (lf 85769020735499) (lf 891817192172601406) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548883) (lf 126453166161960) (lf 1071975470918910040) (lf 548883)) (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1008918473831350348) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798647) (lf 81369229426708) (lf 7986798647) (lf 7986798647))) (node (node (lf 614411) (lf 864793387331960843) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 94565114232876) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 1103490771497566246) (lf 5704933445) (lf 5704933445)) (node (lf 3162383) (lf 891813891356016662) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 1117015862219309152) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 864791189650931766) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 828755799051681800) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 107757508788256) (lf 3408193) (lf 3408193))) (node (node (lf 103914386186389) (lf 8412634117704157593628) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 1044943976341749798) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 94563637493771) (lf 8191327254005001420868) (lf 1597587)) (node (lf 100066766635142) (lf 123152416636968) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 1117015860944044116) (lf 1679437) (lf 1679437)) (node (lf 141303956185273) (lf 96766956011540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479093893) (lf 105558753935371) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 1116992771199516724) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 134703462613062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 972859988790345750) (lf 3195163) (lf 3195163))) (node (node (lf 47832447049751) (lf 85767544438812) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044787617948) (lf 1008906378532257846) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181492323) (lf 101164197216264) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 127558247759904) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 1026906484061798428) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 105560230510656) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 111063023878218) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 105557411659787) (lf 127557845057616) (lf 11074084997)) (node (lf 94569476931722) (lf 1116987273641361452) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 1026943867457142880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 210014640652350) (lf 8781541973183208931348) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187979) (lf 1035937874518523976) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 918844280247222324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 828743704423596040) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326247) (lf 101166882177050) (lf 3326247) (lf 3326247))) (node (node (lf 14563844233) (lf 1008892084880834588) (lf 14563844233) (lf 14563844233)) (node (lf 105015911309471) (lf 864793390150582330) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229124) (lf 8191264170624869285896) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211609) (lf 1044942876695887908) (lf 3211609) (lf 3211609))) (node (node (lf 2885984291) (lf 105557411659816) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 9150503904843137646664) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696963152) (lf 882782498147827724) (lf 24696963152) (lf 24696963152)) (node (lf 819740903416971292) (lf 972886382975057990) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 900814489111822380) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 134701986709516) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 127553415413782) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 136347495596043) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 136347495596084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696397) (lf 792718205939564552) (lf 696397) (lf 696397)) (node (lf 3391797) (lf 999890383049900064) (lf 3391797) (lf 3391797))) (node (node (lf 10537361555) (lf 9150422815860589019164) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118384) (lf 1026922976333430842) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777063) (lf 7010429357724455305228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424615) (lf 127555161341990) (lf 3424615) (lf 3424615))) (node (node (lf 55528088969251) (lf 100062672109608) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166964805) (lf 9150611991234194735176) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 792716007721582612) (lf 2023603) (lf 2023603)) (node (lf 1116978478823964700) (lf 891820490707484740) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1138821) (lf 136347495235591) (lf 891817185193279550) (lf 1138821)) (node (lf 1368103) (lf 1008918473160097832) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 9150611993433217990732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 102263641784378) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1008900881645305900) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385237) (lf 134703329181764) (lf 5973385237) (lf 5973385237)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 1117018060974129252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 900819986669961270) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 855780695350951944) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 1071964470836232224) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 1008892084881096732) (lf 103364630364300) (lf 103364630364300)) (node (lf 8338874188302428700867) (lf 8412634137495366893632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835899593) (lf 7305604284502109274124) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 8191327237512327004198) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 972886377069412422) (lf 872488965)) (node (lf 1035927981061849222) (lf 126450951569448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 126450951569492) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812229816) (lf 101165002522644) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7526974222789667537028) (lf 1035933476472012864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 1008908577555300404) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 134705745428568) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 8191327228716233981974) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 7379472334386467536924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592311) (lf 1026920777310191670) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 855780697230000164) (lf 3211601) (lf 3211601))) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 9150593972437638709312) (lf 125907571875973) (lf 125907571875973)) (node (lf 909419) (lf 855780695619387404) (lf 909419) (lf 909419)) (node (lf 100064618266635) (lf 130854233178222) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 13221601413) (lf 123154362794036) (lf 1044957173836922968) (lf 13221601413)) (node (lf 1417261) (lf 7084387488397454164012) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1117015860944126048) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 127553281589268) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302667) (lf 1035940071326973963) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 109958276907060) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007624) (lf 7453151213295266594824) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522857) (lf 127555698114586) (lf 3522857) (lf 3522857))) (node (node (lf 118757323341960) (lf 7527091322972686172188) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015844192414) (lf 900822185827434554) (lf 105015844192414) (lf 105015844192414)) (node (lf 9003074085041038983332) (lf 8191327221019652587528) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342681) (lf 1044946175230820388) (lf 3342681) (lf 3342681))) (node (node (lf 3422904355) (lf 5771788328) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 1035937872303784008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3014736) (lf 7969885229540465754124) (lf 3014736) (lf 3014736)) (node (lf 918820095219302428) (lf 118759067680848) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9740061023700435124228) (lf 100064618512438) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 918828887621337132) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465225) (lf 1103489670777962516) (lf 5436465225) (lf 5436465225)) (node (lf 3178761) (lf 792724803948953622) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 125353386082390) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1026943867054456884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 101164196823048) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359031) (lf 107763951239200) (lf 3359031) (lf 3359031))) (node (node (lf 6862900449933387776138) (lf 8265006121918684200988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620096901296) (lf 8412724206189379584058) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407143526599) (lf 666609716033650700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003))) (node (node (lf 55528357437477) (lf 102260219002920) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 112155958083660) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108019663920054450) (lf 1044917586854330388) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 102263909990440) (lf 108863999836230) (lf 102263909990440) (lf 102263909990440)))))) (node (node (node (node (node (lf 286725) (lf 9328820264) (lf 127556906319946) (lf 286725)) (node (lf 55528894341157) (lf 1116994970222805032) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 1117004865827668044) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147495) (lf 7305604288900155785236) (lf 8121147495) (lf 8121147495))) (node (node (lf 13490004101) (lf 1026920779659116598) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 94563772039212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 16443113504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 882802294054748182) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 1026943869671735392) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 126450951569460) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 792723703497785352) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 130853695766560) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 900805693018800156) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 9150620990736868098106) (lf 5570617411) (lf 5570617411)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 127555698212902) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204359) (lf 819749693805658123) (lf 7969885260326791331908) (lf 1204359)) (node (lf 56628540153895) (lf 123151745450024) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175202411205714526218) (lf 125351037157460) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 25233924184) (lf 8191102047635353419796) (lf 25233924184) (lf 25233924184))) (node (node (lf 81000834017446539126980612) (lf 1035930175722176523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886352016) (lf 9150620983040286703660) (lf 12886352016) (lf 12886352016)) (node (lf 52232775720983) (lf 16443572400) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 1044942875756363798) (lf 3162391) (lf 3162391))) (node (node (lf 10182981046450943836164) (lf 1117019159478976523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 9150485880549023481910) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17181712606) (lf 972874285662797832) (lf 17181712606) (lf 17181712606)) (node (lf 3162439) (lf 118753162035232) (lf 3162439) (lf 3162439))) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 1008911876090396736) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 855760899175350284) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 127555161374762) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 1116987273641295879) (lf 1044953874094030918) (lf 2483134469)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1117015860944044118) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105533) (lf 1044942875622146068) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 109960223162440) (lf 647185) (lf 647185)) (node (lf 169328347742228) (lf 105558753935412) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769429) (lf 7305541231908302716936) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 747682203089240090) (lf 3195173) (lf 3195173))) (node (node (lf 10134659209) (lf 8486276978811053899804) (lf 10134659209) (lf 10134659209)) (node (lf 4228341807) (lf 1026920777712959542) (lf 4228341807) (lf 4228341807)) (node (lf 1603336999258325028) (lf 7969876220142187741192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 127555161325604) (lf 3391829) (lf 3391829))) (node (node (lf 10625612834976808796176) (lf 94563637493800) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026930679425286276) (lf 1116998268758081600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909359) (lf 127555161128972) (lf 909359) (lf 909359)) (node (lf 85764591550475) (lf 891820490170613828) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 1105927) (lf 126450682724363) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 9150422824656682041388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 134701986676744) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 1071984264596013076) (lf 3195139) (lf 3195139))) (node (node (lf 927828394321723526) (lf 123154362794068) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841255) (lf 112157300195380) (lf 105015642841255) (lf 105015642841255)) (node (lf 14899888330) (lf 792716006916276232) (lf 14899888330) (lf 14899888330)) (node (lf 3309867) (lf 96768029392928) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 21475368992) (lf 8265060181606887161914) (lf 21475368992) (lf 21475368992)) (node (lf 13208400242012121219110) (lf 5682263784414951669772) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 136347495333928) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 1035937872303800392) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1666396739890462770) (lf 127552744718348) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035913685262712860) (lf 1071975470382039128) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 286731) (lf 125353386082344) (lf 130854232637520) (lf 286731)) (node (lf 125905692565637) (lf 105560230330408) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 1117004865827684428) (lf 119310502125705) (lf 119310502125705)) (node (lf 974935) (lf 855765297221861396) (lf 974935) (lf 974935))) (node (node (lf 106507) (lf 100062672109579) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 94565114216492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 134705745002532) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 127555161210902) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 123152416636939) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 837769591886659638) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 7305658325498614562824) (lf 6510338081) (lf 6510338081)) (node (lf 3309887) (lf 891817184522125344) (lf 3309887) (lf 3309887))) (node (node (lf 2214830101) (lf 9150485866255372320796) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 900825484362317888) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 7453160222693544607756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539313) (lf 891803991053746214) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 972885277557784644) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123151745466408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1026943867054456916) (lf 13758980291) (lf 13758980291)) (node (lf 136905775456441) (lf 855780696156258324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112710479126669) (lf 1116994970222805003) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187619) (lf 1008906378532012084) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 1103490773510832196) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 1044943975268007958) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 136348770959466) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 918834386655871030) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 882806691161735176) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 999917870841004064) (lf 3293511) (lf 3293511))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 1116998268757901376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 999876089398689804) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359103) (lf 104465954111550) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 100064618266676) (lf 127556905467978) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1008900880973856812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131049668) (lf 1117019159478976598) (lf 129756131049668) (lf 129756131049668)) (node (lf 140753864851644) (lf 7969885233938512265236) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 647199) (lf 109960491614280) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 1035933474257109044) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900403601495457864) (lf 6051198663690790535176) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227943) (lf 891797393312579610) (lf 3227943) (lf 3227943))) (node (node (lf 14563860617) (lf 900805692213329948) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405495) (lf 7527136375461634375738) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307766132933) (lf 7969885227341442498568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408215) (lf 101166076264484) (lf 3408215) (lf 3408215))) (node (node (lf 10625756967207516209168) (lf 1116987273641295912) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47833655337027) (lf 8412634141893413404744) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958094) (lf 101164465651724) (lf 1958094) (lf 1958094)) (node (lf 85765396856843) (lf 1071964475265761348) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 581639) (lf 9329000500) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8412580083304722071596) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1103500665089097736) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 96767089836054) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 126450682986507) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 125351037141044) (lf 135802505322647) (lf 135802505322647)) (node (lf 794709) (lf 675614716265152520) (lf 794709) (lf 794709)) (node (lf 3457325) (lf 101166210138144) (lf 3457325) (lf 3457325))) (node (node (lf 102815008792731) (lf 837755298369716252) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744817) (lf 9150503897146556252218) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 6272559594774731063308) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539301) (lf 891809494383247398) (lf 3539301) (lf 3539301))) (node (node (lf 15235113123) (lf 100061329932328) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1008916274808094792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 1044957168736649228) (lf 2007219) (lf 2007219)) (node (lf 85771235967004) (lf 972881985465417790) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548899) (lf 9060565032) (lf 127558248497246) (lf 548899)) (node (lf 125355399856260) (lf 109958276907048) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 9150593979034708475980) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986667575) (lf 1071938082556870676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 900822189115768890) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1116987273641639980) (lf 4228243495) (lf 4228243495)) (node (lf 5704933397) (lf 134701986955306) (lf 5704933397) (lf 5704933397)) (node (lf 3211535) (lf 101165136740374) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 8265006136212335362102) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288977) (lf 7231889363602151653384) (lf 6510288977) (lf 6510288977)) (node (lf 3440961) (lf 972885277557686304) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186381) (lf 918820093004709916) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 918839882737614912) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 6272586616372495335436) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506547) (lf 972868784883367974) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 94567328809004) (lf 1044953873959813188) (lf 1597603)) (node (lf 126455045701766) (lf 1117015860944044072) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 1035953265466703956) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835801273) (lf 127555161194516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552835717) (lf 105562176667712) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 864793387331960884) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 134705745281094) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 999881586957221910) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 1008892084880736284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1026920777310175286) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 792724804888477732) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 9150611967044938924060) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 8412724209487914467392) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307430383788) (lf 747674509326467084) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473791) (lf 12349472848) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 109960223064116) (lf 1071975465952673872) (lf 13221568645)) (node (lf 102266125508746) (lf 8412535047308448284716) (lf 102266125508746) (lf 102266125508746)) (node (lf 129756131000460) (lf 9150612004428334268512) (lf 129756131000460) (lf 129756131000460)) (node (lf 210014640521278) (lf 909808493958610964) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187975) (lf 109960223342664) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 109956800512052) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 7010429355525432049672) (lf 15101272265) (lf 15101272265)) (node (lf 3408169) (lf 891809493577941018) (lf 3408169) (lf 3408169))) (node (node (lf 14564139157) (lf 85769020932124) (lf 14564139157) (lf 14564139157)) (node (lf 864796144299327646) (lf 9150449853951027707962) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9003074085041039229092) (lf 972852292208951304) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227993) (lf 891802891542118436) (lf 3227993) (lf 3227993))) (node (node (lf 2886000675) (lf 109955995041832) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 109956934828104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3014766) (lf 1044942875085275148) (lf 3014766) (lf 3014766)) (node (lf 837755301926486044) (lf 127556637818950) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1630343) (lf 837769590141796363) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 900814489246040108) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 1103490769752735756) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 136348770959444) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 123151745466420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696349) (lf 7305604282303086018568) (lf 696349) (lf 696349)) (node (lf 3424565) (lf 96768432095264) (lf 3424565) (lf 3424565))) (node (node (lf 12550643867) (lf 7527136358968959959068) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151800) (lf 102261695610938) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805324288199) (lf 7231790286609372577804) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457383) (lf 1071953479478394918) (lf 3457383) (lf 3457383))) (node (node (lf 55528894275619) (lf 1116992771199516712) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 7305586274501646270484) (lf 1859795) (lf 1859795)) (node (lf 9060122664) (lf 107764488208452) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 1204357) (lf 136348502523944) (lf 1044943977952362558) (lf 1204357)) (node (lf 30239321546787) (lf 1026932871938015272) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560262138234951729288) (lf 1035940071595622476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2039929) (lf 1044925283435839508) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1008908580172857402) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 9150593961442522431532) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 134703463399494) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 855766397941694486) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 900819986804178998) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738332016672) (lf 882802293115224072) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178821) (lf 108857020432416) (lf 3178821) (lf 3178821))) (node (node (lf 846763051944411276) (lf 1026906483659014172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 7453178237092054122508) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424633) (lf 101166882308138) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 1035922481355735084) (lf 999907975236288582) (lf 1409359877)) (node (lf 22542605918217) (lf 1117019159478976552) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448837) (lf 1117019159478976596) (lf 5436448837) (lf 5436448837)) (node (lf 9187586568371679461560) (lf 127555698065428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7527046280383705464964) (lf 105562176831552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 102261695397940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348809) (lf 5460866824533992112136) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 1044953870872805398) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 7527046286976412385308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592303) (lf 1116992771199778870) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 8191210127429340741640) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 882802294994272292) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 819749693805658152) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1026926275271098432) (lf 125907840311429) (lf 125907840311429)) (node (lf 909415) (lf 882802293383659532) (lf 909415) (lf 909415)) (node (lf 112159246352395) (lf 891817191635730494) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 11074183301) (lf 123154631229492) (lf 1071984269159415896) (lf 11074183301)) (node (lf 24741897609229) (lf 7379535393577343860780) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 1071938082557263892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695883) (lf 112157300195339) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 1117002666804314164) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005387) (lf 666607517010395144) (lf 14967005387) (lf 14967005387)) (node (lf 3162411) (lf 7305793443383040573466) (lf 3162411) (lf 3162411))) (node (node (lf 118759605059732) (lf 819740899725983772) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581121) (lf 8412616119798322495546) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044953869933281288) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 972867685371740196) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 123151745187880) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 109958277005384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 1044943974596919308) (lf 974947) (lf 974947)) (node (lf 85770967351324) (lf 15570698320) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 9740205138888510980100) (lf 100064886947894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 1103490770289606676) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 828753600967917590) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 123152416636980) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 882780298318970888) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 108863462883360) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1008908578226700346) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))) (node (node (lf 29139809902597) (lf 102260353220648) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852101) (lf 1008918473160163404) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 6125012668180596998164) (lf 2040053) (lf 2040053)) (node (lf 109960223064104) (lf 972886383511928902) (lf 109960223064104) (lf 109960223064104)))))) (node (node (node (node (node (lf 548869) (lf 9060401192) (lf 118759604551760) (lf 548869)) (node (lf 88253503491431971867082756) (lf 105558753935400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 1008918473160179788) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121147479) (lf 693635711844433940) (lf 8121147479) (lf 8121147479))) (node (node (lf 13490069641) (lf 1035927978913873974) (lf 13490069641) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 1008900880974118956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 134703462531104) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 891809493309505558) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 1035951068658057312) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 1117019159478976564) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1044925282630533128) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 108863999754272) (lf 3473723) (lf 3473723))) (node (node (lf 1946378261) (lf 900805693153017884) (lf 1946378261) (lf 1946378261)) (node (lf 6644359235) (lf 1116994970223198266) (lf 6644359235) (lf 6644359235)) (node (lf 135805189808295) (lf 675616912067182604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441009) (lf 1071957877524906022) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335431) (lf 819749699509993516) (lf 1044943978355015748) (lf 1335431)) (node (lf 56628540203047) (lf 125351037141032) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 126450683002964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303956300009) (lf 792727002838024212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81000834017453136398098442) (lf 102261695397899) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 1116987273641803820) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 134706147754094) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 891795194960723990) (lf 3211543) (lf 3211543))) (node (node (lf 10182981059645083369476) (lf 1117019160754192486) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559227) (lf 918834385179476022) (lf 12953559227) (lf 12953559227)) (node (lf 17181712600) (lf 127555161096200) (lf 17181712600) (lf 17181712600)) (node (lf 3211591) (lf 122052099571744) (lf 3211591) (lf 3211591))) (node (node (lf 4228128799) (lf 85769021210652) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 1026926274868314176) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 891789696731185164) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 127555698245674) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 8781623065464292442182) (lf 4630618117)) (node (lf 58827831877675) (lf 918828887084269612) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 125351439925334) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 8781532965983954173972) (lf 2007277) (lf 2007277))) (node (node (lf 385035) (lf 109956934729735) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 105558888153140) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 630578719991365640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309861) (lf 765696601867157530) (lf 3309861) (lf 3309861))) (node (node (lf 12416376981) (lf 774704904928591900) (lf 12416376981) (lf 12416376981)) (node (lf 4228341791) (lf 9150611981338590085174) (lf 4228341791) (lf 4228341791)) (node (lf 195719848296484) (lf 1044942874816839688) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473749) (lf 1071953479344177188) (lf 3473749) (lf 3473749))) (node (node (lf 10625756950164884652048) (lf 1008900880973791272) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026932878448541828) (lf 918844280784126024) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 1071953477733564428) (lf 7449960551) (lf 7449960551)) (node (lf 85771235426332) (lf 107763951337540) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 73735) (lf 7113965575) (lf 73735) (lf 73735)) (node (lf 164929764360204) (lf 864785692092792876) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 693636808134836246) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 123154631229524) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 1117004865827602484) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899888282) (lf 828744803935240200) (lf 14899888282) (lf 14899888282)) (node (lf 3375405) (lf 891802890870751264) (lf 3375405) (lf 3375405))) (node (node (lf 85231410240267290920763402) (lf 7379535384781250838556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 8412634134196832010298) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012120989734) (lf 666609712812425228) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 101166882275366) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 837769590141796392) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 109958277021768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 1071933684510752780) (lf 2023669) (lf 2023669)) (node (lf 1035913683047514123) (lf 127558248431710) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548875) (lf 126452897726504) (lf 999917876880851032) (lf 548875)) (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 8412724216084984234060) (lf 128106595147913) (lf 128106595147913)) (node (lf 974903) (lf 891794094777696276) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 100064887128118) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1116987273641623596) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 134701986922534) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 1071953478404653078) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 123154631311456) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 8264979114614571089974) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 8191102041038283653128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 104458973855776) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 918820091528314908) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 8412616123096857378880) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 675616915288408076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 7969885243834116915238) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 127556502814788) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 125351037157416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 1035951066443415636) (lf 13893198019) (lf 13893198019)) (node (lf 136905775325369) (lf 882802293920530452) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552868493) (lf 900825487650652224) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187603) (lf 1026920777309929524) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 134703328395332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 8781541974282720559126) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 864776894657396764) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 9150503894947532996662) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 891813890416492552) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 127557845057568) (lf 3342663) (lf 3342663))) (node (node (lf 6375596059) (lf 1008892085552283676) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 1008911876090413120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 738667310071709708) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 107764488994884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 100059182432267) (lf 1044953874362466378) (lf 9463472261)) (node (lf 102815948431523) (lf 1026915279751774252) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 136347495776342) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449862207) (lf 8191246162823429537812) (lf 7449862207) (lf 7449862207))) (node (node (lf 647215) (lf 1008916276754251848) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 105560230330420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 6124985639985762959368) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260711) (lf 84667764310042) (lf 3260711) (lf 3260711))) (node (node (lf 14564139159) (lf 918820090991247388) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405471) (lf 864793388674187322) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474179749) (lf 8191246156226359771144) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 127555698196516) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 100059182432296) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 8486421118188385828936) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040902862) (lf 972878683977744396) (lf 16040902862) (lf 16040902862)) (node (lf 85771235524636) (lf 909835988191756358) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1122439) (lf 136348502523956) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 864785693569187884) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 134705744773128) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 891795194289324054) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 7114227723) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 126450682986548) (lf 135801968320663) (lf 135801968320663)) (node (lf 794701) (lf 7969669054559328321544) (lf 794701) (lf 794701)) (node (lf 3522861) (lf 891803990382395424) (lf 3522861) (lf 3522861))) (node (node (lf 10671595675) (lf 8264979100320919928860) (lf 10671595675) (lf 10671595675)) (node (lf 106115557171377) (lf 102260353433658) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 792714907673067532) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359079) (lf 96768163971110) (lf 3359079) (lf 3359079))) (node (node (lf 8338730055520019054755) (lf 1008906378532012072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651)) (node (lf 1116978478555529244) (lf 999903583229689918) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7113867275) (lf 130857454469230) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1117002666804314152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 8486529206778466173004) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712130791) (lf 792723704303091732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 102263641767994) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8412724198492798189612) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 16443179184) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 1035953265466703883) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 864791191127326774) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288929) (lf 7305676339897124077576) (lf 6510288929) (lf 6510288929)) (node (lf 3473729) (lf 999906875724562464) (lf 3473729) (lf 3473729))) (node (node (lf 103914386137229) (lf 9150503880653881835548) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 918839882871832640) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 828747003226963980) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 127554489548838) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 94567328825388) (lf 1044957172494745668) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 125351439925288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448843) (lf 125351439925332) (lf 5436448843) (lf 5436448843)) (node (lf 9445854497302812360920) (lf 1071953478270435348) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 112711552966797) (lf 105558888153099) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 900822184887795764) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 134705745313866) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 127553415806998) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044682629126) (lf 85769020833820) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 100062672355382) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 10671579287) (lf 1035913683316555804) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8486511185782886891584) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 792727002301153292) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 118759605272664) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000375941) (lf 9060384820) (lf 127558247759952) (lf 10000375941)) (node (lf 837764100167843978) (lf 819749697295401004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1035951066711900256) (lf 1695823) (lf 1695823)) (node (lf 210014103650366) (lf 972858889278717972) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1302673) (lf 1117002667811340360) (lf 1302673) (lf 1302673)) (node (lf 101717107957911) (lf 109956934729780) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 7231790284410349322248) (lf 16711950553) (lf 16711950553)) (node (lf 3424553) (lf 891813891624452122) (lf 3424553) (lf 3424553))) (node (node (lf 14564139145) (lf 1116978477548339228) (lf 14564139145) (lf 14564139145)) (node (lf 105565935583390) (lf 7527172404258653405242) (lf 105565935583390) (lf 105565935583390)) (node (lf 9003056068993060733092) (lf 999873890375827464) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277145) (lf 7969885242734605287460) (lf 3277145) (lf 3277145))) (node (node (lf 3422871587) (lf 112155286732840) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1008916274136907848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963152) (lf 8781532961585907662860) (lf 24696963152) (lf 24696963152)) (node (lf 864776894657298443) (lf 1071965574777389126) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1122313) (lf 837769595577647158) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 900814490588217388) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770998051014) (lf 1103500665357533196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3547567) (lf 792723704437309462) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 123154362794070) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 125351037157428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 630813) (lf 7453178234893030866952) (lf 630813) (lf 630813)) (node (lf 3473717) (lf 891806189405683744) (lf 3473717) (lf 3473717))) (node (node (lf 12550660251) (lf 864776895999770652) (lf 12550660251) (lf 12550660251)) (node (lf 1153027620231151792) (lf 1116994970223018042) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805324288167) (lf 7305577262904345001996) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359083) (lf 855785095410728998) (lf 3359083) (lf 3359083))) (node (node (lf 29140078370853) (lf 864793387331960872) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 9150620998433449492552) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859763) (lf 675621313334919188) (lf 1859763) (lf 1859763)) (node (lf 100064618266664) (lf 127556503666756) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1335429) (lf 136347495235595) (lf 972881979022901310) (lf 1335429)) (node (lf 56627600613411) (lf 112157300195368) (lf 56627600613411) (lf 56627600613411)) (node (lf 1044953874296258696) (lf 9150621000632472748108) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 206716307161176) (lf 828753600833699860) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 42334217805837) (lf 1026922978682372154) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886352044) (lf 1026915280154820652) (lf 12886352044) (lf 12886352044)) (node (lf 5704818709) (lf 134703731834954) (lf 5704818709) (lf 5704818709)) (node (lf 3178773) (lf 8191210135125922136086) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122323) (lf 1117018061242564708) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221082) (lf 8265042165009354391606) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490649) (lf 891809492369981448) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 999907975236206624) (lf 3195205) (lf 3195205))) (node (node (lf 103364630315148) (lf 1035913683047972892) (lf 103364630315148) (lf 103364630315148)) (node (lf 42336097181763) (lf 918839884214009920) (lf 42336097181763) (lf 42336097181763)) (node (lf 1117020816129425608) (lf 8781343810401557757964) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3449251) (lf 855780697632653354) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 1035922479140667403) (lf 127556637032518) (lf 2483101701)) (node (lf 162730472685604) (lf 136347495776296) (lf 162730472685604) (lf 162730472685604)) (node (lf 44535388872717) (lf 136347495776340) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854496202495295672) (lf 7305766418486741418004) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7527046286980976582794) (lf 105560230330379) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328347856932) (lf 1116994970222805044) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769431) (lf 792710509358055432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 8781623039076013375510) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 774704903452196892) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 8412724203990356328502) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1044939576281907208) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 891809494249029668) (lf 3260753) (lf 3260753))) (node (node (lf 14966579351) (lf 864785690750451752) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649893058) (lf 9150611986836148224064) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927759) (lf 891809492638416908) (lf 7449927759) (lf 7449927759)) (node (lf 9060401163) (lf 104465416454206) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 13221666949) (lf 125351036878855) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 837764094328520748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (node (lf 141303889002688) (lf 8191327227616722354196) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302663) (lf 1117004866834595916) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 112155823800372) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005339) (lf 8191020976244990836744) (lf 14967005339) (lf 14967005339)) (node (lf 3195179) (lf 891797393983979546) (lf 3195179) (lf 3195179))) (node (node (lf 972878684649324680) (lf 8264961085922410414108) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 21475369022) (lf 900822187169611834) (lf 21475369022) (lf 21475369022)) (node (lf 61029808365639) (lf 1044957168468213768) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342687) (lf 127554355331108) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 125351036878888) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 1117002666804412488) (lf 113812943986883) (lf 113812943986883)) (node (lf 974899) (lf 8781541968785162420236) (lf 974899) (lf 974899)) (node (lf 85770967367708) (lf 130853695766608) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 79791760605864921497911300) (lf 100064618528822) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 134701986791446) (lf 6510223437) (lf 6510223437)) (node (lf 3227913) (lf 8191102048734865047574) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 126450683002891) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 1117015860944044084) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393488019486) (lf 891787497707929608) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522871) (lf 11811815456) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 9150593969139103825978) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539307) (lf 101166210482214) (lf 3539307) (lf 3539307))) (node (node (lf 55528894308389) (lf 1008908577555300392) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 1026932871938080844) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 6272586620770541846548) (lf 2007269) (lf 2007269)) (node (lf 112159246352424) (lf 999907981276201030) (lf 112159246352424) (lf 112159246352424)))))))
set_option maxRecDepth 524288 in
private def p32291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19328acd15900f546f612d820ea377023c07f817f02cd453e32f864c9c231bdc376c78b0dd936a66d4818102fe35e26d4cda9030a3842386c1ad0e1a450c0e251418b661132386c1ad00d60b2c8a743c38a9e0f0a1f6c07507d91ade8a086b686f31d74386437386f219141b947378e1e1cda8dcc6870d631e9c3584219843208ba8dbc025006208ca8dac0fd026946ce07c91b185fa0a928d7c0f9054946b60ff906aa357038c8b651a983ba08528d3c13f023546960ee8212a2d711cc8b551a380de014c044469988e2164a068c69901a1458e0359162a3431354293519f81f2009c00f86c9881e022234bc6c9014919a603380d100ce08cc34b82c70cd14676392867a8cc7019c049866322fd466e3c6871b0e320d923a4c749057d46668a181ca88530e0c21451978e4e1cce3d48732a32b0264072517980ce45e28c9c06723251a9606886a5026d464e03e800707a946465b585c716d1463e03980e4a31b0ffc242518b81b20a828c4c2cb0da1461e01d80a4a30b036415251838cfe1b828bfc45900ce0e0c8bf518180ce45fe1fc83d6a2fb11bc2e6517b813603928bcc00700f91a7634e80d0a2ef019c09b44298b4a10a28bac337038945ce33f873c8d271a4c0685171843208aa3c8c7ab0f2217928b7c067047a00fc03d516d8aba17428b5c5850ba143f61ae82a4a1cb038c2b985d08da3019c87e875d0da208a4008800521c943f603386830d5a43f28b4c17d038d1c2e3c0870aa2cf0d748b2c25b0539458e08281ab01220c2c1658167229e293c35a50eb802e034487586648dcb1d7437247218f2e1c82397c70f0e5d45861b582a4a2bf44ac85f91228d931b24068515d80b209cc8adc1df041d1a5634a80d0a0e7034424290730d2544de89b8364a2b31aa40e2515785b20dda8aac1dd21e5454e03380e9014201f48a8c67f0d15453e082813484930c2c124514d812209228a5d12b0db31e843c586d9047d1bce3d586f2a2930ce41af5147850a0a2c07b82a48e071eac381514580ce03bc0d281c5026a450e52786bea2831e04371513f81ae0a9289ec2ab218144d607b9134a2771b943ae868e8e030aac19c8700a27304845d5510b812a03dc13c910aa26f1e7438a513584f20a82899c6f722631e2c36c50d581a2435403e512f85560b043a4c6f90e361e9489546758cea1d22896c97102422dd2895c6030c4144a62ca858a8f3b1e7c3ce469b8d360342893c2fd06e91d163d58744a1670aac1604701861e0d7c8598700a24b183427e8654a2470aac15f512183720d6a88fc2b106860c3a3d6c7af0f5a430a350c6a10f5219f233cc2ab0cf1447623a85cc8cdf03d4337511b83ba083a88cc0e30b991b763d386dc8d9b1e5c36646a98d7e19fe3cb867e8cd319a4354511780d20344352813ca22b1ebc3805113857e444685f86208de71bcc15f46898f521a22887d0630ec944362a190db8bca436c3b2510b80b202e2880c09100d60754880824b0d961b7e3d486dea21301ac88046c98d261e9c343466f812a013c05c466d809e01440ce46638e5e0344337869c84031b2436886630cda19ec3968200a20f1a5c0684201840201fa882c37f220703441eb86970e531e5c394510183aa08aa354c6a9026943fe082866aa1fb01ec0018134a1f71a94068466b8cd60342527c7970d511a9635487970d2d19ae33586988403001c1eb41fd8f4e1a920fcc1f9040207f452750f980d200fc07790f780f643d606890d5a1aa19ea879c07305b208ca355c7810d6d19ae33586ab0269438687086c8a1e306ac09a50ef8b2e0852876c7a70d911ace3d486b28e4b1e9c39250eb8f521a52874c6bb038d439e35587810d9d439609a807b21c71a94870c7a70cf5437e35e90dd8f521a8286dc7af0f1d095604c8254a1b319b436850d78f621de63d5877884331b44068866d0d350846108801f043143563d38692a1a701cc0ee8232a1a31ed43c4c5d50ce719cc3c450cf89f21492866c61f0ce31e7433887870ba9432e30190b90ca5432603a838907d1419e0108035041d1bfe30190668cef19dc37f4679861e1c0433c87990c4142b6856870083d3079c0f485faa18f0cbc84e46758cea1e8a85cd0b90f5943160568454a187180c32a50a7a14e1c02860c2c1217f1e6c85ec7ab0de542ee3ce86710e2a0d7a3a5c74b217319e43cc8622a16f18441e984aea16b18642fe865b05fe18ea859c6790e2142c630786548df71ebc37d46f58dea0d843388714a15f1eb4856c7af0de142ae54b84ed151142a62de83d320811e4e3c985e4a14f1ebc3cc50a58e86428e3d7874aa1430c7c19082b904a5427e3cf86f4a13b02b40cd509b8756005c38e87a70cc1426632885d30f5a1ebc3c150978c1e0cec1675095803a00cc1e0509383c2077c19150918646423e04c81df04a509460ef827104a142361948322a1170cb4326508987ee35421f2c07507c9421e39590858f021aaa841c07508d642061f3856b8ad615d42fd507f81ba038401b507d80ea11ac1f24e5f88ea03926fcce5f1bf2129c727463f8cb618fa83dc6170c7941e6269863ea0ef01bc07c8088a0eb01bc20a8088a0e71e9c39c50718b6617ac837c3310c9941b6197864ca0d718842a190698f361d9e3d58766a0cf188432990658f32418e3d787aca0c31824311423b83ca08ea82fc225047d) (ReplayFast.packedGroup 6 0x472e02591ca8d43100424e86a100f94a2e07e81051ac91a863508124a513199433e46a580d21a928c1d18322994a1e03092858a9e0852941c061006d4a0629d927f8c3617ea93ec0d90b9949ee06c8235003e022293cc1b70222050a87dc1a521f604ea93bc1b906360d5293ac31b04ad49ce2d48335048a0c72938c5dd0ca1495e13e924d81ee02f2886d09f0e2942661a682b30639249605b819e924316f448bc48121312426295854291db159446dc75d0ec92296295910c90cb135c291483f8cb619323f3c5bb0ca50f263f388ed124a21942fe83c9121219321e4c08d01220f2448b85b1124220fc3bf86ef04c50f261e485b311b50f2641f83c9249a236a432c08f01220cac43288a505560c4c38386ed24ad0f263bf86ef079149be32d83030c75242632c8908a4db15043aa877a9023178c2a243c9811a024440843bf877e00841e4526b80b6111c47fc38b078123b647f879b0ef224823f3c7e709ea23b2188c339062149a6046809104c5248604980911241499e2fa85550aa601841c683c0a4cb13e486148ffa4b623b425d88fe92432484931c5bb0b55498619a831ea4bf05d4273525d8a7200da92dc6030c4549662ff91bea4a714e429b80369213494c48452558652193246dd25511b5495e04680910662098c41f525589e623b2929c4ed11d949460aa8198a49f0aac189524d8b5e248448b924b81260244923481184ca07ec40852498f3a1dea923c52d0b59448618d9120a48b00741075243871210141f25241838a47e4050523f80b602ea91ec05d042948ee3448726a4730f5c8ced19d00fd36ee14c8dbaa46f010c03480eb24661e5491ac1fd0d0d48ce0c580a0a46317fc10a522f80820fd41eb922da33a01f2915c04f017548a60db811102f5489e2d98452a44b13542905223814247e40e3522181f241d602a9074a43f06c41658134814b03b4023843f0149487601f807e8b0300cc086810f07da15ee2bd85810bf50e561ca83930bf5486e1c783c0a4330da4151422983a245bc8708228a42f101c1f3521584b60a7a909c071037a0392908c36b053944062a785a28efb0174880877ca41f0dbc326520d80760ffc21f807d24174544051520986ae0d6419582b30645481e1a780e4a40b070472f52038a361212900c37f07a947fe0848142a3fb00cc1f251fb838e028c8fcc6890d7947de23a85cea3eb11c41f551f38d461a2a8f8d17309091aa635481c6a3df0e248f6c47107c947ae3588168a3d30aac18651e7887e028a8f2c2c706a9478e1e285af08a1478634f86bb024607148efc2bf23bb42f4389835ea3b7146c0e351d9880e0f928ebc57107d9475609b90e7a1ce08ba8e9c54f0c6a168a140c28104fe19328e8c38907c9473e2018080a39b1c7c21983aca287144425281c7228604da09ec4ab027943a634990e8a397127409251c9a126083a8e3c17d025947161c483eca36b009c107518d8cfe01fa8c3c6670de10a1e1bf83d685070a1c3258282a3031b3439e5177871245c620383c4a2a7153c1e245e58e9e1792880c031025943e608281a30d161a1c3468a4f0d621b0409a8167038a0b1c183835d06a942261c483c4a1071c641b0438f871e0e342fd508180b20a0422580bca0f3096c05c42f980f6438c8e142f185e217cc17c470b8dc61c2c1a5466980e619a234bc08d0d2d1ebe03591708cf3182433c47ab80ea4202331c4610cc5080603682008f53069487c47a78722420a124c09104911e7e078918c8853024c2144797811a454a3cac1a523691b2603a86c88f2706948bb478f88b646023c5c08d230d1e0614791008efb01741074777880642223b9c5fd20f101fe033807e80f7019c03d407d80ce01f2040c0670101059e0478166845301ac11440a5811a0292125c091049505a6047816882d7023c0b543d980da0f621ebc06d07ad028604680a0884f024c21343d580da0f521eec06d07b90f6e03683da845b01ac116422f80d608ba115c06b045504f6034813c826f01a409b413980d204e209dc069027504d60348134884b024c21240a3811a028a053c08d014d0936048824c8ed31e7c3c947638f3e1dca37ec79f0df91b5e3cf86d68eab1e7c3b446e98f561ba200bc797002d1cc63cb87548d471e5c35146938f4e1a4a330c7a70cc11c6e3d387308e331c6c38c47098e361c2237cc71b0df11bbe38d86ee8db71c6c36d47618ec61d823a7c7630e9d1dd63c5877c8edf1e2c3ba476b8f161daa333c7af0ccd1d7e3d787768ebb1ebc3b7470f8e1e1d7a3adc70f0eb51d0638787408e471c3c39146c78eba1b1a3abc7810ead1b063c086c08ccb1ea4332471f8f521c7a362c7a90d8917963ca85e48ccf1e3c2f240178cce005a332c665002d19863308016a2b303bc0339158a3870414878c06921e146ee0d191baa0f717f483d42518132094231fc5fd0c7d02f604a80bc8aab17fc2aa423380e608ca218c09b086108de0398236846b01cc11a423980e608e212cc09904b1094e04c825284af026412b46378bfa18da1f3c07507cd050e03881428177025405d40b9812a02e205fc095017d154e2ff85528ab717fc2ad45578bfe155a2acc5ff0ab1022603780888c7317f431c463d8bfa18f231dc5fd0c7505ee04b817a87d301d41f443eb80ea0faa83ec39120f947060299076847701cc11d51bf8b5e)) (q (ReplayFast.packedGroup 6 0x12dc26188c8a65b07fc47d5187a30e0afa986c809100212dc40349158b2a166c9864885910a089448a484d909a0894431532b847a3492828c909207b21dc15f4f89854a3f6a74fc33505f534f6475822510f522064408225120d22e645c905100e234f475a4d3f9102241c11288089a7b01d469e84a7207933c603a807100de356c67884a71a9d34f669f80df1f123a7c181830106b234f443f4e9f9a7e0c0c0388d3f01be22d4995830106b221fc19d8e9ea65722d469f8f890602201c43f8859047a0b2c992c2c923bd3e2606f807306060c0445a835910fe0cec7c4532391fa21fc1128806a5ff038406f85049a7b01c40378cf1059634f245cc8b90c6a34fe07080df0a0a402245cc0df25fe0c0c18092fb06b24c0c0379323117234fc42d532380de13b445888571a7f0cec69f52ffa6464c0c994932301be038428284d9264a4bfc1ac8fef26564cb41e9930aa65b0cec457532b867622ea994c0e100ea01cc30b85cd0b214bfe06f80e10a0a4c94450861726164c9c1e992fea64f1364984532580ea3ffa991c0df00e601c4178861905ee22841598356a64316f43284d3f8552183c85887b10f6642f437e82bf059e08f469f531f86ba4c5a98ec33b21624c6e1af87190f6d24961988924a63305d40cc531781aa0a9298ac8b9262713b4458531180e601bc6ac8f97047a3d7a987c23d1e714c3643c822511a54c2e47b84ed11c54c26467930789da2312982c07500e60f4c7c9530391024c06276887aa5ff241c27688eaa5fb01d403992f6a5f7202497cc4ed10014bde29a858ea5eb01d40378d2f047a3d2a979c019004e0852978c01f0465464e340872b07f2464a977c20104554bb62fa85f903dd4b6e194831ea37303b40d7818523ce46e496d52eb86fe0fcc1ea52e983a24b9e14b822aa31b12148c6873ca5cb116421a92e3884a0eac39ac7210e694b8623983e6a5bf15e495452dd84de0a8296dc0ff030a05a296cc1e904654b5e195864ca5ab01a40d9869aa5a70a3c11752d181ea0222967c165084613a2966c75f0de142661939098a59701c4037815aa59301cc11a802d01c94b1e3cd87670a814b16193864ca117197484552c38bc60b0a960c3a7257f14b42a052bb874a1502959d2b30ed6150c2ee85e30c4242fc16152b38dee1e84161926d8bbe18828f1c64b0336066402b80bc906f14d441b51138aaa154c03088fe9d9716ec296926d0b4d3b2629687650ebe169a763c5b90a66169a762c3310b6602dc1444e0b876a0eec01b4dfd8ece37c63c285d49bdf3d947be85a51f0d36a62ea89091b4b1d543c34d8b8c2e228632d863890fb026c04a802f0036478c22748378b2e154a416c1fb0a8d209e23e85d29047026c04b84e88fe71fcc6c784351b151fce21c843b1d451fb614786928fa7135c31d47cba0c6194a3e3cdfd06061fcc3e3882d0fa6209c73382b10c1220d43e587ed097620da3f6c82302421f8e16087db8df21e9431147d38fa6399c43e47d3914200b4119836b1b4a399c6d485b30fb64aec3e947db8c121f8c3ed87ed0c4214b43cd87a10ece19cc2a0843d0bb536a619680950036026401682150515369645083711b2f0cb46cac5ff115316c432647d39b2a365c18587d291430cb404a809905120a0c2d88da490ef1dac37b482d86061fcc43b8609105a1e6c310482d8f8e20b46f88dfd06061fcc43b8e670faa0cb43048095013200b404b876704661fec31087a1226219cc6d481f111420a241b5823f1b2e1f4c1658def02fe06146c348a18b6222a470088a09b53399c3ea809b012a0264141836b1b2a1f4c4548da90b4a17526f8ce672575214615482c08f8f0c0c3f987c710ee1fec30488511b4307dc6c2c2a92225223e1a186fe8fa7025404b8d851b2d1f3e06e80db0136025c28284e88f8f0c0c3f98e67111e1f4c3e387cf0c1207dc8889122911f399c95d8d95048e036c1ad888f1b2d365604c8d951b4206040c28e0a9b43365404a80991ada05fc6d0487d8fa613d443e4def9bde358c0c08df08fe7399c3f984f511e9399e19792b89b27006c016820e9b0b364c1658def1cce062c6c24dfd81b600ac0a145698ad217ea6c9c095012e3b146fe818b1b25383612383130b5237fe3ba87069b2b025404c80971b2a3b1c0c58dfe911f0d0c4474e018a5a150a6d2c01b005a08526ccc6730bad365e04a80971b32365a168c60905a136669598e0d030a36926cbcd991d9519de04a80971d92365c0c58e0085a30b4431186770f494af68e0837aa57700ac00d812ca2a300ec03e91510f154ae604a809703354ade0908850a56b1da43d94e0381a60a826ccce0303163662959c17f030235ca958c1e504694abe8718134a55b016c05e45e18bba178425741eb83d607b42fd52ab8bf607b419152a983ba08d2953c06b03a2198290bc389242d4a962b083daa06704143524f178126118c3494d578a22146c6ab4207847a07441034f159e2a143c28d8f169e2b40cc2898f14a54703dc13680bca54306e418d817aa53f182c329529d88e60faa12bc26903be095a3d6c7ad0f314a6e2a39299a0d218822a2c52d0a894a5e8ca80e5012e0c8a94ac439086a35d2924d2490b514a4e33987a0a45b48b41ea519d88b60fe48ce83daa52300ec21c80a2a2770754050913b22994a3e0d5810502cd4a3607884590d49) (ReplayFast.packedGroup 6 0x3dec0d291531e9645bc34086c1238e071a72ccd5b1fe939363ed90b29c8700a400c83c50b5e0f02715c07502aa3c241fc8f069c533c441fc8f129c4701d471181551ffd388e1fc815520111536983854c9a8b07fc42d4cdf87de136a2a6c54d0a3a1334488806f11ca131c66f8e231a8a0fc46aa4e238a3a133448888e5098e01bc66f807119de15341ce86250f361d1425084a911ed337e28e84cd12222394263854d07de0fe4711905300e6454c7ca8cdf1eb9388e1fa83f92059153628e84cd122201d4037854d11ca131c9838d4d204a0ffc81d4e1b87de168a2a6c51d04321334488807500de009c47284c71c36153463e4e1b87de01d403981551ef640048a992f51011381e3cd8e05a17a21426fbc2cb203515366a68319267e337c2a64c7d80ea01cc7c793351f1915367ab84031ea90c6681f84032089086628e821900ea392c18c807500de33647288cd700e638841f7915319be386218cc21900ea01bc66c8e4b1ca2100c72680f119ae31f472780711bea01cc710851d07de035401480190a3e383c0d291530a9a0f1470c864d0a7e00fc0e8823d22de19f434086c50d8208240e381cb04b605f41ae8333017235dc0c0825d1c0a0c647144d3199ae0fbc669c02900320f0210cc21907f2396c10c851d19a60fd41fc8e431a62366c70d4d3180e6388c66fc23d1011334e1f7821907ea31ec1fd83f90a3a035403980710052006472c8df71c46390c72b851f1c2603bc0d291530a9a0f1470d864d0a7e00fc0e8823d22de19f434086c50d8208240e381cb04b605f41ae80b9066635ec0c0825d1c0e0c647154ccb80de01cc66780d5052a33548b08cd098c707640eb8666870b158414b91070e520f740098387070a445c16682c90f77187c2a4c6670f3108660378ccb00de01cc6678cdf00e233246318cd307de01d40328029003206940ad84b5260e147c26b8cdd19ae477c22d83f101e60f148a9854d0a92333432681d12676338c2b08297261a164c30d8d3119aa0b2c3dd8218a67703842e6530d924623ac47e84a9095a128433a861e8a3b01bc28384810a3a4c3466e53378e561ca48429107001604da986c507099a4c34240851d00de34cc0aa851d00de12046aa52f98a6a15527c4c5a30b4214d42ac476181aa168c2d882a08a3b4be428e8155266d1476240933d07f64cec27686250f361e8c85e87610a3a13c47c481f1058a215a9a0c29523113e2606a807300e23acc7ca8f5d034a00fc11e915906ba3e2299dd33d07f60fd499d92f90902133403980271f2a40b499f8f5d047a207299fc54f24794cf6266930d090201d481d533ba5f24cdc99d84cd261a01d40aa9044a6770fec97c93370902055482952f989024be472d4591a17a0b122c6c5910bde163297cc48100ea392c24083ef07ea390c0398e2322a6386c11e92f898f700a400c85ff078a31ea99bc07100de4c1c0b0532f9ff64bce1fa8ff4a2a700a400c91529d9b003c1ee4193804a00640c9812c9b37153c97947bd83161ef20c2cd9b1d9a06146d34d9b831605fc6cd532d83fa04d2993c6030ca14c66165829521f54c3626484bd12014c262d980b708a94c1e1f791f3899a136a89ec339218540ce1c18424a01f06ac8194d3181be0d9c1ac4cc18de61e6a45cd13d0c49213610285468f7b028c8f981248bc301bc04680930f7a33042238d30899b22e426685e1109a4bec8075305854a346297dc63501aa01d403782a51a320fe47d852399ab634ba917c06f1a71477e0378ce0a16f00540029238a14b241c69f9304909b22e480792ff1099403e99384cc8e870cac98c45e18606178497f90148bc3133426c93090bc2165485a811d1172403c3a1848111c91d0e26684b5117212043a1500f91720ffc8074747891242da3a1c8f7120e122485b90a50941178601480191172133485a84d9078a047425a806f23be233c4728903074e23dc24484a10e8e1d0c3b590a30a8217841fc8d2ca3bf13642409306a16b01bc0388158a01f22e403a806f07e234ba66bc07519ae0fe41ff8e4099af01d40378cd907e2335a6afc4ed10ad34f669e88009ab70fe41ff8ff2910b48ec051454d805200642a683c49103186417f88a0909b01d4037904907f2357a266d2ff09991dde8b7867b044e1a4a266c4cd117201cc0378019004e356c7cd92fb047a403c7b0905b0602220410a44cda61a01d40398071099a196c85a830325fe3e0c31d8fff1d2e185c8ef44cd899a01c4037830102c1133603a806f0032009c2668777083e166c2cc8215109a22140ff80d5054a01d40388f3f1cee477e2539322922b0aa48ef4777899a22e406a807500de1ddc1fb8403054a347a3bbc777115e2154467887911a2146c15481ff057e42f438983648eef01d403788810eee21e411288d30c2e4bf2440c595122a120444044cd80ea01cc266922f25fe3e42917c07500de4cbc20f859b245e216c25b8858a45f0064013821501aa0a9403980711cf63cd4253932c9ceb0dfc91744cd9172187406a807500e601bc00c8027266e107c2cd8215054a342499c845b266a01cc03880f1267639d425384cd0eae464a99dc07300e200fc73d807d094e1a043ab84cca67301d40398f6ca66f22e4462933580ea01cc03783f70806343245cd2ff11714cce0ff8f34a66301cc7b7532fa65e233c25c88f6a65f))) (q (q (ReplayFast.packedGroup 6 0x1d3e24087e08e9b064c08e90b48c5f479480d419581be03540128019032a31a405c447980ea4ce411e8f3e874300648da436781aa0dc414e41d980de01d40388ceb0326076467f81a501fa04dc52786bf1a9603cc24081c702fa062c662806f00ea035400c80b904b60d9c68b826d1a3d0d9e079806f00ea01c467581a501fa04dc52786bf0d4e1b7c0398d0d01be0094048828f03aa1a948a68479060e071c0bd817f19e90b260c582c8862f035400c827301710b2607580a283b3064c08e92cb096a18bc26b82c903b10b3602591b88593064c03780750c5e352c67f80f300e233ac0d2850701fa01cc6868065059a071c35f8a4f0f2a487c16382c8859b06340c942c9996634ea0ecc19300de01d4697862f0a0e33fc6a580f3062e31ac1f780d50032149432684f91c8635040ec817d0316331405d85b3017107660c9804b00de01d46a580f300e233ac0d2862f0a0e03f40398d0d00ca071c35f86a3149e04943ca848907420b2416684af0e9a1d3c3c887a303b218943e18016862f01bc03a807119d6069407e80731a1a037c0328ccd038e1afc35e8a4f0d661e5490f82c71a760d9c1aa8307062e46ec67a4ccd80ea01bc0c58cc501be035403a806f004a00640be817f1a2602e2665c18b23f51ef602180eb0f7918be03780751a5e01c46758ccb1a9a33fc1f780290032352c6668513199e18d4317830119860f1497e90a4999f01bc03a807119d6332c66f8d4c999b01d4037807119d6332c9838d4c9997129425e84c1099a2442663c07500de33f468083f119fd330e03a806f1aa2351c1f88d5889ff331c1f88cc2863334741f88d22832713fc0c9807500de0c646978d2d07e234ca354c07100de33a41f88cec8633064c27f831902aa01bc66b8cdc8ceb1aa403d44ff99960ffc27f8ccd0cea01d47254ccd99960ffc0c98075265d332e03a819309fe3fcc18c81551c8131ee29a85528e1f1e8431244ff87f2064c03a932f07de0c640c983f502aa31ec7228635199238ba1c2c4ff0e1e1aba0c9c3ef005200641e08385063205540c983850632396c1f782190c6a38cc664c7610eef4c5c1b8c371241d064e0c9877708ce0e1403783f919c233640378ccb0a9e33342418cc8999702340498cbd088e336a664c06f00e6333c0e88ccb00e233240d98065220e1b34671822f059633446738cd499c70384037855d0b7a173c6714cd98eee0fe41c2806f19c20c6431a8e1a8eef0e140c980750eee392c24080751ca20fbc7078d3100ea01c46fa806f19b233ec0d980f100e638840328d371aee111c7248f170cf6454c8b78e189a6f01d40388df500de336467d81b308ba03c4032808d01a21b040e5931f1c6133ee03980751c420a547188e3f19cf0dac98b4777870a19d60aa83188bc319d4312438580de064c1f7807300e2019469b8467070a34cc74a8f7f036612ac80591531e9a3c2401f823d01de01ec33d872503fa04ec3c9800b00261ddc1ee4385832634dc23383ef005200641e0843300de0c6427c807300e20fe49178d0b19ce17840d984ab19f603cc2898d570a4a18c425a806526320e144804d5780de01c47598ce69a6f064c03a8e391ff63c1c289806f00ea34bc7a58f069a4b181c3114319832601bc18c8d571a4a3e5427c806f07ee128c2908d3711ed3e5603a806f09f201c46a58d4d19d6143c252852111ed355e03a8d571f2a100c7e84f9580ea3f4a6abc3fb07f23f6a6aad0c10c4132ce06f865d06b10e161c290ca86df4a4c895431986320dbc6594d378a2234021b7c36f262d0c66038806f06320582681c07100de0582659c0751a6e32cc1fd8cef87f2401a659cffd18cf100c7fd431983260c641b8931686330fbc03a83190432319c65683f907ea0fec8164cad99660ffc656431989f21934291931707de01bc1b583191aae33bc1fb83030ec23ffa677c07100de340c6aa8cef0a263ace25588f69aaf119c039807100ca0fe41fd8f251f2a3acc80f80ef09561efc98c431987de01d46ab831906061d826abc4f900ea01c40378cff1a9a355c67584a511ed3ffe1fd8d589ebb07543d74e2b840a0b142a6c8770a8d064e2a681931c563d742934ff5851e4422114c23d04513e3e012801902593d7632e8f5d00ea4c5c7e884031fa53d7632e83f907f64c5c7ed4f57a256180c2e190650ca138ae0c9854d00ea01bc71585270cba4c5c68f4e2b9c56149c037865d262e3492715c06f07ee149c32e93171a45388e3d6912a9a6f01d40378d2f1a6a0fdc6994d1399ea31a6194817a98cf01d40378c6d18d60fcc634451da222214210cc029003217fc1e2419383260864037851d02aa34da28ec2190a9a064c711851d07de0354039806f0a3e38ac1f881551a16319c6968cfb1c8619347ab828f052a344c6958d1904d648627abc3f100de34b41f7802900320f0421985e101e601c467381a508b6035403286930d76072c1ae93049db303541504e2b832601bc71582189cb305d4159831e9c5705546994e238326086403a806f02aa34ba0c9c21903260ffc1ce807502aa4cba0c9c54d043214741f7807500e601c403280290032388c28f8e2b01de055472c83c51c8617fc32681931e963fec74a8ed91efe023c082900b22a63d3401f81d122de19ec0fe8661079a1e4a7a5c01907de03bc03a807300e200941fc8e932002) (ReplayFast.packedGroup 6 0xf3e1f7821900de348c3e18d5886cf0c641f7802900320f041f7831904321d342228777026601bc67c8319088e10cc099806f197e0694099819300de010c0758ccb0902348a128c31504a10c660c2813300de0d9c18c43cd8d7e1aec527869307a204da1b3c133073e1d340c2819307de01bc6638cc3034a18d43b08ed9262e3e2412d835d04f213fc021818b044303ac9204133830a0fe41fa8193073e1d341f78073096604cc317822106ce3e5c31a8cc926610d9e07783ef07ea0fe4259836708f218d427d83cd079d13ee8b78674879b0fbc1fa83f9096600f407e867b03fa1e4c66983cd0896111c3bb8fd91e82024c953447981de0fe41fa803d01fa0fbc032902f26223d7c03d81d10cf619f466981fd088e1e4c82683cd012619921b3c3ef07ea0fe425980d508f240bc8408fdd04f20d9a23cc3ef07ea0fe425986351b360f3e6648fc684430fd41fc83cf0442374c6cd8de484430fe41fa807304423e5c6cd8f8a8443062c04681f101de00f41f780650032009c27d807b04421a9c34491bd014108860d280ef007a03f43ca8793044208741e683d121d50f3e07783f9007a03f403980650d1e11e47cb83cf1ebd1a3e07783f901c2037c0398db51b5e45bc33d81fd069614146f1467599923d0227dc18b011a0694077803d01fa019433d867d0d0213ec0fe90dd0d820a543ca8123264a07121e7c08d079d18be1f783f507f212cc01e80fd00ea01cc0328e291de23ca43178dab011a03a46cd8ee9079f07441e7916f079a4a22317ccd308961ddc77f43cf83a208f404680e922de19ec0fe90ed254e04dc1e780cb045511e631a8cde8267135c28383ef07ea0fe40999317007a0354039802900323bfc7ee8fc71ede03bc0d283c522a614fc7a0823d22de074433a867d02fa062c3628dc120f20822099c4b300e60bf409984791fba3f1c7b79153047a3d02259c219195d11e61b88cc91c8640ba099c35d007a1fdc40088070fea04cc090915919123ca46648efe878744dc31243a18242238a1cfc19306f30474965434b83660c5e255813683b3409c1ff903e830b07640c98075062e3c1c77e81851db209f403a8c870eed061603a80711cde03f40398eef007a0fbc03280290032369c04680e9030a0d2c34580a10146096c21983a11dce45bc0e8867d0cca0e7c1e08f10869701d46d380e900e63bbc1f7867f22de3b9c79091531e220ffc78e418580ea369c07480711cde03f40398eef007a037c06a802502fa06140bd830708f23c340d882950596487c8c486ad047a0de4773834b06ba0a7412d826907863bda23cc02501be05ec18380d500ea0dac9508ef722ca0f0e03980751dde075414780e9011a0fbc03280290032453437086e50cfe005c347916f0f163b9c219839f1e420f0c788431780ea01c418b84b308f20694743447980ea3f440ec819301de00f41f783ff0902071c35f867f00f611e403a8fc522a63f52259c74d0c5e12040ec840307fe12cc18b819301de04741f780d500ea019401480190e960694386836b038e1afc14e8a4f124a1e5416383c1060a409497d90268e1b0fbc0c981d9062e18bc1ff874f08061d2c07e931f0e191d3e03a83ef00e631a463e474b80ea01c46408ea90f863ab2386c03d00ea06948a29159059608f480c901d22a63d42317c31703b2064c03a807300e23fec7c68ea701fa4c5c1ae836b1bee4512259c31703b2064c077811d07de01d4039807100de01943dc815902b61e8c2598f8d1d4e3b7c3a5928f060e18bc1ae836b0e1a406a317c07100ea3a9c0398f8d007a037c032874f0cf613ec0fe82950c5e1e523a7c07100ea3a9c0398f8d01de037c06a916f1eaa0a7413c825704b637647d480a122c643e480d474b834a03f4077803d0d6a1ac433f86a3149e45bc091921f0f2a0aa48f044b3896a1ee40ec819301de00f41f780650e9e141c26b874b0fba1f7c3f781a908ba122430381c70c3e1afc35d87990cfe293c34990a300f612cc3ca822118d51e8e3dc81d9032603bc1f780650f4631ac3f0874f0a0e1d2c0d4845d21d131ae03a807318d3324c3e18f928fc30a546738075195640743e1c63519911e8e01280df02f60c1c3dc807500e63e343d18295051e406c9508fa88f4701c403a8ea700e63e34077803d0032009c27d916f1eaa083c12d827904d2376489d8fa889f7069407e80ef00ca19ec34081fd0d261b043c981c70a0e13ec8f9431783b2064c07780df01aa01d40398025003205f40c5817f062e3e346ec8edf017205ec12d83070f46442c1368f551f5245bc0e8828f23051e8e03a8fd0862f076403a83ef00e2100c18b8c811d263aa4756863519923a1a18bc07507de01cc18b8c7d19263dec7c9863519923db218bc19302fa07641ff87a30806062c03a83ef062e372c6ee8c751bb618d46648dbe862f07640378193023a03540388019017602e42d9831702b20fbc3e182190eed1f0e03a8cad0eed0c5e18b80d5003202ec1ff8075088e3f1218bc7c301be00940bd830700ea1f8423d83168fc3024c7e747c380ea009414a828f1f7a4a847d0431781aa006405c825b034a03f4077803d00ea019434986950cd619ec36f807b08f2087418b914d1f411e8e0bf817d00ea035400c8c83030a3b5c76e80bb08961ddc76a474b896a135c3ee87df0fde1224303874b095d)) (q (ReplayFast.packedGroup 6 0x4786102929b109a177c81e51df80ae02e26a9cd530c49471e19a9136a37b0c0463551b9840a07fc4e351b58c3614f42fd519d840a07fc4e65193895a0c728c1c5f50be2460a8c6c2530645460e1188592a2cb41a430f5163823a2142852c533214945660fb8a30a04f409c2a251538b8e3b1c86b929ea28b17f415986190bf5344e6898252a2870bf4635513b83ee098289bd0bb0c41446e1598324a2230cec48a5109a5324afa87dcec721ae43024dfc20503fe26fa875c5f30466164a689c5391a25433625a8520a183171c30586508f770aa43dd50b983f641aa856c5e70bd21622854c1f7144d429e1599099069a186417f84ad05e542961e984c12149257e276895ea14b188c3d0876f0ac5420e295860520d541e615486130ccd353618f8623066a35343cc50658ab615541de925ca0c307fc4e2502d9d2a30b2813c8770589409698d8e48a03f0cac0ba84e70bea17e48488559088e066a80dc5f72121406630d82f6a01312ec2638be090230b1415f849f10213ffe1028cc1998241827ecc6230f361d9c85e8545093e0b127c5c32b02ea3e2a7e7c4ad18d53ea61028f9785520afa655c32b1955324e3228c929f2b12ec2628c409f27321c1958f8d82ea066a7c5c4e70bd619327aac6f905853d4619382b3069a0c7a7a6c5f109cd26460148878931f26447a6898f09de266a7a6c4f109ee2ff24c8c4f309da13d44c84f4b934613dc6024f21972a13dc4bb4999897e26625fdc4bf17f53c5e2e38c589e2312ec57a47db8fb62142784c2b325013c1e1c8846b08613bfe86190830f6d269625d89a499830aa46604ef78c2e164a777cd530c453ba6196883e9dcf00a446b48af805222ba76fcf890ab53b760b2924e9daf0aa41614ead8bfa19643264ea7a26e188a74ac4bf18493926307833b0ca5391608e8165033938fe0b6819a832b14cc30281949c730ce489590a723d138a61cc838b0aa538860f681df0aa9386e6e08e1999ea1eca703c4bb098e2f9a6fbc4c5098e2fb26fac3b9106d2ac619d8ab09b5f165429a8dae98f7165463d4de58f0a174a6e9c4810ba5370630593209b6b14b46344daf8c2e16226d3c5bd1781366e2de8c3a9aaf12fc2648bd49aa716443cd4d4da0c644926a5c021042935062f3864c9a7707fc95947778eee058269bc29b051920fe2fe883e9a63493c85691228f5b1eb43114d1786722e0a689c1df0ab134462c9858b0b320f92686c3b90ab134062dd90ca99ff42e48924cfd9c0e418267dd2630b7633e63ba87b50ca533de1de820d0ab133d63ce912a99db16f494f4ceb8f3644aa674c06921f5339e17e82f090ab00a442a4ce382ba104c0ac47d980521f62670c0291189337e24085da99bb079412c4b05821604b257cc4c3098a12dc5f44adb95b62c1457c84812151336e078918c99b303ac9114cd78352450a093c04b024d04ce075813299ab03c48c94cd387024b92668c0f12339160623985808cc703c43314ccf835e05aa103c03f040d333623492a4999703b48f34cc9808648ca663c0ed24190926148824888531184214479780761e5a3f7c1e70fdd084e03082128a3f116428f42c980860b22662c33b216132fe0e083588f2b01a43ca46c981f21b223c5c0e90f151dce32c87729967013c9684c87990e02f400f8252995f15843a74cad82ea13a2655c1751927139c2fc83229913023c048924e990f036412980350861320e23880e4990311c49214c7d840a099263ac8410b622462635c2b305e531a60ff854291ef21ac2dd88f71042024c046809104c61b9c5fac75f24c523de2d8886110d6492c476c7791be123960fd8908824f127409348478062007410a47ef85aa08da3f0c0cf07b51f0e2ed92930c491efe2fc82f68f73438c03e47a380a6446a1ecc37f07b11dde8ff81628ec311bc2e5474fa16e4bba3a6c1d525a51d2e02e812c8e1b401480b85a51f4d1b861fc81d88d5316f42dd8bf48d1f186c29a85888ceb0c8c13490908c5f37f42a3454981ea48aa109c2690a9e077c10941938c06064a28fc381086a109227fc35b06b20c9c19144b38ae24b82256c1e504a511162b9823885df026c03882ef05d207a42fd8399006d0f3e2de86530f661bf43b182cf0bc615921e6c52b121216f4476439f83d208d21b3c05b01710c66302852b258e188210cc21911ca12fc4714219898a12ec47b41958a9218820c2c56125cd00a61cf802906321d340c2819507de0864038806f1c861ddc672431987de06140148195043201c43a683f91d6e18d46648e88832b01c435483f507f23a8a0c9d0b90ca104ce0218cca80530d9c18c8133013a0fbc01480190782390c22841338e9a0e7c099831907de0864039806f0326344431a8cc91a11064e3a6813306320fbc10c806f1c86064c3bb8cf883270fbc18c802900320e7c22283c1032606143a6813306ce0f3c721845109ae141c22d8219096a03f403784b3095612b41e68093011e354c67b851f032a19321e6c0f3034a03f403283cd09f706340e344ad830a064c07e839f096a1d340998319079e116c22284d707de00a400c83c1096612b414b828f0326433408e85d50f0a1ba40c682630fde249442344b381e6069428380650f7e240409b8a4f26321afc0e58479a1761892222c1850e9a0e7c0998319079e0fbc24088f7095647ca1e8c4330781) (ReplayFast.packedGroup 6 0x40f681e8e00a337466c2ed53258bb636666cc835ea5df36942ed52b3a21a0b02930c4ed15e147fe29986130b7208942b2501b885613a27e6c1fb0c5d38861d38ad29ba707fc15490509a270e541f6485d8aa60184107463f90ba05d431f8e2110ae2bc48ff8d1309f2406c2dd85950b36374c57792b30f0521760ba863f065613b47108afd10b621748ff8d1309f24a3c80d85bb0cb63f32689c32b02ea47fc80f92612686344c9775261a3fe3884195883f02ea4d1a6ccc6730e2d2f462de925c92434a4c2ed491788461132450c423073a1132379d0dd0e4d18fe19592611b321bcc32d928f02ea228431f9324914317cc18188a08c7f1364181863e8de738846cc865b251e429c379859b0b2a47fc27c84ef124213b45e38917164d24865e88c1d165a183c4904fdf80b606726ccce21065636640ba91ff09f2407c266901b25de444c2fc84eb01363f7a977c175065638848ff84f9099a406c159934925dd4c96992918d2122007c01a83c10aad4d367058552a69716ec7244d99865636640ba91ff1a26407c9a1d1130bf24cee98384eaa41f02cc0cd511386b20c7a849c60b17c93666710928f0c6636642ca85c9053e16ec7dd4d998de6366427784ed1805344e195817523fe38842cd82b32692344a6ccc6f31c421654947863309da2fbe2e4829f18762f5e2de8fba91cf0eec2ab48d98a6643ec3b4842317ad1bce710817511b2196c94788e72126429c8ff84f90de6185c18186388de71bcc2798c2f1666182c29990c121f60aa43d884230f222f5e24384ea91cf38842ca88d90cb64a3c85391ff09f2424c37984f31b3230ba379ca7d18222ca450d90c1055207dc37948d997de05d49078bd7065638848ff84f9099a239c27988d91fbd239e27c84cd0656239c7efd349264a4cec8894d998b76430487d87b5086e36625ebce210b3616542e485bb17ae47fc27c84f3182243448604bd7853e2ff45eb847d1fbd483e5f79093a41e30c25f7ce2102ea4d2c9a78bef09f20cac266901b251e16ec9a1501b8b5e0cac80d83bd15f2424a9a1c5af099a2be47e6c5950b920a7c9a693430bf212642758fcd085a0ef4973534fa6960cac5d28bef09f24d34159931d16654d362dd92730ba94d2e710832b0b5e4a3c0ba8c3117722fbc27c934b263a2d029a5d325056618648c692ef2696166c9a18c4309722fb29a5c5b70b7a315c2ca82310b154d0e2ca8631053e17247f252738f0a1e0c3bc90630ca2195c2ee92729c434d0c7109261268b13b49a2534986564d1e80f91e301b214129a2c4ef15bd4d0e710926115c32bac2798ae0a4c33884930933da6864cf299fc5bb0c1e1942930d26123fe13e47109345065605d47a884ed09de300c59392d305524cfa9a2d34502ea49847a88e2109e6304c59482a90c1247fc27c85bb264e1ec43d990bd0f3a0b0424d8622a68b05d49308f51065630c459982a923fe13e42dd9327267f1ec485e920d05814986930933f1c424d0e2769342a1430d64850534389de301299fd2611c424cf661984f31829499e23684309a27344c19152619c4247fc27c926109da13bc60186030b764c9c3d987b50f3a19cc31185150bad4986195817524ce13cc6098b990b764c9c98e87b724c22ca2933c32b18622e942dd9327263a1edc59992618e320acc930835ea3ff05d48ff84e8a227444c93384eaa6774bbc80d82b90576382a99cc5350aad301e25d8c069a27344c1299335803e00d41e052efa64a42442aa527f8bfe14d493f4bc7978e13bc5eb509386564c942d785530aaa0edc84992ee9ba72bac6e98ad4a493492431053318c1e194a1e7c60f079d130e5a184c3164917862f084a0a65f0aa430482cea64b17dc29c918ca6432ccc2638b1e9c430cac0ba8bef203e16bc28280dd01c210ac23884751aae13ac1db83b9077a17c42fa85f9092200dc19184ad1c42164c2d0501f81b64a626abc42b08992fbe2d7901f19592be604a809b08a1008e04b802325e912f65f78af91aae12f298fd0531e5e144c82d5319a5ce0c72804c02701c92fbe98c900917dd4c666118c3309822f5a988c097005a46325f7cbef0972311225ecc2b097a2f7a986c5330b7216a2983c46d0a09245e2dd860f122d4c161958198a5f716ec0c952f5863e0c8404c92e6a5df0cac973803702e24632973c2b9057600da946c09325194b9614a8228a5c3049486f81c6a1ff01a487f52d38b764c9a94fc5330b8e49cc94f52d18b2a18f2965d31b0ca5450e1a69142a58f07dc15f501b8aa6406c2ad52b3a0c64302953c58f0b164a9623983e4a53307048504df58b5e37d2947c5ff0b5e4b5a944ce4906764c6a940c5bb24bb19c489546f38de61ec28fdc61905660cac8fd52418b76169c919c5dd0ca548be130922b8dda1c5c1af520d823a0662484c909241a13b48f9ca8d186e0814546832b02ea32ac2738c29048a17e418f8335224a1ec43748260921348346188c5323e6316c9078a9b040a0cac0ba922309ce310c62b85f90c1a16f4484831f0eca0cd43e552238c2e05d4655842d0856139c25685cd0bea344290cc1f71f2d483e2798c12935f483c4d7520da3fe4834907c4ed09e22682906d1ff135f30c427a89aea3ff32ac7c985af203d47ee18e84ad23793f3e84c834d1f9d47ce54d8c5323cf08148f2c603225641ac3cd85e30de5)))) (q (q (q (ReplayFast.packedGroup 6 0x1eee0ba8f510a5a1eec8d689ea8d3305d47a8824509da2aac5748af109fa244a284c69903da0cac0ba831f066a14242768c450c0633fc5424c45897e1314542450982ea180c195820509da2bbc25f85170a123bfc5d14aefa41a3bba34ccc15065605d431e831f0be217d41a9832b02ea0c8c2568245231a009c18f833509da4d145788ae9213a13f494b9273085616dc2e384e90d322bba60ac363065605d431e8323222617ac80f84e917de066c224914e922714b47c945458c4610ac3cc8cad20c649920f6c3630c7e31441b181ed2036316c54e8aff1226081415985449227244c1b1901b15fe07b41b18a9d040a316c0ba8f510a8b2d0c154860f0a8a3112489d01b06c62eec62d852d15fe2a7448981ed065605d477b831f064646345a1833506a609142798c15213a402421584eb195a13e4238847524e6460c78b501b89da07b247ac5f90c7907b61b18c3303da2bcc47a8b391fb305d47a848f5987e14b4195817511ea0c7c19085f9048a497c27c8f9291eb05d447888f5066a0d3c2778c05218e039421584eb1856121c9b087b322493e4e2dd933f21ae16a20f6c36318662bcc5d68c3f0a5a23c454788f5065605d42778c051dee2ce4159831f0646463419a8353048a12b40f6909d232a10ac2758cad0be213e4902847124e6164c2e38c3c9def08147d482a90c1e488c378866709f2121c92f4c5198aa13b461c470f8ed61c3a3ddc6090f75310e7ec84990936409a487c24504c11da630f90691c010d8e3b483630c7e30b4621890f06c618fc3b48c43214e2cfc6298afb0c1e31062dd82a90c7e0cac0ba90c718a6240c6209355091217c42fa85f9063e0c8c19a834f095a4654329842b0f6232b43c8847108ea14cc2c98c508f971f2c3c14c4386c618fc3b48a970656314c0ba8c4118860acc8fd8323066a16ec30682450ca61ec43748263013a066a621c76906c618fc59f8bb518a6242619d85bb20491da64848769121f196c2fe863f0b6a4b123b4c3630ed230c43b483631212429c5a0832b02ea183c8638afd0552242c4878c4326aa12242fa85f9063e0c8c19a834f095a46542158cad09f2481423890b11dee1ec49558c56921324241b18769188605d45dc8a9b15fa0814485832b26aa18342fc8323063e091419a909d04c224543738b4120c60d4c32a929709f2406a63ec2b3232631aa61acdfd1c012cee15491868a8b14b424486670eca1bc42a2849f05852bd6059819e91b305d4195842d241e4b9a3b4c175065618f448485f926220c7c191918d066a091484e936302ea0cac31e85f9064612b4122831f066a4c443b4848f0bea17c41b180e325323e4c0cd84e9013a108c923877f0dde31f48a98a988ed305d41b1832b0c7a17e418f8323066a091457a860d23e50d8e3b48363214e196c2fe863f065605d431e92c50bea17e42da9311063e0c8c8c690c7066a0d3c2569009085632b427c847508e23bdc59d84ed0caa2bb461b8b35186a1ecc15488d88ed34d7c1b190a70cb617f431f832b02ea18f496284870bea17e4988831f0646463419a834f095a13b42da9365218e30a459b90090c1a4494154842b0f661da4656852b08ea11c477b8c3aa6cb05d41958323048a0c7c1a78335231a4c442fe865b258a16d48639363a01210ac656935b89f24d6a9b0c2a90c2a1da29afc3630c7e0cac0ba863d0bf20c7c191918d004e09141a783350bfa196c96281750b6a431c8ca842b195a13e42768af126b716ec939535782ca06629a9c87718d14d262dd8651221f443c70052ab8a561e42939cfcd21ae195a938d2710b512cee306860f1675488e66290afa15e3e5a8f9c5bb19f333e47e6c52d0b513e4e2e68d109aaf16ec2d44c2783fe4d2256dd35d1c010d8e1b1890982ea0cac31e85f9231a0c8c00f8bef203e141406c80bd03352136955918c86c70d8c0ba863f06564d542f885f9091e4634191801f095a0f14484901f0a0a444c6ab8301109a0bdc0a4819892130cac0ba93550bf20c7c19a8323048a0d8c31f84e90846488c3b08909184e18fc0ba8adb09d1309e276915318692b6e2768c26921341f44848ada984f108c9ab91f3248e1dd43da912522a6309a1b1c36302ea18fc195863d0be217e4247918d0646007c25684d903320f1c5f7901f22261414180847105ee051420c4bef82ea3e4c274463d82ea0cac92f84eb203e4c1a1b1c63d065605d49aa85f9063e0cd431f84ed174e30dc61285bb224a13f493987b70bae1c6428c8362909b17e42f8864326a60c0431d463d865605d49aa85f9064613642f8909d054609148c6802721223f349ad9113232a0c04215863d0c7632b42cc864308ea355c228839d013a213427689c517de16ec0ff8f46909b0814426826526bb1bbc3b6535b82ea0cac9aa85f9064609149888fcd253213a42118909248e1dec3aa8e01040a07fc9acc4ed13893f3631f8fcd269f13b45764fcd865605d426c9359056618641809311231a0c7c31d802706a6190c84e80e5085611341ce934f09da2bc44ec85bb1f994d66195817526aa17c42fa85f9091e4c44191831f222612b419a80e3253217342748d11084613b49abcaf122a62bba9a9c17506564c44889929926a54d560ba832b09d6497c215901f0a094d4e27493518892066a9a7c4ed14914d267cb88771c014d1e1549343840a) (ReplayFast.packedGroup 6 0x16f48688ced066a242c69f8d450799242e039807105fe0bc22c6c07500e616642c6406580ca01cc03a858d0052233c2cc87c1922216fe92e85bb1215019606a82a50f82241c7ea85bf21aa24442d086050c421e84339821900c9435603a8071099a16f47eb8eb31d1d16fe48380d5054a01cc2de8f7480cb00a47ea807500e201bc0328223271a3f4c68f8e871fae10442df8fd11dfa3f1407881a5008243529c6c5610ba93f5603a80731fd23f542b08f728c17086447884b712210f3630583cca44f02dc913538b8cba149267bc5b319ed219632c8864999303ac664537d8b624df23e9c6190cb20c043e9466b80d219aa99bc069266d48b60d2936899ab0ffc020807c8f2733541fc90850f26004c001922ca01f023c807429b853603929c4c05f24352cb659684f3166d24864908620a70f017c1e052b392c613d459b4df7a5664d8a264cdf717ba1324618538584b20a2a84cd099069a09a41bb4d37815634da9c1c3392595482604b809b09d5008e19580970132036c9048022a70303d405e537f8ab6155429b83c09def1acc33e4bcb8c063bda2c1c5830bf52f1e197819e963f2f1c27684f31795163e30d858e89872c7c261537d8a72082c2aa537b9eee08f46954e9f9d3e44da8d3c129234d4de61238310a6ef091c1305069a0d212ec2638b8ca59b4b342d4536183ee4d829bac12b00c54dae04d936aa6e7070418f49f993f213cc4fd537194ce13b4535536f89da13bc5ca429d81aa0a728a7c173229d4db619a86fe9997011c665485d8bee078442e4d31848e34c2922c03124894dae1c58036a6d303f409b53218b4a092a58fd32109922c7a37ac6f5057d3bde3068ef6a6cf0bcc0a782faa6cb12ac807536386720d829b0c35f221a448a9afc42d08994d76248817326ba499c275535d89ca139c218817320fd2c7e58d8b1f098a2c929adc5f1254d4aee30d930f0bf5499693292baa6ab00f403e535183ee08fa99fc1f722454c9e5d6833916ed4c46179930f856a4c3a8c9c07323254c3e15b8036a60b00a43fe52bb96aa0d0c58c489d912e227425b889aa55702dc22844c389862ce294cc4c716b54a5e7b3930f1a310af615e838ea4e72d3c1a18b12a4cb0cec19c8b108f671bf43d95247821a043c2fd4c418c063102915c5950c2e163a911cd5d0f2e37aa907c30105e5483644e84fd113542be8578e48a3f7089484b51f3867233b28c9c07101be0d5c17851878156066a8a7c49109cd16462c88784a2270ce437f50d7850a02ac15250cb866e24524ebc9d709e62762863c3210382482270cce19264d407e19880ab05360a2246cc363096a23640f68e958cba149a46cc363096a3a541598175203e2362861c4f9244942e62dd833b0dfd4286301849922112a1630388c894e729cc26384bb14e929ce54284c114e5381e7038bdd098230a2834cb8b09822e8a74ac363096a0cac0ba901f222617e474a9026a03f07b4195901f0a4115362a682bea0c314b495d45ad848a16b2813c17509d53bde3058c4c8b5b108c2d64d4d81ae0d62284c52d0b4d0d8e0f683630cba0cac28485f90bda19346a685b495df07b447ac65d06560d34893450982ea23d428443639dee0cac0f6836302ea0c7c19a832315de12b430e925b21961e6c3cc85b70e8a418c86184f924be32b42438199244a047483e85a3094216341d386a8a04b181c89b501b8c36162a577cd0115e22a34102860315dd40263d08f938ce63bba78bc33b06bd3bfe2dd867124b53bbe2dd85d48c7f0ea431f436386c617b41958eff0b6a19340f6865d056617e47774eff8bda17e40f6832b1dee19743268d4d8656353277bc2b30bf207b4777c32b02ea497c27585031d2b026c8504de5840a41826a6c17526a213aa621c7671bc92fbe2dd8c34967707ec61a450983da1974195918d06464c140cd801f254614241bd436396760d8c6218bef09e630825f7c32b02ea0c8c122831f066a4d6c5f74c43987e30ac306832b02ea0c7c1918335048a47ca59dcb3b188533fe195816d203d310e47a8c43178a2a9c1958175063e0c8c19a824503360274915826298ab4d741334c4383da0cac0ba831f06460cd412288d90a060d4c6568423248e1dd43da87e7188318343078b3c9227185c4894c1586a6236259dc1ed1663196426b85269227196426985990c6d241632c84d30a4d23d61958175063e0d3c46cc32b262207b40ba918d213a009c072842b0a0232b231fc3a717a515161d2882c8a1305542934363865607b42da8eac83db23d4284863f03da240c4828c2d09e6303c0ba83630bf2236427543638a1207b431f8c2d02ea13cc607836318aa0cac8c6909d122605d4195831f066a180c48283530a8a4022489c50903da18fc6168afb09e6303c1b18c550c06314c59f8c41182923d6284863f03da0d8c62a8f9518591eee2768c368e1f0e7420e41ed91ea07b427685090c7e0cac3878c2502ea180c6a6470f9f2a3a52284c8f50e1e14243dd8a9b040a47940f647bb8a121c3c0f6852d0c0646b48dc8c4314491c3e2848afd0a1229343dd86030e1e27723ddc50906c62bfa3d6ce1925a51c3e29690b88d33180c3d6463d8e1e150a284c50903da180c19581750c7a3d4418f8323090e1a643dd84bf098a31145988c29040a14b459d47bb866a18f4243860309da1eec61484fd1c45)) (q (ReplayFast.packedGroup 6 0x410e97785469fdb06ec9b94feb9a4e3dcc11e8f449fc3116c22f8fd69fab192c0cd4f9b81fa069497047358702109c39a83ac9f23013c9c04f6186860ac41864f598c1218822adc5af0ab50e6e216839a9e9b07741758232995f11a46574f2d894e48b278fc1a701e61a7244cd2b711313bde51c89e5040a2732557c1f703f62c0a520ca41155e07dc52a4a4183fe07ec5204ef381d6062c16491f903993aee01f807c9d57041409b4e97820a05a273fc32f0335393e26086070c3e42fc9634e4d8a9e085a721c38308c20f5a712c03b00f90c3e158830e9bf306ec0bd42bd806a00cc15e4de9834a466409a4da99ef60b2c7f547238e461a426d2c053042a083c6b0c5b10aa5357e07991da9a9f14d42ca85549a7f07941194d0f88d60e441f64cf18882099a673d31b19d933161fb920299870e6427584e70aae318e1c5926685a701a403582d292230c9c27384eb08da0e2c90392f4842f018410b490b8462083a1ccc5f509ce13ac1cc926692074ad432a489d8b76310c700489b8b7a36a2445c47d074a174c6d285408e170d441b941db8612076c385914c90f701849b548098cb2134c31b47ef807a03fc0bf80ef02d23bdc03e47e98fde0fb4689803505c208da3f2c1b3094a4da23efc46725d51bd622d84a725d51a86230838307a912c607f81a302d112a601e86a0827b06cc09e436186fe0fcc178c49d0755086616492350f2907663038e4c8327357c0e1821906c24c2c03281d9096a13f40c985b705e10766254821906c24c2c0ec84b501c2037c282806502aa13f474b802900e601c403784fd03261bd473f8ef31a1e12c471246f580ea01c42b08d4f1e3e3aac72784b181de1e5401e87b88953070c10c8361261612d40328d250f32418c30380e101be141403a8071055213f489281930b6e0bc425482cb0ac23aaa254c07500e601c47c88e7f0abe12a433342f18c0e13b403a8073100223ac2c985350a5246b447441d9896a0194692879920c6038406f850503b212d40328d250f32418c039807109fa44940c9833505e216ec44541d980e613f40ec912486c30194488821900ca133426c8d3e843301c403784b102be12c407080df0a0a019403a807300e20d84301821924b61e64831930b09fa44948218f9b1d7637e443d82950952390c07e81b1026a318c873421984320d8603287df06c213f425b84cd11e10d863ef80650386037c06a806f10b22404266851124de0c041b088b5054a21fc1ac8ce7100e1c5415486f50dfa425c11e8d1a8fbf070c3ef890101be03549378301054a0d646738fc086c349bc18088b519ce0d823efc06509fa133448847dd9d1612ac7e9460b82ea17e418f44b181c2037c282806500e6009400c8027025a05f498584fd19e213343058f9b00523cb407784b110f60a541148fe11ec2083c12d82790f2e37a2258c4fd0d3224420ecccc31f05070e3ee84cd0be24bfc3ef84e702ca497c03286191206070c28881d90c3a12c444e911f0e061c4c9b147df838612d4038806f1f1e056a3eec1c30432070c30589008c5b05d41959250838718b426681c3120d18b60ec81c30962019406f8809120218641ac8903067600a448584d91fda18b481144b180ca230426684fd1169070e0ec931500ca12c43ee85f109f2139c0b287e50386019427c86010c461e6c38184fd0be21fa41d087de8fd317c419c87df8fbe497c44d47e58c023a9a3eec4b100ca13f442c44b180ca076430080e101be188c3cc90630962186c28287dd1b8222ea3eec6010c4613c430d879920c61a6419c87dd0fca43043f447dd8be2497c3ee44b180ca4c046b086010c461e648318cc4891b03f424684b09ac301940ec931299cf22d419d887e912f05d4168c32b063d07660ec821905a121ee03980711f360b2c75d47dd9b82228a168cd6102ca038406f850505a2357c03281d90c021f746738335069a19543d88703074213b444b47dd8be213b443d86990686225c92f87dc9ac3038406f85051e99339e039807119cd1f7627887dc9a9f01d40378d4f0ac23582759c12110a10e86155830e85a30b440d98d5f03b22024759920d05561804038806f0432188c3f1879b023a03f49b483a10e061a9c359816902b2447c17e887e9d67019440484f91abe076430085f124be1f7c759890305520e8410c87e29d6701cc038834d19cd0b46168880989fa0192168c1d91abe0b4443f861b11fa0bf40398071101239f2168c4f90c0217c415482190c460b443cd8343217a483492f87df07422142257c489095d357e6af80649d2f16dc0c94e438ac2064a661c07105963a5a488c4ed11e107660ec890791e218ae276806483b3133497f865b122218ac26c85e70be2019403a890b09ce241c7218cc303b21b846a2c3f5205d34fe014890a9223186406f806f06061dda485c4fd1191241e06f8025258a1934197817a920713f443f48cf80e601c42fb85ef05ed216e1558666901301d403980711d260bc42b0936c8f8316f4757406580ca20222dfc2b1066e0b3a2c6c07500e601c430d858f0bee0bea032c7c10052233c42d806500ea01c400c8027099a0f342cc8903042a07fc73c8eb31eb10f3629a807500e648aa032c06501c2173a032c0650b7e24442668029119e163448385bd00ea01c41e689030b363b0c759904a879b00a4467858d120e) (ReplayFast.packedGroup 6 0x1ea665e87a91b0211a42bc8d768fd3360465e80ef1ae6068403387e9058e434c69f82391ad235b42bc85731aee360c23493110cfe3aec1fc8d7a8fd3360465e80ef1ae6038c6388d7121ca360ca0f8d770af21fa2a0fc1a1053211a4a0f84ab1afe06ec6b2928b2843023c335541fa66e33a4048800f1ada0f742ae92b0a5bf360465e80ef03ba4b7c9548d770aba15cc6c184691cea4a1c6ba53ef837635fa9ebc269054148461638232a33f00d4016801f01124f5c6bb93ef07c6484c0ae919f242235ba9ebc01f01120fbc0f28d6d1b060a4c048823103ba00c42ae846927ae0f6ca0f94191ac5507e6b381a5266e50760798d7aa7af00c4a0c8d6327ae12ac0e08d7e826307946b6809103ba35a46b1941d095635fc0e7855d283e35e40988d7aa83f08c40f281e70382138427f53d79ad2358c2538d7d095635fc0e7802d004e03942368d7b1af204c4332d3d7197904c61c1806d007e45fc331872702621992a0ec1e51ada07746b48035005a009c1498d83283648146bf84ab1aee16149df541b8526360c6b7940d268150660de8142a36346c469f54179a7e35b28d8c0f9236235c2a0ac1dd2509504e954823927f635a28eac381084d445e1c183d6801b06c403482cb001a441c88b86cd002208ba006c00b001a4752a07d4031add50362b98d80a1c3438403f53419af6503407380f9197a35ec6b393411ad6504c6bb940f0469504e6b380f9197a069404880671af6039c1fc879309563aec6bf867b0d260a4ca08d1f71b05503e01a80d907d9503622c845b281735e46878d76a68302440d2828f047a08a43d49341058e11746b88d731afe32fe1b58cbea81335c48aa8d68a80f103c2bc927b07cd501600d809b01a635e46c080891af6103c9fb8d76a80701bc07c80e4a803359c04282c700ce01dc073816305be0bf416d8d6b1ae60a540d38693045202446b493ff9ada4ff6134829ea62302441489106810b02149fe8087829e35c2042cd7b029601c422d845908be35dc6bc8d8301360e44687907d010e186c2c2808526214ff622b8c7102c60b8c16b8d7b1b02116c22f8d771b0615c4689517ba2f635e2043c4570136116c22e845f1aee35fc6c1839107ca021c90253fb847a35c416f8d6aa5070e3c94153f7a7f635bc079838308b201bc07c9221252a4fdc6bf93fd034e06940d18d731ac635940a680971afa48146628d830e7a1ca41eb856124f20bac6b553fda4424a5407c93d901e6116428d8cc50e7e1b0487ed0fd03954fde910929501e6116428984850e7a1ca49fb53fb87ee4f629fbc6a10956128c6b1814d1af911166bd81e50062359c12d8d6d04620c1c0e7845b01e611146c1829327ed111611884451b014fe61b58d70a7ef01b4048914d0dbe1a540d281431ac5467e0f281dd0506467c6c053f588be360a9f8d3f1003e02249f9c40f1b014fc607c8d6ea7df10349f6c3e501b202229f5c0f100fd4fa60d38d66a7cf0b7c6b853e5a5e202229f1c2d91ae14f868e18d64a7bf10249d54f5d81223d729eec2c727b735b493b8d64a7b335f49ebc1571ae132be1fc8caea31346246b153d58656067a9e9d2b11ad94f466b381a324f235922b7c14b1ae115a62b785688967101c25953cf866202ac0cf510d86be44349634d179a2e2efa58acb1506862d4272ad3cf1caa10ec6bd53cf887e10d46bc4735886a1cd29e6c5ff23514f2e0d284a702754f2607e866aa74b02449d253c780c20f1a8a8c0e922a14f1602b812ca4df016c2ff926ea7871cec3998426a783017c096526f871649ba9dfc47307d94ef625d8be2a7774ac4954828aa493016c92453b98d4a4cdc9dbc01307a94ed67a78f85047a34e231bc4d70c6d4ece19c833b161d4ec627684f1126545d64e989bf1415424e306909282cf041434586870d1a293c35886c1238645d40b353af87f20fc46a353ad81f24eae02a8088842f0f1401a8216a753026c04a83b9089d4e9e04a80990c86191414553a5852219aa837c5b320dd4e8e01783ec9bef0aac6fb53a18bfe4e7e2d8908aa73b16bc57c539b8132025c159908ca73344742c453978302071a06ec0dd01b614129cac099012e4e429c9c099012e0ca41905391864e0c829c7c2a505054e3606e85cca0cb16bc83253818b5e154a892c535224925be9c0896f09da25aa9c0c4f109ea2dc29b9c033091e37e62758df909c933b6676897ea6db197c30c8358a6c72e942788976a637459495f5319934613b44d8531589e213b44ce4ecb88aa11441ce84231d954bd619492f5049e4c6297ac03702f24bd2989c42b0a021392985c28b01ee02ea8bbc5ff193645dc64e530181e239d297fc0f1194104e607e813883af07440eb82bea373074411e822c9b0b18246c2515993ba2bec0fd8a4c952f46e48ac8a96a5df178c15f52e18bfe17f42d147518e4a1d4286dd0db0a814ade14b8ca6a56b1a24164471d8e4a1c72937c447078d221607686a108722212928c0f119a949262ff9088a46b1904293436180960d82916c61b05f548ae15582470625443e88787e6a41b07fc8af4e299c5210c2901cf851d320b2c7f851f98a6616e492451dba2664d428d6c75d0de1466619b835e95b72b6c9bb51259a7e164a86ad247006d07a62fd859303d24352873c24f211943561728232a18307fc8f250bf8b62155284bc47d0bb5))) (q (q (ReplayFast.packedGroup 6 0x4d0426e82ef1ac5446622d87a91ce944166bb8d75001a11b4a018cbd08b61ea48fb855d1ce9438e239800d2806006c3648d809cab03bc03e413d827a37a60d48d66827b0fe43d4846900da0a4c04880d10d261a74842867b0e5e39546f485611ad64aa411c8d69058e00fc03f94131ac612ac9db813c9bd30244149846900da1ea434e872f0d2619ec1fc8de89cab01b43d4869d0e5e1a4c33d83f90aba37a68bc878e99af1ea403692211ace35d40d483f122091ee615082a508da1d6c6bc917f0e4e1ccc3dc84291ad927b626f81e88f7311b46bc917f0e5e1a141fc832d0f5209a469f81e504de35a49c2803f069a01fc6b993fb0532358c0d886628ec30a4c990475b8aba1d3c6b58239054a0a8419693bb0b62167417f8d708e9f15742b09410862f4cdc1ea41bda3da360401086c91add0506a07800d828232f400683ef1af6035c6b881571afa4eac1fe8d74828300346bd83171aee038c20183ff223235f2006cd7b0f520c5c6bb81411ad6003422f845d08b2360c6bf8d79037e07040dd83911ac635cc6b282cb037a32f48e190851b021a04259866599aa35d20decd7b001a11646bc83171aee06f46be81cb881a41f20dec1411ad635ec006845d1afe07046b981bf1ac60b2c6b381bb25161ea428d89ed1bd100366bd87a90342359c0068d73037a06e40e08d63251635fc28981cb1afa129466b81370d5e1d6c27a84ca83971d84332400d9af61ea43a78761197a00346b381411ad601ac0d0829501a21b043dc8d63037e35fc28981cb13db035c1ae82a51add1ee60a08d6b00d635ec3d4800d03420a5488386cd059608bc008866a801b35ec3d483171aee05046b580e30126023c0638d791aca0e440db81b90376358c6b98d7f001a12941f2840d1af91d866bd87a9028235ac3b0808f0002002c6b281b70372358c6b987b9243d1d866c08d671af61ea418b8d77028235ac07189ed1b0615c490b8d7521c60a546b981c10ec235fc66a8e550a2647c28b6c7410909438e07183171aee27b46c18571242e35d46bd87a9028235ac03581a1199b441c33f8cd493db35ec3d483171aee05046b5806b0342038c14b91070cfe33546ba87e9871247623d4c0f31acd1d3e2ae83171aee1d3c65e93f3062e35dc07183ea8e9f1d3c0a08d6b052a089c1118d7321c61ea23a7c55d062e35dc071874f1aea485c6c0474f9af605046b5806b0342010466a89ed0cf608940fe8693011e002c6b28135036e358a18bcd7b028235ac03581a101c6116c18b8d63037a06dc0df8d731aca35fc6b38295011e03cc88387290fd232f41fc8ccd0e9e128c6be91ab1b0645b41eb837f1b0210446ba51ab9af61fa465e83f9028235ac03583171ac6359c079845b036e359404781a1037a35cc14a91070cfe1ca42b0919f80fa001c1eb474f828235ac18b8d63037a35cc14a81a1036e35940478d7b1ace03cc03587e9197a0fe422d91070e52467c3a785612356360a3a7c74f07ae08f41bf8d691ae236048e98d74999b05046b583171ac606f46b98295034206dc6b2808f1af6359c079806b0fd232f41fc845b220e1ca40718ccc8fd30c5c6b187e9029a467a957c3f12401467e6bd83171ac6359c0df8d7f0a2635f429083f709462f823f4cd7b08b60c5c6b181b71aca023c0d081411ad601ac6b380f3037a35cc14a91070e5206fc6bf80e307de1fa46be84a3199b0f6c6669188862f35ec22d81411ad606846b380f3062e12ac6bf81c1037635cc6b2928b052a0b2ca1047e9882e360218bcd7b1ace116c0798793197a4f646b384a71af60fdc22d80f30a360c5c35787410eb6121427984ca862f05046b593cb062e1fa28c4c55d0b9e360a871d0e3010144669218d7493db05046b5806b034243dc0478d65036e06e44f641eb83d609624f6d1891ae51fa61658d72862f06840de81b90382358c94583171afd1ea60de81b927c2358a0a0c7a9028232f49f389ec828305043d48d6701de06dc6b281bd1ae61fa406b807b0cf61b74a1493e70f5105063d480df01b631c401f80411ad235d40ee82350466186c1748141250543969f18d7293fb15e411a47a993fa359c6b187a921ca360a3d4ccbd283e1ea401f92df1ad11ea63f487a901de068488c807b00164aba88cc0670fd2068407787a905f243dc6b28299037235ca4fed42513db1fa469f823303ce4fc46bb89fd1ac635c40ab8d7d094e359c4f687a92232360a4fecd6d037a06dc0df814d1ae635941928d7f1afa0c2c25189fc8fd3467c6b1856f0fd1467e8cf94250fd14fbe357872f07b5467e11980350fd2467ca038d80a33f44646bb8233003e035c3f4808907de08e42ae81a11b06467c2348d731ae2055c6be84a707b61cac842813727de4a2aa12cd71236635ba3f4ccbd284a4aa411c8d6927f6358c6b882d90fd150966c08cbd00ce068406b855d0ae615e42bb8d831aee11a4a128d63037a06dc6b98d651ace0a6404780ef1cea1a546ba86df284e50a61198d3f039e35b4124825b054235baa13c0df01b631c411893fb05d205049418d68a84b035c6b782a51ae235bc1b587e98fd2359aa11d08702755036a068234a1cb43946c0541f88be35eaa0ec4ab07b54fbe32793ee8f530b1c69f8d6d0526024411981dd1ad2007c11c81a101ae35c43d4808927e2055c1f78d771afa11a4253941d2771) (ReplayFast.packedGroup 6 0x15ea09ec2a518e20802063c0631aee050465e8c711af604f415082a508de35e48bf872f0d0a031c01f8d6904f6080209ecd77028232f46bd8c711b0606146bc846d1afe04f46b692dd054a08061b88d70830b115c6bb8063028232f46bd83f90f5242dc1008d83030a35ac6c084230f7211da063c3f927d5018e15282a10ade35ac2ae8d81001a35ec06383e71aee01d40318d6d01220a3c1ef8d7f08e24e8c07243df880e35d40a08cbd1bd23332031cd81080e01d40a08001001a09a48ca806307be336c83f43e78ade35ac2ae83e6818f15bc6b5855d018e35dc1f3c5610b92360a104c23d03a200fc9f582090d8e1a0a063c55d001a0f9c23880c708e6360a063cd7f27f2031a1f3c07501ca00bc1f3456f9af615746c092b11ada17246c1856f1aee050465e813d0eb635fa2b7c5691af50fae8dc803f21c105060a08d80862f35bc9eb8d6885df0a8412d8760801f116c0d283f7094e0bbc00793b8828305046b742ef87ee0c5a0dec40f0af249ec1f541419ace50140de8d83028235c20decd7b1ace003487186651aee4fdc6bc41419ace50140a092211af6359c2078d7719ae4fdc6bf82ef1af105069108d750ade358c0ab8d7d0282129c2528d77037a35fa0a0cd7b1afa0ff46b3851b17c214840de8d7727ee35e423681408ccb11bca01457b82f6359218bc1a5094e0c5a143c45b07e20a1a2b4cd8119b627f2259c23908cb35ec1aacd71058e0b7c16c82e105aa358c8b58d7284af15cc964421d871212ca063c64f1ae500060008d77018e034622d8d7a818f1b8c0688d63018e05ae0d28d66818f15ec0688d6308ca35ac3328d71058e19a46b980011aee15a46bf816b1aca01a4063800d0d2a1b7c3a78257043a35bc1b5927706aa35b418392152299095e2328d6b02d635940638f5d0f5e35b40e8831b1ad2095c6b7466981a2358c2328d6b059619960688d63018e03ec2bd866a88cb119465e8031284a08ca232c0d11ac61b8c06380fb006215ec33481b11ae600c4232457b8ad235fc0b58d65012613846bc456981a2358c0d980011aee12ac06380fb0dc61a940b58d65006202446b6817904b105ae6b7816b1ad603446b181ab011e00046bb80c701f61b8c6bd845b1ae24d943358d7f058e0b2c65f8d7282d700c40b5823488cb4f8c119416b8dc636042b9816b000235dc6c1846901a2358c04781ab01f6031c335400181a2358c00084651ad635c41658d73058e00346b7836b06b111960b58000822f03641f24001800211c46bf80d11ac6115c0d98d7b0f5203ec063846b1af2024c3354001806600041f240c580fa0016002822e800315a465e8117210a1a042328d6f018a00022b4cd7b1ade000487193f488cb360420386651af5045e08b80cd000235ba08bc0d11ac603ec09a400181a2358c06380fb00660094015800d18e20394a0180e7197a359c0d281350cd6421404780010d02359403e811702320fbc3d58d8082d700c490840d180560094006816b01ca03446b98d6f1ae20b6c1b58d4c86170b6c6b8416b81b203446b98d6f27f20a92068c1111aca044c07d8031066a05ac06886ab0ad211d46bf8ccf061611922b4c16b022a044c638857b0ad236022bdc5cf02d503460b586e3022235940d686751ad601ac04781150226031c63880d11af6116c22c8d771af215ec687416b82d61b8e3d48d7a88cb1ad46b6416b9b061b8c0888d65011e031c0d686751ad601ac232869d0e6e00cc0b585611aee360468783e91af2101c6bd851f1ae91196234846528151b8e6c1855d02d704446b281ad066a19d46b58113018e00c435a8d6d03aa0c2c0b582491ae2096c0a58cbd283e3d7411e92451ad105ae07d86e30d5605aa35ac25925b6094a33ad3e7236d15fe2bf85870bf5031e06380310466031c33a8d830532439233ac0c7006250322c1c57d0b05032696d84ad0649031e6b582971b0617346b5828f1ada00c412c82971b0611bc6bc84731aee0e0c23a8d7f004a35ec1478d6d1ade0a546b980c9018e03ec019801d00560c1c973831b062a359466786b50d721cdc28f8d750cea35a40e88017007e32f49108d80a2df06d49e882db1ae53336033845d0f52333266dc03507da343c9df83e908ae11c46bc8d831afe336c6b581e51ada16946c0840b081e101c6be8cbd1aea4a54287838127861e7a66dc4711afe115c6c083ef0816103c2038d7d197a35d494a850f070201043cf8cdb0e7608f43998d69084e077c2d28d6c8d9316dc0e78035003e157429e91d9058e186c118858b1ad61b2414b822f197a43b433d8d7b0f5233548b78d751ad2153c8b851d9806200340a151b5856a460c8da51b1836219fc03487a9262235b433d87250016004c34982951ad635bc8d88cbd256215742c2878f1aed45ae0d880690f5246ac8e9867b0cfe1c940fe81350016004c8bc8d8322d635dc22d878f262215749e951d38f5231c466a8d75071e01f41f783f91aee36042bc83e8a35706c403487a90002001c001803f026a35a43578a4f25521cbc2ae878f1aee16146c1917988be0a64883511980d635b4048867b0d2644169f48d7299af16f428984f91aee116c6c084171afa148425185c511f2335a177c09b001a11b4a01809b08da44146c18d771aea00346388cbd223215742b08d6b2552463c6b48063256208e411a8d6d0062)) (q (ReplayFast.packedGroup 6 0x13c449f46d185621e42364c04707561c8c05146c7840a1d9c85e92ef0a851ae670e8eeb1b6239e47ad8f5f0872086232bd0d10cad0d6e0ba835a8d6f116c3c946ab834a071a2a6c2ab0a991a961dc855a8d071fcc7504395872a0f9233ac031006a4cd483283c48cd32b4c332c3a915a916a632e92c48af716ec7e6457788ce144425183d50ea2132a2b7cd5f21be472a2b4c0ff0951159e0cd8057033112ce02e8059033911de123930c88cb16a46ff830c888b015c05d44299a320f9e7da83ff1f5d0f7e2de8dfd11c90e4662a854286ab11fc2e943178ece42f4961854286171b6431042f98a6a165c47342ef86620662171cd990ba9018e0318dc485af0c9c1ba426f87a6159a135c65d065e0dd2124c073049109a612f8e11057d095e2d88558849713cc5b24141865605020b4cf61223e092c35b81688453091c7b042138b6e17520f3c1291249061659484f31665050692f90271fda4c1a098d31909ea13c461940d18b664aaa043c32f06ed021622e80ed087205a435c86ab0e6e1a3421280070145018e7d2825d1e89003607b826d0541000e22392ac8003000416380871ad600346b1800300c6434c6b4941b282d00066b780871ad6000c0068d6300c604c46b980011ada506ca044001826235cc0438d6b010a00346b18141197a018c073800103ca03446b282f9007200fc6b48269041d04c60318d7b010e35ac042800d1ac6050465e8003019e032c07382992356360c03d867b23624cb2068d2a1279e49d2043cd71001a358c0a08cbd00c6039c0438d69007e000c14a8d731ade0dac1478d6d010a000414f826b1b02034416382f91aca067c95040d1860a18d40ad408780060a546b98d6f06d60a3c9ff40858006050465e80851ad60a54147823d1ade35cc6b68d691ae20dac9fe40858006033c0a08cbd010a35cc6bd835503cd021600180cf0109000e00180d11aee018c06c8d7b08be11646c18d790722475c6c04003810e000c6b58085a7c600346b1806301ce050465e8233047236042bc8d7b1ace35dc0988792800735bc0018087001a358c03180e7028232f46b381a50da235c4163836b010a024404793da810b00346b180631ace06946bd80e701b2050465e80670d2643dc33d80410102473c0c28d748007021c0068d6300c6039c06c8141197a019c11e8d6f1b0235a46b8836b1af6359c0d280850d26441c33d872919aa084c6ba8007000619ac112878f0fd235da042c00d1ac6359c0d28091011e4f74042421380c6039c06c8141197a335403e8d75080606161fc8d7d248635da043c00d1ac6018c07380d9028232f40338d73036235bc6bd81851ad60b2c1148d81010e35a20c2c1851ae6079e0a08cbd21a635a401f8063096600346b18d7b0362039c03382331a7e36040f38d6d0aee4c4433f91d2830b06146b582131af509260ee9282842705041aa8cbc830b0b1c0068d631ae606c403180e701b2050465e8067045235a46c08d6f1af6021e0428693220e19ac33d86cd0006004466a807d045e35d41fc855d242e35da042c0631af600346b180e7028232f4048800b1ada04d410990851aea1a0466a400d9ade00040068143010a0c2c6b9408580c6021c6bb8001001a050c04282c701b206146b582490ac24622124c06301ce050465e8295045235a46b381a700ce39d46ba8d81042609246b64185800200349f38142810f021c6bd8001001a050c03180d9028231c40c28d8302c60b8c16b8d130ae23602100c4bf098a2e8a0c2cd6f028232f46be8403000200340a1806301ce036406a80d318e2058c17182d72802344c1ca867b0d9200dc01c807c82d70fbc83e40c783ba4a1a031cd6f1b02031c6bd80631ad615e42b440639af635bc0638075001a0614031845922f5018e100818502d635b41478091028232f46b88d7b0f5235bc063807500c6019c00691070d9a1d3416382a501ca1f1c1b59394840335c46b79161220906160b58d6d03aa0a3c0a08cbd1ae235ec3d48d6f018e019c22b847108d611cc6bf8d791b0606148b781b31ac50616048869b0dca0bba0b5c141197a05ac11e831682d735ec3d48d6f018e01d4031800d1ae206148ca816b08ae11c423584731ad235fc6bc8d8303a2024c974829721b208043d741859ae235ec3d48d6f018e01d40318d81028232f4033800d1ada02441478ff521b20614072845708e21a6c6bf8201a2de4b546b141859ada026c4098d790ae2360c2d2881882d74f5c6b740c7818e35dc031800d1af606146bc82571ada02648ca918f1ad60f7c0388d63028232f40b58663052a080212bcd7700c6050465e8d7b030a35e48bf872d21b20a9412b8d6b051e1d341378663058e4f446b142579aee018c0a08cbd1af606146bc917f0e4e1ccc0638d81001a095c2148d82830b35ec0c282a487bf003498b9194830b031c006809b231e35ac6bb81850b9a360a137c45b028232f43d480671ae20dac6b991050596092698886cd0e99061622d8141197a0fe43d4806300ce0a5c0c2823d1ad235c41b58d671ae6069c9eb8d6d22324c44394919e84034fe46b94185828232f43d48cae827b34fc869828a818f35dc06382a108ae050465e80670002003412d813d0c960a94137827b1ada35a404881d3047a35ac6b8836b1ace067c6b980ef034e1194148869b047208cc37284450492) (q (ReplayFast.packedGroup 6 0xf6a1ecd04107b240c218ec3290639361e7e084a71f7908d61bf858281b7036c78240a7a55208d4053458380da11a4881423583ba160c11a4ce3893a012c1d7458380a6160a516ce891cda146c745473f99ba0a22170c2e101da03cc6c342e1890a1cf439f87290d820f5c170487b8bf61fce248848f006d029e05381dd0d07014c10a85351b4916267528eb71b2239ac6fd82cd1d81160e0ee90ee8afb1fcc3418d8d087e3ac21c2c1a502690b867e98efd1daa36fc28d8af0827312ec2628a2c820b0774347821481b7003c7eb40a7882a029a061c46927de04ea053c05303ba085406d938d076a036c86981dd046a15f405380c300a64f340378e0b1d1a045495d40db83ba08cc0ee82e10469029e86980a725520b84869805303ba08541da91af05fa338c09f907f0b99030e0ee8233014e104c20483ef00a64f340ee806f058e030c72d9053207e129c09c82150d5e154439786a1209a026c9b58d130b061a3c11a40c383ba08d4061841307de157406d845b020a1abc39783db094e3cba082c2e10afa0b1c053841300a64f340ee806f238608541c28139094e04147714385820a382206dc2e10afa029c209840900a64f340ee806f1ca208541da8551020a3b842c481ab2072116482280db094a0e122c4c09b1a2637b206dd04501b60e1688e9048820b0ed404b8e0b02324aea06dc50f0709030e053841308120fbc02993cd00de069408290d3058e036c958855d05c215f42c487950d5e293c39786bf018641146af817d03163774139866e8187157404c845b018632fc1ed838b094e4aec26e905a8b133984728845b2796129c9f740db8826434c09780a701b646cc0ae40db87de1024209810521a64aa42ae82c701e6069409780a700a601bc0ae91551c6a03f43ca86af0e5e036c0618fab203a40e422c93a48187116c06142e18c361024029868f1cc616248d285b30a760f1a082d0d307de102481f841320a6129c0538e5b1e5a1abc39786a1209a04bc029806f01b707749b582b7279a08540ae854b05c212442fd40a7814e434c15b805303ba3a9c11a40a780de077443d8ea121a60b1c73c841308120fbc0298e73012e4aa42ae80a7207e41342308eaa814f029c045809702a23a8486982c71cf2104c20480f3020a4002053d2a90aba036c04a8099012e3a8486982c71cf2104c20483ef019e3aac81f80a71de7096c3d14eab81861cac84293cb23863b8a061c3db222e129c82740a781863eac6ee90391dc20a4421c8181203a43e40534105834a116c007866b020a3b8a753c10f24fe0852750c14502a23a6273cc1511e1539ce70582149cc7398c02991a89cc71a3c20488369cbf004c1d74e258e964f042ac4e1d8c0a47e26ffc059042937f625583849bdb01cc01b82350466124493f4583846a12442c1411b8922046a6f4d23b0149305e04c8e5e979f2f3c60083a7182d3716193831c9b6306a40d98e729b17362c794850f263d3666037805121a9362e288931e9b07398c82d90371e6637b482b851b087e3bca6c0c4f709e626124cbcf4b09ea13cc4cb4d7fa10e2b926bec6430a4d35ee65791970d4135e68998242872307ec1c84d7783fe15326bac3950b2535ce3048d549ae343045034d6f8c0a18826b6c59725f135ae182815c9acf359c35f4d698c3a0c126b3ca4f15c90c3e19b830e92a713b44a94d6592f60ce44b746e58bee1b9232bc5bb0cad358e1558d4d83fe40f269bc2ab207925ee9b184f509da25ea689c5f7056e4d32688c33919cd336e1cc855899af44b44334cd5852a0a447b24ccd8be617b46664ccf82265062666c5f903d52bc60d18af08fdf068c3f74cbf88ce5072007c0f3001d2ca60d2813a885b10b49b9403180622ca265ec32f1a6d2c262fa8b0891b314fc46c43638a7e0d8a657c461206531c622d92ae98ab03a471247df89aa48d2258c4a30fbd00be0bf84b0804700bc0114c43865a4e12619c6171a212ca600e935c9613123c9ad4b01865a4262011c01b00450e161c2936895fb41f42284af181d64e5a572c1ab1d5506e60dc919486d30da41b6864c8f7f17c43df4ad3a4723fea567c5af0772113255ec41526112ac60f685b325ad294629f859c93fb1bb413349e3852e08ba4aac421238a107a473c5991b1521de397828690cf219c9308afc90db0cbc893486ba5620c72434c535273107be11881ee90cf1f1c5988b088fd316f48688dc08ce319c431047cb823a4d5a3e3c7e909f2388c19a87c7159e2ac419c8abd05662bc427a889712a91f1e89587a10ce61fa427c8e230f36176c89886e90ece0cd4434886d0cba1f1c57887cb065e021c28085030536278c572925914a205f458081fb105a090c66382668fd34334292865d159e1964584860310ee3a9c292865d159e196458486030c420cfc3d086730bb649742e285c30a0e219c43580f30d261aec8b487e890ef149432e8acf0cb22c2440cc603226d204e2d992548fd32bc43e5c4f512a91f1e2798af08f73165444047af840a4142161c54310ee0b0a3d5c5bb0b7a31823d4c5af085a0edc229422781d200ec03d867b03fa1c9404680670366119c1a584ab21ee004c09d822707b91e4e0d481a70d311d6e2dd8c43257d1d463e585d28e9f017c1e24737a17a1c4c8a442c385560b0a391c32b02ea4632372c39f05ed1b8e19d8ce68db3) (ReplayFast.packedGroup 6 0x3ee2063cdd103163c2a041c3e501b24f9200dd3ed003e08cc0ab814b02a20b1c17e801b1966003c02981bd267246bc1418063196641f41f284711fce1ae42908d8b152e293200dc01b0bd6020c25686450c96495466e408380364fb400f82fd21e632cc0ab8151010612b43218cb30195020e66e85eb033e17e418f84df0a4612b4409898e8037006c9f6801f0afe0b54119401ba7da020c00e801b196605440378649033e031a065c00f235e0a32063c5ed0c9241f46fc84e51fda320a053c3c5078216bc97c405380aa102404483890812045a007c05303ba029c04480d92552003c0de91d10d05030e2798bd2801f014c053808924fa077402980a704660224954855d01ce036406b91c119664f34082856d018650540638e630196033c0078e8503d23622007c45b07ee0b1c00784a7197e0f6c394873d043212d428385051b5a07a478a4219890a3bec21f8da2819f186c2ae82c701ce033c7388f131b563cac253837f07e602342348cbf0b06403c7938dfb13da3b3a067c61b0aba0b1c07380d901ae08640678271094e4f2c357872f04ea11a47668ce884eb40c41f983d884e3157475c8d8f1d4602341f98235034e068c74e89ed1cd1033e25a8521019e128c2338be111f20fcc6748ea284330b1c28385110a0a033e75a90591bc6129c234808d19d1032e05380cb23823f42065c0a7196647046df8053014e4aa40ee8233020a031c73191c1282a032c73780cf0a363a1c7e28145087e04cc71840cf8196029c8e080cf034e3a1c7a68fbc819f014c0538089255201bc06981dd046604142b6861b279a0ba473740cb814e470477e8053014e32cc0ee823301124aa4082941501860b1c07382190196394c0a890028197029c65980530112039c0ee8233058e030c8e092a9020a505410c81a500d2023422f86930d0e38c402981dd04664aa4082941502a21e8c12d80a51fe5031e06580c702a2054c7fe40c78196029c65980c71bb6055c6e540c7819e032c06380c300a6029c04492a900de034c0ee8233020a15b430d82c701ce4f3404682711c1e3c8c07e845f0cd606c41ee8f0c84e3033c06580c700d2014c0538cb303ba08cc04492a9020a505406182c701ce069410c8e531c82117c21f80471de61a5a10cc1a5011a03f410c866b08be3772067c0cb018e029c0ee8233058e32cc6ec903b1e3a054c7258ef3246d032e0638053014e32cc0ee823325520414a0a82c7019609c406781571e4a378472b820f04b648da067c053014e4aa40ee8233020a32cca0a80cb1b9a014c0538089255201bc06981dd046604149e680e7058e186c2b680c3282a031c0658271011a033c7098f2b01fa11a433583dd1bf5033e04680a703ba014c11982c70112039c659827508d23bcc0674275834a19ac07e8e3a84e305440a990068197031c0618053014e022495481dd0466157407391c11966032a0f4c28702761c9c29f8689234a096c05240cb80a6032c0a98fe51e02370c7e481a5011a0fc411a40cb858e085429f80cb0002368c6de82e10f29032e22d808d02763bec71781a52791031e02980a72552077411981050aba470465980cb018e39b46c48e891d16054c10a8df30a9e062c7428ccb24760a1a09dc43f008e0fc41bf82870e3a0eb2065c0c71d52055c74940c7814e47040a5814d1f6d030e05391c1018639440298089255201bc0ee8233020a15b43d1827504e2186c65993cd0e7e034c159887a81871e8c0658053014e4aa40ee8233020a15741638cb304b607a406180c7019e04ec7988153042a38542a780fd1e360b8409a413b814e32cc02981dd04660b1c12d80cf2552157409d815102a6404a09dc2c7042a153c09d92370f2a375c170c8770d5d04ee0008e471bd20a1a067d0551e56379c0a992371cb9031e06780cb058e129c09d86af0e5e0f6c97583f7250a40c2061c1e900a6029c95481dd04660414065855d058e470417084a701860fdc1f980c71f8d0b860f4806f00a6029c04492a901a60774119810504b615b430d82c7238232cc9e682e107bb0b9443d42e1853236ec77c8fc1246e054c71641e9814e096c06591c11b6e0a640f482e11e9a05347e042e180a6029c95481dd046604148e08cb31d1639b46c48153042a37cc2ca80430316136c2838cd883d336dc14c8053014e022495480d303ba08cc08283dd04ea09c412d80cf0ada186c2ae91c119664f3425a8dc71d063a24516915505ca07a41fb815d1b32377c1be838d0e7e15f418d82e09b8f0a6406580a7238232cc7a681451b763efc77c8e2d0a36010c0c58cd89b6f029c8e08e8f02963eea1eec25b014e077411982c7238232cc1ee8db71cb639ac0a5814d202536de6e382931dea36dc7d1923702a6389a6e3cfe51b8e3c140a992371c6d39ae05391c11cb63a3a1eec053014e0224954856d03ba08cc30d855d01a647049e6806f07ba396c7478e6380a6029c04492a90ada0774119861b01a64f3403782e985d221ea72dc0a723820a641498e811e9a3e7a1eec0cf01960b1c253813b0d5e1cbc1ee837d261e21ea728cfd705263e82704c4a7018532fe0d984ab284632fa6fdc1a503623c3a6cec08d012636726f6c08f21fd377e04d85fb072e36626eed029087e377a06dc0db1fc9364676d8ff71e1637440d58d909b4b421c9e54d91808e06041104d8d88d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144406f8025060209d4039807100ca248c14e86f1217a418c389835f066a0bec15991f311550a76032835901be00941808379053a135448343798a22037c0128301124609d40398071054e0bec19a8ce6853b037c012830100ca21bc038806f0a960b02032c37906b20a74288802504ea01cc038806f00ca218c1e6841d0f361e9438c835f066a0bec2fb90bd0582128408e841102b5128615f92c703e2095c41e441d8c42181c47e41958c0a1332032c06504ea35bc3d28719004a01cc038835f066a0bec153819480cb09d41bc8d6f0f3642f4302829d06b20094039807100de0f3489b82bf05824b1c19a81f1023a0bec0ad85f709aa104412b806509da20c21bcc3590a22037c0128301103a203c30286210f361d14400862b083a01d403784d5100e12241bc84a1073a10622a5c11d02b5107625d8806853b0a741ac880100ea01bc0c984d5083a0ee42c3429d853a152c06f802506020d6447886a50ac1152e1ac806f0032009c107857f0a9610842c4c4d5032515fe2d88025053a037c180835911e2154c1dc856189e6237a14ec02500e601c42b0833505f60a9c2fb857f053a07c415f86f90f4a35bc2c4429d80e601bc7f590bf0539162628880d500e601bc47588fd0c0e12ec311879b217a0afc15281f11fd515fe012807300e2158419a82fb054e1444431819590ae2164244819510cd158613a85110ac2218c85d8d6e8ac309d41af8713217a09d401280d500e601bc1528d271ee60f3411e82be8a230d64012861b0a22165c97e451181be0094288830104ea158448d91370c0e23ea2b0c56101be0094288830104ea15fc43781ff06be1c4c2c1c767217a4bbc634457f84ea158428890c1204a21622b0c0df004a0c0440e85110dfe16ec40a4511804a09d40398071066a48b4159851106721fe2288c073004a186c03a8071066a48b42fb85930b6e037c180856110de144442c456180e6009403a8071066a48b4013801901be0d642c68597042a035415282b3054e0c0413a819309aa15840ff82bf1e7e39dc7a186f9094e1e9489589008ac30ce444f45118c0e19c21acc0df004a0c04014807500e63b9c3fe885506b207fc46885110c3614d42c985b7150a19c2288c0df004a0c0477380290ffa21541ac85a1005207fc46881f7105e16c40f8827500e601c485f92f90bee17bc46982fb0c0a471a1acc0df004a21541808ee700521ff4288857f11a635bc302879b0f4242f43b782bf0bc615842b183590ac915862e388d486b300a44698ee701c201c42b08359119217442558ec28aff00a430d92fd0a474304468451184ea037c012885506023b9c01485a10c360f3415f86f90f4a2a1431043cd80e601c415385df1d3d009601280290a22235c3fe887901aa01cc0378523079a0a947f543cd805221e442a82a90ffa09d400c802703e208547cb83cd0de2234c37d91fa8a47215401487fd0032009c464852303e208547cb83cd0dee234c898905e8a47037c31a80290ffa09d406a807500e601c4152852303fe23441e6858311a5148e03980711cee24541658f34899b16e43384025804a07c4266852304ea444442b457d855235ca012c0df1ad213342be807100de009400c857f11e115f626680730b123b642be868310ae20c44008d3d03ee3cd22c4c511099a0354039885711e2162434182a5100223a469e93328d07166499445898b12064a335c331016e16cc1464589866216c4756458789e61ffa266c58701be0354152830509b2241403a807100ca133425b87dc8b0f1444291827501aa01cc0378901054a201c42c85871fd64ca40f888fd0b7a42ba2c3c859100e01cc00c80270b32166c99188fb042a4cca2bfc4d90afd160e1128e7b1eda129c7b8457f825a056a291c5230afb0c1406f4523a606244c443887f09aa0f7606a82a501c201d403885bd0b9e0f72288cd6901bf064c06f84d51a05137e0d481c686b3158470c41d989aa18aa06fd0b5023a037c773802900e201bc0128019004e2154670812d02c212d427988c31192181c0ec87e3112a0a9c195817503360c8c05b825285d30ba426384c111c50ba646484bb1189037e039807101be1efc46791452325037e17480df04ea00a494485bb11a90ba64c880df85d2166407085cf01aa0a9406f8bd7110d037e13a80df06b20354152833b1f590f767478fd7094e3f92174c3dd01be0d6417444d39b523a6a174c02905d221e21eec77303250f66304867085d301cc038920285c301d403883d884eb064c13a82e105d223021ecd04709563afa174d25d0b7622f2170c8af01c201d4038891309a622ec2e785bd116a411c75f84ab0fd109d645780e100ea01c445a82e11182244c13a88bb0b9e128c25287c085c322d425d88b084eb22bc48987e9117509c602f8fde843348a48a1927883d307a46ac8d45207d07a637093af1aa106f61dc938082f714e40ee8554822f311454884bb150d04162628a4881af10e43c540cf952e4562065c5490107450433740538b4a3eca00dc01b0b0e003c02981bd1966020c11880cb01f246bc150808906ba096c196801d00a2033c0a683e501c611c406b834d033e05ec6c8858881af0cb41ba82f50c860acc62140cf80360f940de888106ba014c2388d8302ba14846c582eb097a414c8118f2f1bd640d4730843f036a04ca065c1bd0036) (ReplayFast.packedGroup 6 0x16ec6f848df974613d44bc47b38f661f9a3c0c7811461235e2768a30873714ec1f083b3091e0e6a46ac4f31039234e13c924c91a312ec62548cf919e13b427a89ac919f30bc278899e919323244a884f3129d232627a84f715bd231646289a109e62652462c4f509ee300a461c4c51e21230659584f712c122f65b984f316cd22be5da84ed174d1ff645787fc8ff33e5481647718ee21fe460747fd8ffa267245ad34515c1061645a818491772d042768b36916b13bc2768b2691633c8427a84f312e921e643c8b3309e22572457c4f509e6264a455c8ab164e13dc4ae48ab89ea13cc4ad4697a62a1a5c616487f90fe4ec451248a394ea227e0fb8a1282d318740b448958c06194a443c155178d22060b2809d1cfd21fe27a84ed126921ee2608a2290f313d44af48778982131c612486f82aa0dd2435c3311b29218e1db93808fef1fdc51284ef14310bd608a82f490bb0bf4179405d80b201740cf48598a6a4bdc1c492a68fb31f644a884f115d516ae123922b259e16aa08dc13f0252046a42bc2b30e45215632e906c907b163427247ff8ffe30442798c2e8fe713543f948319062286427b8932906313d427989308fe735f497c413982721fca417c5030a4920762628c06902b1914435480f96de12fc5b8480d8812003c97b420184022ebc25d8ba482bf491c0af4807934a266a400c5f710ba15523ffc4ed09de30023fec4f717fd1fe62798c2c8fef13b42798a1a8feb016c0cf47f3944612fc512435386a6039217bc2f324260bda3f4c38925491f8e28281bb09d51f761428dff05111f6627a89528f8f070407242d7869a0b5a39bc73722451f0626a8e948f7f0ce423c47a38462163a08dc17302351e2e19a80268f0313b4513477189de13b45ff474587c6173234bd31509ea26aa18cc4f90a4105a618c86b90d2e05a4895879b0f421d9c3bc86730f021dc427a874514ee479c433478183da0d8c3b9c4b51d291dc64a691e712750c6618c870fa2561e847c9898b09ea2f7218cd12b0f361d9c35c870f06311d16301873f8b76442470085d30a1201346694319963e0c645f684ed17b91c3e94087c721822852370c5bb06a91ae689587a10ce63bbc5f846978d2e09d45c885bb07b11a9608e885110cd09d619d82748d2f180c33885bb16451a0e9de8bd88cf30cc433ac0b70335174632e808682d305a45b08b2517e61a0c5ef41698d2e05a42e88b1b130a2b541a18679030e44ba2e8c1690ba219d2145c65d06f505a634b817d05162f6458d8ad5068644ac33c91e523ce44bc4478e230f3606bc0fa80ff0b8a16ec381816885171a5c14586a505621ae425d86030936355456b46b98686180c92d86990f361e6427c87030df6447c7b0816509ce121c368852b0a5a219c9068fff0f024cba352c28b0d2e2aa490689e885171a5c5908ad9068644bc33c828b023a059419781988d2f2d745ac8b0b156e183c15491e709ea355452e84f312ce04744928b568d070d0c3078be917f212243f3852d0da21ec22e8c4f50ba119d633a860324b61e64831868316360d0c3f38bdc8d071a0c1a1925b0f32418c30187e709ea262a174c2e917b11a0e27a89588ceb2d6427a89668c7f1e9431ac719229117462e889848c571d943af8fcc8c0318044ea460b90a2181608e89248c0308144e041d986620762145cb5d17e62e3c1458b208bb317d42fc8d748ba3263425d89868033006460b45cf803221ea2c6c0190fe5162600c8d12837300640dc4587803219d22bfc01925e9158600c92ba8a970064929429b80320a6a291c0191221144600c936a899b006490344a180324c3a20ec01925cd0fb600c906487bb006470543cd803246521bcc0192409039600c80e4806f006401b43598ef21dc218cd2bf073a4c22174c4f513110b862798b8885bb13d44c3429d89ea2632145c33704eb182489b42158b663ba20ecc5b3016e0a2a0e6c32b0c16409a0e4c5a10aa9064e5ef863f17e5038600c8cab24be093c3f9407585b234fa038c61b07d901be118901a8053187c9498826803300a400c8303032601d4014c029103a038401487f51a0600a4070801900e201bc17e87f702b618240e1c2a9023a3552070c0e10052076440040e180524c1206ac65d065e0dea014c0d51dce064c06a82e9003200a467088c91a4a1e6c85e80e1216a3e3c08e885504d642cc44a834d05820aa443c40e19a4a1e6c85e80290032197417e885510f213d490c87d9105e0cbc6ca852281bf08941e740d581aa064a06dc1cd0182072206ac4d51d2a006203ac4d71a0501ce7ba823d1a5101962dc85d4804f0cac72c402588b60f5200cc0df00ea01bc012830106b21444032802700322074406880f0b3a1c3c18c40278b120d6200cc0270032037c0128065042a144418080d500e601bc152859d1fd501961bc80650a2203841ac81c309aa173c03a807101b6203c4038e1b0b7a0b8425184a51d5d036e1bc806506b2070c26a851101c2173c06a82a50c0209d403a80710c421e84339829d11fa44dc2de833d0bb2036c747429d86f2019430082750c421e9438c879b217a037c01283590386135406a82a505ba17cc288807100de006414e914910c6228c0ad811d058a07c40fb883d0b624b6c1948b0503220a321bcc35901be009403281c309aa1444180892312020a7628883dc80cb)) (q (ReplayFast.packedGroup 6 0x173a534c099012a034c9c74a4d927e13cc49e462b8c563802521c3b70ab528c654384ef14f5234e02c88d2945b2a3c27a89489447168c203859286b33b1c1ac91fe936326c459e8611169126c63098615189906ce0d98dfc934726c44d184b71351282e4dd84f118b516e646785b9135d282661f84f5137527be00f80b8933b30ac61e83d317bd064e4ce819293db26942ea480f901e12ec2628b7890c7218c59a49e989da2dea4eacb5109da2d3a4e3c4f316e127069d98b14937f30342798c2a935b144422849ab8ffe171c35248db8a56158c46d85429337269427685bb133526962dd8d9a933f4c2c142499d933a267c61c49a1a4e60ce419d8b0c933f0e8c1d38c1a933b0e941d38c04933716f462b4999a676139a4c8c991133210041fe8d589333351c201902e806700cc1e24991a06a414c1ff8d5c92f325e44c8498b9316342a4c9d00b1fee10fc6e849919ffa33bc69a498b9ef60fe47bf49899ee24cac7a145858b0a4a7210bc54f042d014e7ce80531f750fd67d88faf07ea34624bfce07189e30fc25c8bf88aeb15d41ca497d9d923802000c03d007600022d2cd151a9216946a1494f95a6253c9798d3292f325e469983f71a5d25e61fd8c6692a734e480583f92001253e6ad83f11a59252e49f84f714f522863b38779257e2284284493183d60762446c607214922265cc83a9174900a601492812566070e01492811262180c283817d1112223458b912b0f421e9433987190baa176c1b285c50b86070a498d281005222ea491c31925a5070e0799137034e43a2014c6090c421e9438c8f170052219c15486090c421e6c85e81c314de4b1c506491b950213cc54649119c9e2e42352c92309e6244213ac94709ea2a320e1c2750385182e38c9198861f25d449b41c3838600a44c0860910ce0aa489c8d54838700a430486210f3642f40e1860b10cd070e014891b03861824310879b217a1a94177870302ca0c3c0ba8b6a923700a40e186090c421e6c85e86a505de1824310879b0e060594187802909e605d45ba491189da304a0e1c0290c1224440e18924922300a4483cb9f09e62eaa46fccb31a15230e2969109120e38023edc7db172a13bc5d24877807608823edc4ed09e62e62260cb5909822dba3c8cbfb17f919be2d784d51bea0ee456784551a1e19bc20c476fa6b2271a3b4c4ed09e629f237dca4909da2932368ccb324420a32341c4ef16c500a685c8028897f230c57484bf15d516b643b8682891713cc53f42d3a69e2bea100cab909da2aea014c2d300521824310879b217a1e843b782010da237d44584201840216b4759891085c316ec41342d380521824310879b0ece42f417082d30916246c562448ba0d2254a170cacb12fa3acc5d342d387de1824310879b22120b84169849f15890b4e30491090c421e6c3b38e01009a1de4925852d0f321bec15481f505a61e4446f88b10926040c245843321350b86702894a840324bc8ff897e8053080417080290da341a477f40298052182430e89910c4204743cd87a1217a1dbc42884f3158637d42d6c9d323fe2b32014c6090b5a2b1436890690052299c3b48cc0805324945ca9069171616ec014476983ee281a368c609023a2b1483487da8b5b182430e85ad13210b8636882010ed218744c8860920d2187c3cd876705c224944a742e193124b041704769823a1da248dd2c115811da630486210f3642f43b4885112f22b2c25d84890a5a0d8c48d87908ed3182485e877910a22b2c563893109761da2368c2011316182430e89910da225e44c984c102d1264e304898b0c3a2644368861f0f361d9c4a7d0bd129d1b46492906922ca1b445d3499189aa35ac93c81990c8a149a4c5c6090b5b047428e8ac48ab716bc7c4855a84030804304861f0f3642f42d68ba5131629ac564921912bd262e2798b99124a047467e8ac88b5b16b427682010c12187c3d0867319be2e2a2d6c5ad0c12080430f879913162e945d7848909e62e646fa8bb70a6641e4564498b8b5a1824100861f0f421dbc9b784ed1bea24465d491ff140d16b648885ac93132e9c2798b9a8da32e548308b8a8b5b1824100861f0f361de43b38ba5175e2ed427984890a5a4afc7008b990da20e740f88b510b5a0d8a488c20126de22bc304861f0f361de485e876909da24420e1c1c310cd25e65638a69268e2ec248dc2a9123525d60ff8f9692cf27bc27689ea92c3277427689d892bf28242768a0692b72d8c23f8b7092b34c2428880d09297252c27a8ac492a7182430f879b0ece38043cc82a903fe124c503494f929e282c53692191595253e7008935937e45d40fd8a4292632b0c2798ac49247300c2778c3092370ac455a4911974e299c7d48ac48ed31da4296931b120f07c41ce85ac90c713cc5954823831a0d92070c82301c10fae1969186805b00b41f5429181e60a4235bc0ef0d6d0fb629b83ec80df14f40374031806600c229bc53710c518de0478d9c85cf0b9c6674523a412148a2c3c6590c6d059e0d6816687d7007c2c341af847a0faa042c1af010924160e0936c8523116c66241db8522076a2bfd3930afd16b60ec85ad244d24067fb900107e2402a403c807098a266247ec5af0aa923ee2f885d891f302d402f8454892714b488484930ccd23c659a84ed167d23ae19c8d0091d32cd427a896091c7) (ReplayFast.packedGroup 6 0x20343b9882f0b660dc4762866b03be48f2417cd350f2e373a406c41126111dce636879718ed131626290111e163fc46e88153034e088401d8d38898b05440aa8f2f204637ac6ae81a710ed04161b1880d1dfe33ac18781ed0a7e1d9c3818e01019e041426289ea825704ac57a4363861e20b41b184ffa71602dc73f85b309c211421b1c773061e0cbc46486250f3642f438186c706c620bc407834309fd20be9408a62905b0b440f891e505a207c4301906b0a5a219a413c0351a95203e85987cb0741203643391e712791ff610882d08feb28a427a8936861f44ac8048867061e13d4332d0c114510c3e4b1886722561e6c85e830e8bdb0e945ed41ef8a7a07ba2c4c65d105d122e20a880c835706ac6f642b5856a1622221c32f1d2a21bc5e3431986321fda18bc2a90556279a168c31705a22324221848b0bda13b4407444385a2110a18bc61f05a22324221912b0f36122c33281ff062e04743a1448ba2561e6c3b384f309de1ff2221c1170ee10b46895879b0ece23241688443091613cc3fa448b891615169408a28891748340ff8e0116e9110e08b854509e6122a168c4430c3e399c32e82d10e8605d47ea812b07d609f407085d10a021332407cb65241a286a3fecc311b6a28923fac665241a07fc7008b6a8ccb4a0450f461f8c3e17662ec88c88c3f045c3fe45ed96c6483450c45d9a18220c22e9d1211fa914167f685048a8b4a0460c448ba50230da221c5450916045c22191e70c3e479c2ec4443916a174c163866522561e6c3b381fb11ca20b428387a122621ba42218adf0932497413087c32296090c2e1879f23021d32245c545022e122c3fe912b0f3642f42f68fd9117a4cfc57184f315d91fce2de88268a8b045c33281170632151408b86658bda187c8f389d68c3f270c27989c48bdb28742798a268a8b045c2a24557887a03c43644545a2561e6c3b385ed0aae479c41687c10a89110e0fd86e90886099a2a2c5451c422b7a2a2c5450cc9155e895879b217a155c279886324322bb22f6c48b0bb343042e9ca4909e6291a245c48b1511155e57192191655041606781fb03fe0412168c1751f1641b427c85ed1c460cd416843198ee2430445a41c383d2055c48041178bb20c6429a811704ae16c46b687f3038617fc2e983310c3e41a426085571c0d174e99a938500b6174c86b899e8983130425d92988e472d8c27a89688bb30c6429a811704ae16c46b690bf0386186c3f985ff05660ca493f921b27121b4402d828d054a036493e861b0566486c39184b502c6056c16f85d88e47016c0cf861e822f0c643fa872314fa092c0f681168feb1c8c30e87bfa50225fa391c3190e461fcc53e824b03da2aa42798ab48e470c640e187f314fa14d439185590c86215c40786250f4219cc3df87f5120d215e30d85ff0566215c0ba927f0462478c41ec0d924fa1762391c3190fe6070c53e93350c36215c40786250f4219cc39187bf9dfe1efc2ed8b6b08fa2d7a391c9070e4619143fad0cf25f51c8e99a90950bfe4ae43918a6b0d520a9c27c92fb10ce246c506891117651aa6288883c86330c6435281950ffd1a6605893748aaf16ec88943198aae12d418c86030c421e648318e191b824b4c46889a48aaf1fcc2ab89ed09e62a422abc55714fa070c013833509aa148427c86988aaf155c2d8861d1dbe29f430e8557066216c439185a126fd155e3f986030c421e6483187a10ce61aa42ab89ed09e62a1445491f30b7a2e5c5cf888d17111c8e09587f48aaf187453e855703851aa635485d48aaf0acc0ba872307324cd42ab48a996d21efc5ce46a9934a131c354486d865e0bf41bd47f38fe61f0494086a48dcb17d437247f38c3a1fcc25e87730fe71fcc407ceff0d491fce30f938b09f219740e1886d066a1a6230fceff1189174e99a83c104b20e3478441ef856a07ba291c34d04b10a2e17e828a822f04e44078117116a07dc8af44ffa502295a125c5970fe5070e0e192811659070e0e1824b0fed070e45484ff096a3a540e1451d93a645244e844ff9462182430f88a903860cbc45589510f36232438190bd10a204740cc8165223e27e4125c8c91152284451881c30c3a13fc30486210f361c0c28e811d05de059488f86210f32418c3d086730d4a4b4c2dd85d312b6142c12544ff8b6232f41988d95274e05d427f8edf266a09c42c68522946322a42d885ff2116070a3b4c7691461284646486091b424a0448d495183da0cbc0ba8fd50ace495c06a862d8c5a3a5249eca8d09da2a6a27fc0310f9e05d41cc825707760ed41ee80e10afe107412781c109fd23269408866915717fc42a487b90f62842454c8ab0052232430482a90c421e6c85e898f0cba24f445484f710624b1c6cb8a7a915324f4014898f0cba1824310879b217a17fc4998951065a22a249ec98f0c1218843cd90bd11920aa40148eb30bfe13cc41892c7273e24f24a5c94b09ea293255bc597267127f64fe86f692bb06ec072495192a224fc90c895c956b18943d2871925022e7c8a48b6a955318943d28719152e45249408baa952f4a045ba4a918c4a1e843398a850c061e9438c867122924a046d34a85a32217524f6c6250f4219cc4f649eb93d627144fd82291451155e2d08556950319743264a7fa6f63d224b5c4f712d529f694088c494df138c0684a6b8a96))) (q (q (ReplayFast.packedGroup 6 0x16cc161886b18b90b0e51e8b070a5a07fc583865d147a0b0c6348b490eda0aa47aa42c38a7e16741618b8524aa2c04646463ba51e236462e462b8ba218ac58346398ba218ae1978199023a066c07b809d0ace19743158aa5017a496462e820513fa0b12315c5d1065e066c32e827904fa21ac51e8c5d0b3a07fc64688548c0303bc87445c7911a4b0430045659bea38a22b1c573255114ce5108ae703ee2a0a27ec4fd1ded143602e820e801b003422844fd89fa2abc8ce8a5288cb0c3438487b72466119227eca39155e2a8221bc61d1486045a1c8c1c107990b5e32d82ff05ad0c7631d92d110290b7627e821e859f185c31c421f843e2b5a119c1f105a1088e11291db2431087e16e8a11043e088c5c68a75065e08cc5f285bd17ce14cc1678b5b214e2c743a1811d10a2284a167c2ab059e1f2c706421f84462e34508865b043e2f8c43582dc859f091c96690b2844708cc5f285bd059e42bc58e822316b60acc5f3823317ca14cc84987890f6a17543c287870ef21d8c763929f0ac60cac6c08d7a859f0b3c1118b5b043e2f8c44f8a750b620ca45f3823317ca424c9868e1d0efe1dd45f487190f6a0d943288ead0a1a2f82167c22316b608cc849824525960cd419d8b1d05660c7445142238466424c19c8a0d0ca618d43db421f843e23345ad421f860e08cc8498be50a562f9c2e38a1303fe150c315897d11b61d943b686a10eba1b6c393872f0aca1b7c3428223043e45341c88c55048508ce4858b5b118e2e3456b823317c6284450981ff0cb617f43d982cf0b6e204c5f38bc912fa10dc44e490b95ae08cc5f188cd942607fc155903d17cd231e1198be3118e2d6c56b8a13119707fc39b48c7918e2c7416785b72511231e4638335059e16dc17148c7856608cc5f187b3059e16dc18e8be7048a23b42bd47b394ea08cc5f18ad7059e16dc1b7c6c71be108ce119859517d20dbc10982ce84672b5c119861b0a6a17fc46687b314ea16c485f937d0aa607c410688c71792246c2e748c7846610cc4658be90f722e34463873716b5231e30d85ff118d232e119861b0bfe457c5ad88c78566486a3d9c23304b61ecc1a4c61b0a6a14dc9c083bd254e242c0534233859e16dc46588c7163a08cc53a8a1315ae07dc90c86f70de21bb4339906304ce183c32986510bae0d240da845d0882142c076907291fb175c21b85a684672c74119859517d23d643cd90bd11fa07c47cb8ad691fb2c74119859517d23d643cd90bd0b620b3c08b8ad717aa3acc4c380b710b345f422842338b622c7429a90bf0aa64df40f88ad71b0a2fa430b823310b11d560ff82610dd6427c3aa92c70bc631a23d9cbc909e62f52167c2cf14251e0e47e811685bb0b745ea42cf8f062e345f38ad7059e16ec94085d517d21e143dc87671b6a2f8a167cbe715ae0b3c2dd92810baa2fa43c286170ece36d45f1853522510b3e58e8783171a2b5c10d8d3f05522f9c2dd9281059e17545f4833506861e143c38b5b0ece42f436b8dc51b6a486411f85f717c629d40f889ea859f183c3d982ce8f072f9c9408be90c2e17f42dd8ad706ba17543c287830f1a1d9c83187191b6a39248a48be3163a2d6c6d7859505660e548c28fe8943307dc9bb8e11267d28465f4912b0f4219cc2ea8a0d8b762f9a000c3f90001268e106820b006d0006000807c900f201c4d149ed955a13b45554837887e0fc434587210e520dfc14383ad0aba2942417c82f22ea2b2c0fb8a6c8917122c41b49eb8b2a42fa468ca8921522bb2300c8d10c01279e5a184ed1671275e2d78d0c93a349945a585bb0baa1e0c8318c410ca5271619789c38cba4962428d1ff235a214221ec43d09320ec24cfc459086a1e7a3f6c0910fd900ce020807d24a203bc778401d803a00ca4b4c06700da34ba4adcf7b08ce3e0a496c0990e1a24b231cc5950c7122a612781ee83cf14dc0f385228e1716c49c24523a6fa00dc10683ec86e70cb438583731152148a29cc5b10a72082c2ac40c381862f7a17ac2f50bf5195e32b8a3e92a347d468783e9072613924a1cd0f2192113249ac4f5187116ae92d879b0ef21c0c97d85bb09f216aa48dc3b7077a1282488c59d1e89241e14f85a31e89048661e81211371240661f84ed18b5239651a84ed145523460ff81fb148922f62d980b71d9522ae2dd862a915302bc07246d98db22a1c27a8942911b219c0ff888c8edf14fc06784ed0ede07ec454476f8ede07fc37d48a9840a2762446c867040a272a440c6f70de21bb488a826711020e8243dc5bb17f1148e144828d03be148a1bac6430c960dea1a8c32f06a20dd243bc3a715bd21be57f84ed15e520765d684ed177517b605b80d10a4213840cd412b865e04aa1d4c53f179e0ea42f64791903a1e4236cc4ed0db1218e43d84bb098e284a42bcbab09da2ee2417c53f126920b62dd8866901b16ec450474fa4124c4c07243c5878a1d3c57a44c5a17a1c0c40744bf820a00a21b1c5930816162a09ec5bb0fce22843d8413987ca11c49c54105905a04142d9830f016e39fc09e85e9027244841b48ec4827b0c3c4168105016e39fc2d9832f0c3a14fc09c91211d8a04f41b6836b06d21dcc6a08ca908aa288c2ce4139861e20b40828925023a0d8c30e853f098a04e469d84be8ee745f406844c5924a02dc12d835d02fa13142d18abd07de) (ReplayFast.packedGroup 6 0xb0c1ee82bd00420e341c7838b0d52189c30b8629120a13ac93c823724050b0e161806482e700c40c2806502e60b0e8a784f9061905ce018823b0ee20dc403287cf07ba05cc15ec3c1270e02c49ea82c282e717cc2fc85fd0716409c15e403184761dc41b880650f9e17f430c8031066605cc2fb82b705860d3c18e88b4869f019443585b118f6154c4d585c90b3618cc3188b1f201a3fe41fe9012863b1f3c1b8803700ca21ac19886a907ba0e2427c8b1f063a07c42a791230de2418c6e088690ffd0c762d885550c6618c4368897885870cc4058820d0e1505ce2fe861900620dc4198831d02e60d3c1618a6a86e314e49be859b26690d3e105820d14d50c7630c83310bfa0c7410584b30732173a18ec5fd0c3200c42d8831d19b6486c2cd937d0b1a330a18ec331003e0b0e058870a80630cc40ba82b3064600c41cc824f14d60834138825684771fdc032833104760d3c27c88b5063a0b0c4ea817506ab038425982710cda1a62161c1ff224635dc37b88890ce60b0a18ec06503fe0c744658333004e0cd488786a4869f22d40ff831d26921a92199c333138e2d92199c4ed0d050c760ff85dd0bbe4d4c15f423b8fee061411d88b4861b4c743ed42c38a16176a11dc1ff12ea444437b876b0a8e4dbc444422786860cec4ea417b953213b4545417981660ef4229413194be13b45304065847601940bc8697061e04c44c789af02f625ec10a86d9167621fa0bdc06510f239243db871900ca3c5c43c417982f6263c2d785ff02f204c432d92c512de20fc11382150db2019443c89af04521c1484f921910fd08ee2dd89ae82f701940bd8029026105ee4bd806510f21f6419d898f0b5e444467381f11a9e233a032c065026205e694089ae80cb019434b887f135e16ec61a81ff0fb1019643f823b131e16bc41f897b273a0b0c29b817b119e339c19a8d650fb20acc18f806502f2148c36c417b8b5e18642fe8c7b1bea14d41de891b0bf6173c0bd8b08858717f411d898f0b5e193441f897b0c3216543188633119e339c19a8d6505660c74635423b8fb20c3436c832912de0b0c31a823b0f1a16e42ea430d8476233c161806510fd0b560fb82d480cb07dc4c7843300ca0b563c2878d05971ba485e871904ce4b1c162835f06ca0abc0d387bd09da04ca032c065135d0b0e11d897b065a0c9c113896f10fe0aac36c88cf258e1bdc3ba8477135d08ee11d897b065a0c9c113896f0db20b0c34b87b90262457c0fb887e858725bc15586d9268626ba11dc9af058621fc322864b04761b643ec832912de0aac4c7842d0c3619246a686971bea14d41678d4f0b2a33dc95382d504164e742e742c390fe08ec36c87d9065225bc4c7813121821a5c4d78df5097a23aa11dc87f0476096c1ae83330c361f6434b90c102621b1c36a871326a20d7c10d8335237908ee12d898f1bea0d244d78595097a3bfc0984227865e1f620f5cac509da2b220f3c4b90e8d079627a8bde838717fc8378925066219d408581e503b208340e141e5866219d40f285ff02ea29bc0f541e5924a0cc433a810b012e04ac05b85ff0be217cc2f78cf703ce08ec33583ed04ae189c91083b9076e00dc12781e502de034427087a70b42158489080290286499418289d114fe3fbc2698dc91d2234ac1138f768477249419886750216025c05b87a91345079e2f78cf7124a0cc433a810b03b2070e1058958825704ac0e1854f261104ae0e18e670bfe02dc19885b10cd61dcc4928675021604ac2a5855907720edc368803710aa08541b885a102de2bf426d91b50eed070e73381e681c7194407181c28243093c46c40e3866a04845c280e31786009c19d8b488387038c5e1835f0e22418c6308bcb0fcd060e492811d23ba42ca090cb0701c62f0c19c835f0e6e1c4c38191e9048a07c409087cb03b22a941238c608243038c5e18339160e26e409090b31bee1bc488a8183074105b619c80b722921c4c85e8703216639141d040e38ca20d3c31d8b85061a0cb42e480e302da18ac62c8675183e11fc0e140e381c61f041d440e3869e18ec5c28bf70586038c0b6862b18b212042e581c3861a18ec5c2834f02da4e440e1823b25b617e45a487ab1f3240841658eb9037e497a161cc61061a0ea41aa82c312490ea61a7863b170a225c0ba85f913310d565fb8c1f08fa0c34196865d1b2a31741d4875a869f18ec5c2830d03862d2419a834f0c1e194c62e85ff0b6231843d587e70f6a19cc27889b910aa31643ae824519f6108c0688355183d1d7631d8b85061a16c4493901f01ca1d943ae85f902ea42323b2c46d19551d7631d9027170913c6278830c8ca7070c5a4860f066a2c1c63087e70f621d9c329463b987a0c3431d85b10bfe0cb454087888c7731740e18c61187a2c1c31d89b10a5a216c3b286528c7712246264639a43207dc4fe430d8ca22c1c3ae8aa50f9618e437891150eba19745528c610c760c345c246398c7231740e18fa916911f2e61e84f3183d1ece44092c68387070c32e875c8387070c3aec75d18b1070e32882fd065e0dec74a87c117ee4e2c8fa85a103864eb44a9478989da31623aec4ed1879194e6da8a3c89e30cb42788a8118b119464dc84f5187918e6583865d18c24a3c5c282ab061a1c1484f92c714790c36155824724560c340b283350c710b0e630811d0cba)) (q (ReplayFast.packedGroup 6 0x4b2a0c2c00d039a28640c241cd81a2215a0c2c0d103d505ee0fb879b05961e92095c00d0fee04ac0fb88b4825722d400680d10fb60194095818502f21cdc199417986560acc0ba802706460cd4122922e8257003406887db0fee019490c90cb122a1bdc19983350dda0cac0ba890f06410346068800d0fee04ac30e825b00ca07b40f083330f3642f499f88b481a303440958065001a096c0f68179028225848f3915f11ae23420bcc0d102560194006825b03da44ac3cd90bd039a2322068c12b22561e84339822902f603440328df502f2003412d85ff065e41f410991b50a1905e6006825b00ca419c29a8df50b5e17fc3e78179041e15840ee8b09042e1132114c06502f614d42d785ff01a2186c3e7800d04b607b42ac83bd02e7246c0b7c5cf04aa07ba068c12b020a05bc068817311e10346095817b00ca003412d81ed0c3a37d415e822901a227b426185aa84530194006825b03da04ac30482b11b0a18840fb879b0e0608a40a042bd82de04ac098888f117505be095810502f600340b78df50b76219c45d84c9198207dc0b6416f8b7605ba158c065001a096c0f6820106860ac44338237848e078a0b9c065001a096c0f68173068604ac44a87b102de1c0c11441cd801a430499f817282f7266c92e812b825621bc09588b500ca0cbc41f85af02f604ac0068867039a13b44ee805d15f50736576805d13b105ee0958065001a096c0f6820082570194197800d04b604ac2ff817b039a196c8df81ed06650736006825b00ca07b40e6417b825605ec480800d025605ec50c88e482f701942ff832f001a196c8df86a514321fda095c12b02f5078e2dd846482f701940b7800d04b607b40b98a190f0105be3dd8c5282db28cc2768a28828327fc27689fa82570034102825b00ca04ac0f681cd1a6e2402095c065001a096c0f68205025605040b68e010eda1be40b78f9712cd05be0068205184e2b6c068416d801a081409888bb02da13b462b86171466486437b854d0ed644c4339839d074e150c121823f0baa2fb42948077043616dc2cc8363084105b6098800d040a01940be8c311452486431c86f70a9a1dac89886730a86090c2ed852f0902155a0a0c00d040a0bfc363878502821bdc3b58e010a8e05b461d8c3111ce337c5ee416d89da0e9c62b88e717d904c6032800d04b607b4098414180ca003412d81ed2246238c098cb7509da2df2095c00d040a226a068cb0d09da2c3a02ec1fb15b50036032805d0282003421580d0801b0194006805d028204ac17e87cf0b660cbc33a837302de0a6a095c131001a04ac08289e70c1e24040bd81cd068605b40b2911f0e121edc3f3417b80ca05d40b6c06502820174006832f0ce904ae006806502820174095816d11e105ce4f48b7282db04c40068065028201740958c51124a04742be82d280bb04c402e9281127904c60b68141001a196c2fe8065065e46fc8558ab1026224f437d82ab0ede40f20b6c141042a00320a0c00d0ed205b40c28065065e050432d8d950ee21a940b987f682db019419781410cb636543b886a505ae0ccc45a82ab207a07fc3fb4141a67a07843cd90bd02820ccc45a8233224505060328fd9020a06143b8811703e2361445a400d80ca00340a0933d02da07843cc906302f6009c19a86a50c061f9a0bdc141066600340a081e102f61e6a0f0d33d0c421894303879111aa13bc611419d833a091476e417ba17a4cf445a912303e2045c18c416d82820034014933c828300340b6814109da05ec4378237039a0aac16188e503fe40f461f416d828200340bd82c309da0af456290c112bd0506006817b0586050425f8065103a279c0f181e0828300340bd814102da08dc5bf416d903a0194198816d10dd0506006817b02820c349408bb882830194159865f20e20502186c00d02f60b0c1868201218227fa186c63f22550b0e03281c318a20b0c0f18b7b15f601940e187f90c0a22e2161c0650386314401484ed00ca070c62888af058611e419a8027124a2dcc08e88b915d90b0e3fc8c50857b0af428c851507850af63e18517233508ee85986f1222a0aac19881d9048a0c4c0b28674846f4cf40f1c22700c907860e6886f066e060a0e6cb7709da2dfa0bdc00d00ba01940f6813126e20ce437f85bb1279017654784ed153900c626287b0801b00349b886fb00ca1da40f68131006207c43b790ab0b5e353c688817a806301940f68737026100360328031044e019401887cf001a070c4238827039a00dc198805c839b019401881c30f9e003441381f1039a077c0f181dd03c23b148c2913f06ae1dcc619899b046e23c461a88ba846f1864907400d8bfa41bc05b85b303860cc400641cd80ca00c43e785fd20de02dc2d981c30662089c0e6800d83b219ac9c28675230a44fc1e680352806431400683c509c6136449886270c2e25520e6c065058e089c0e681f1046e27042d981c3047622bc5dc860f027908ee865886717de2bea11bc20122222752113c33102ea19d20e6c60f09da089c16389a10b66073409e8baa839b0b1c0e6422780ca070c19888af16e605b457641cd89da26841af87170ce6176c285931c82e7309c45a40318fee019411d87710b6200c40c2817318f61ffc11283cf066a089c0e686a508460d620b9c031030a08ec3b8837100ca21ac3e785fd02e6) (q (ReplayFast.packedGroup 6 0x34422d83f700a61cf439c867f02da3df40a08db318aa342c0a28e7d1dda129c0d281368283111c2224053800e3dec0f080571f020fdc22d805f008e003428382131a1603c40a081b9090a36cc7be843318aa4e1c1e38681083e1b043ab854f0c3e133c25180531f05084e02b800d1d2a0b0a0f0c0571f020fdc22d804701a20e2c7be816d0e7a06e468593ab07663bb491f82cb052106e6006850701e20504165848482db015c7c083f7008e003428387290cfe1a841238d0b18aa3bb41588db2800f015c7c08389000e342c20481451cfa07847bf816d043d001e7bf80071b66003406684391efa026c23580d11ece03940a9c589227d033602b8f810806315434287410d021b04074800d0a0e121422e84591f063df4029c4e1019a3b42003c0571f02011c06891df088a111c2198f7f1efa11640a98d0b01e2100c0a0873d0e7619fc3998ebb00fa3cdc003910b04e6109c7dc821d00a5054e02f80d1081202220a0c0471efe034422280571f02003428380f108060602086c4071f09019623880e480af019402b8197021a3de402f838921124e1c2d78afc821b3dfc0cb806502a6342c0c884590281015e00680d1008e11148ef806500ae4504053c4d520f9015e0dc804700ae01941c484052782432408680a68373011c109406581a2003402381531a16141c7bd81971efe262c22d80f103223de40dc843300ca12142ae873d0cfe043c62a8ebb1b663cdc8ef844b0a9e09fc756859e837306447bc80f1008e003428380d1247e4e1c6d9838b18aa3df4342843922d9065e26a800c8323011c0068507022649448b9879e808f065c7bc8f7f008e36cc77681911da2068c006850702fa03cc0e386bf0cfe494468586bd0d663a5c1144197808e36cc77681911da2068c0be800d0a0e3dfc07981c70d7e1b0c33f8741032e06e4685898b1d76060479b88d31ecd06e67bf81971ef6116c776800d0a0e05f407981531f020fdc186419781a2065c9ef8d0a832f011c6d98eed03223b440d1800d0a0e05f47bf80f3038e1b0c3a086bf0cfe065c06881b91d763cdc8408ead0302234c7dc8407220106062198447030212120dcc389008e36cc0c8819707de4e1c33a81ea808f00340be8507013a011c7bc81b91a163bb47bf821707de0c4c4c5864307122bf49c3421781d2315410b86811f061b0426f43138a4e1494640898a83733bb47bf800d008e3de40dc81531f0205f4283852105ce3dec1fb845b061b08a40d286ab094e04dc35d42e7881247ba023c047037303ac7764047808e3e040a9817d1a16331c7bf404785ce39f402381b905ff3b4400685070802315434086c1019b2bc4776404785ce39f40be80cd1ef60fcc17f804705ae06e60a28d0a819b3bb404b804702fa003428380d105fe028c343868d0e361b040e380cd0352069c7c18f7708e213840dc83791efa37bc8ea42ff887e3dfa173c17d05ce1a346658f7e85cf05f400685070d821aac77642d798aa03a490542d382124f12165c4391b650b0e8d78f66826f1c940fe83d5002604da158c0f301a2111421984471efa1164242873d0cfe3aec158421781e6315433e86810d121b049488af1042d0af6079873d0cfe315475d8db305633cdc109d10b1ecd043e685867f18aa02046d9810f1f71083e6bf8c7082270344219843f088a36ca087d13527690436087810d0712324408941eb81a20a847b341e1894a47b47c1416d81a20ff42018f791a16017c04440838106113a0a0d07d1ef904c62e08f86822715ac1f440e7887e1b22068c1eb02823dfc0898f790262342c019867d0d12034466581e081a303446d98eed041e3b440bf8e1f01ce04340b693c4841f044c7bc81410262342c019867b0e363dfc270820081a3044c7bc81410262342c019867b0e363bb47bf80d10401078e028812c82db05f40898f791efe04c46858cc703c1044e089816c8293069c0d28f7705ce39f2089c077022605240b04185894e1ada0a4ceed00ee0522089c0771dda044c0b1814999023dec0c2820e8227039c08982e71eee3bb40a48f8103c605f49e041e3834e3dfc6af86bf1ece078c07b8db28403147c7be40e781ce07820c0c4591ef9039e77681311a1600ec1008f8103d605047bf851b1caa19f434086850d121b043a08af11da2039c21c821281cf05047bf80e70146121422c8180848f129c114c1451cf9080609881eb030a08047bd8eed041f36cc6858f7f08b6050407381e30d7e1cf4107848515e210e410bced1042713847be420f8a323dfa100cc9101b207ac7c2840b0aea47d20f5cf7f1f0607ac2898eec83d73e0c0c28db302da3dfc22e814101ce078c39e84410909078e0a0867f18a907866d9818581ee3d9a0a0cf7f01b20fbc0a08f8107fa0fdc7bc91d11ef506060688f7c8283050406c818124863de20c0cf7f07fe05b60988d0a8283262c098c0f91ecd04ae34a81a5020f053473e40d1830202162708ed080cb116c07884850e7a1ca433f919e801b0194095800d04b607b40688433020e02144ea81310b76175416a8200820f0194006825b03da03440a0895f039a05b2042c065001a03440be818512be0ce41af87130e2e1c4437487030ef219cc831816d048e16ec9bc924103c6098c93885d7020e02120c2c18503c2003419c936110cd078600681cd848e16ec19c81e30bbe) (ReplayFast.packedGroup 6 0x28e0538c7080e300047bc83ef07e241f47bd4001800e387c0388db301460002038c02f24d6014e2088f84805f04dc6d9802f009e02fc0298f79088e102447f4053824e02fc09b8db3005e013c0298f8300e23b447c080071c3e034405d84471efe3de41fe850f093a0304268861d008e050440340c1800e387c07f875321ba05048e540bf826e36cc017804f00a63e0c7c080071c3e03447bd84a3017e02ec21984471efe3de4638871d06c102fe0298f831f023dec251802f000e387c0388ed101fe05f40848f791efe041c089821e80a7001c70f80711da203fc09b8db31f0202fc2238f7f1ef2014c68580f1028212a2029c0bf026e36cc2238f791efe10cc7c080071c3e014c7bd83610e421cf40854053817e04dc6d980c1016e001c70f8f81088e3de424e8f7f07fa01c47688053000e387c0a0c17f1dd9030600381371b6602fc2238f7901a2387c0388ed101fe10cc7bf80c10172049e0be81451dd903060038e1f1f02127402583fd009e01646858f3724a219f438f90dd0762379409340bf800e387c0388ed101fe04dc6d98f8101a2318c7bc8141017e3e440be8d0b239615a434f80c123d505060038e1f18c63de40388ed1026e36cc7c08141009e342c20087ef1dd9050603881371b6603440a080ba828b001c70f8f8100e23b4407f81a30ade3dfa0a0c00705dd01c604d80d100e23e0c236895c81cf1c8439e829080e33dfc7c08423000e387c28780711dda06a407981c70d7e293c39887e51cfa06dc08380e7013603440724071826e36cc7bf802f009e3e04287845d0136001c70f80d102fa152421984471ef2012c24e83fd0282121439e87290e421cc425883ab076213447bd837d061e11ac03884a105ed05067bf80f31dd904de7768133800e387c091c18b0001039e2878f7d000e387c2358f7b0946126c26540a383163bb2017c00702c500067c2800101ce034483a40019ece048c68580071c3e000407e8e7d01fe3b44073809d0f2e0fbc4c5838907d20f9493c861b2316461410c8331033d00067bf80011f0200bc08380a31a161e5c091c25b03d5028e07380d127be00bc073838b014610cc02a83c1022710547c240a39efe3dec0008f8101da001c70f804301461a443a0810b85223bb2083c3f702d63dea017c0011f02039c7bf80ed000e387c02180d11efa10e4051868b0d4604940178d0b020e0fbc9d5410781ce001c70f80431efe3e047be8439005e342c07680a30d221d0422c80d1090a12dc44293df1ef500be20182d68003039c7bf80071c3e010c0838d0b00023df421c82d707de262c1c48f85008e0fa41f284db1ece16548c59185042a0efa000c1071a16039c7bf80ed000e02740898f7b1316000433d86b11dda3dfc0038e1f02163e0c270802f1da1041e0738f7f000e387c02a84131dda053473e81071efa0e2c09181a507a204ca091c09b1efe03b42898f8308da1384768847f000e387c02180d10146059c3e38f76820f069421c85190265039e7bf80071c3e010c7bc8cc71996342c34586a301ce0ff47c08107093e0492073cf7f1ef2332c343871b0d161a8c6638d0b000e387c021812f1f02039c24b8107024604dc7bd840d20fa080209bcccb0d161c843948687087e0234036837f18e20a1c1d686610c2207d415688a4820f001c70f80fd020d039e665868b0d4603b402180e700260492097cccb0d161a8c076849d2396004c0734113880a41f2085c0071c3e062c2898216821312c437991ca819703f41a540a7894612ac0838f80808f011c1c4810d07ca11c40688f6727160a92041c0071c3e06fc0dd8e7d1dda3b440bf86aa808f011c0a98f66808f3de40038e1f093e3dfc77680f3008e001c70f8f790096141c0418f830352029c685840d20fa3df421a81331b66053473e8f9b02fa032a053c507014d020e0238f790a0e3dfc0418e7d029a342c053c0cd014e3df2066d25122e6267a041c4711efe3bb407980071c3e3de402580d11f3605fc33b80e480af024c22c843520e5011e7bc8f7f1f020ff40038e1f093a012c29080470a4e19140cc84e119a63df2023c5211dda3de47bf8f8107fa001c70f849d02c6011c029c1371309011e0038e1f01a2062c0bf8db31da2013c05d84e10105001e02380071ef2014c73e81091efe044c0a28d0b019a042a029cf7f00ae342c09780531ef6001c7bc8c910322117c2c08f8680af04bc0298f7b00ae04de2078f8480af014c7bd800d00ae148423891fc825f04bc023813703c6342a09bc05700ee0582085d3c51b6502160208e5480a7011c0298db3010a0b4c73e4085810a034402380531b66477c2d9800d00ae3e040038f7907e6129c10f8f7f089a083c76884e12449014e0298f7e810b015c7c080071ef20fcc02380d1088a36cc0428f7d0876042c73e81451a16315433d871b195d042e0428f7d01a2011c2228db3000e3de421d80571f020fcc2538d7a810b034402384451b660f2c02b8f81001a141c09b8e7d094e042c4ad8eed010a359c578413780ae3e040038f7907e605146858c550cf61c942588f8309c20bfa085c04700ae3e040038f7907e6003428384a724021cac842875715ca133c768861f02161d2a029c0571f02001c7bc83f3008e0034283845b022603b40c884851a161cf40a287290dea39f2003cf7f000e3dec02b8f81008e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf4317839b00be04a420385b7236a00da019c6c706de1d5436a87130f0a0a4c121836506be176c07881a708be43a2017c21109fa0a7c79c830515422c0c5df8935136a1cdc0bc8b82804b06b498840198ac24b62008c0950132380c031884a80130a841ba40078b7a16ec51d40019dda04cc6d980110002019c46f400180123dfc28980f300023df423181a90126001c70f8019031a43a200cc0331ef200440238e7d009e00643f48f8700963d9a00ccf7f1ef600944c583f7003100960008f7d070619fc3948f7f01e6001c70f8025005e4d54685404f826636cc0198f7900b602540048f7f0a2603cc0d484f90002001c70f80d10d7e071c0be817f01723b447b3826d04f2044435492ed09c9011e0048f7f0a2603cc0d480d11ece012c7c38047149e1afc87e4047800e387c07e80331ef200440238008809704cc6d980331ef2016c0688c9105320a4c7bb8f65254609b422583690545011e1a587e91ef500ce00881331b6600247bf851300023df406688de802300247bf851301e600047be8463000e387c1f780111ef600cc7bc804b070210d406684851a161cf4206872105e23e02019c011021a3dea008c3ef026636cc0048f7f0a2603cc0d480011efa03441c180471ef200cc7c084a3004a1cac39486c10e7a00446af404780023df41c180091efe144c0798463086a03342428d0b0e7a00bc394802480670fbc0998db300123dfc28980f3035203442098411021e1afc39e8011038d00be0538008803305347c0400980023df400484591efd00260178f83006600247c380471eee069c0178f811f0600047be8093000e387c068804f1a1600f40778e5500ca1a0466a86c10032020c28d8f7e809f00247c380471eee00bc7c1800701a2013c051807119aa021400c40a3805e3e047c180011efa001c70f806d1ef63dfc1738f79093a10d40514085837e0572038cf8300123e1c23a80471eee00bc7c080071c3e03440998db3012a01c40bf895d1da101c60d380011efa024c34986bb1abe3dfa032c06700c9002600481331b6500260178f83001200ce0198f7e8013011c7bb8299034e00047be8093000e387c0048d0b00ce00f40778065a1ea3952004c0091ef2011c7bb8299005e3e047c182e71ef601b47bf81a700023df404980d101e6146c78f90e90e8200460be8181247d00260238f770532069c0178f8100023df404980071c3e12740328d0b002200240428db300e2028c21a8f7e814700047be8381000e387c02592e2810b10ec3de401180023df4049802f1f02011c7bb81a70532019468580071c3e00440388db301d610ec95a869480e30fbc6594011805e3e040238f770022013e0798f7e802300047be8093034e0a640328d0b0702001c70f849d0096441c34a86a30e421b7c1d58433087636cc02785491f2205f412d91cb1ece004495187611ec90196033840101de43d40424047805e3e047c180011efa001c70f80d11efe04cc079851b1b6602541bc8f87008e342c01e80cd080639547bc867b0d0a016c36e87411ece060405e92a311a6096c7b28f3700a7074c3b04047826636cc0178f811efe3e0c0008f7d000e387c0238f7b00a63de421a80e700c9014e7c2841500a5019621a836080a704cc029404781a202540e0806480673e041f783fd07ee3de48f78f7a805f3e0c0178047006604cc4c58053996636ca019c0071c3e3e0c0298d0b007a03bc03e867b0d6207f40008f7d005e3dec230806d012604cc6d980331cfa03f40d281350d2601c40dd81c11da23ddc1a091ba80673e0c01981331b66016c04a8047043e00bc7bd80011efa11841c180071c3e014c685803d01de01f433d872507ae184403684b50126034464881bf00e2068c0a481a71da23ddc088927906f20bb47c3838f0abe00dc0e786610202040c2f2848c80e302540008f7d08c20e0c39283d700da024c068869301ca11d409840538066011c06893aa806700047be802f1ef611841c18f7900a619f403883d700da024c7bf803301e6342c095855d0b8247dc7c340718e4e014e0008f7d1efe1ccc28f404780a63de40008f7d1efe3e1420b8d0b24a219ec38d851e805f00bc2058f84805f011c23883e507261f8c000c0071c3e3bb400081231b65000677680bb1f0606a47bf80bb014605f405f8f7f1dda02ec7c1851308ba00047bd80f3086600bc038907d090a103415e8d0a817700047bd8eed005e001c70f907d09c20fbc2068ed10fde342a051ceed01e63e0c05d8513038d00067768f7f000e387c07f8ed1011e068c0bf81070002028c060809b01a203940e08f7719aa3d9c13689ef04a500060038e1f1dda03fc768817f0346023c05180c1017e3dfc000809b01a24c240cc832b020e03940e08f7704aa3352083c45b00da03cc28c90e881ff1384051c0bf1efe00047bc83f108b63bb407984331f0602ec0d48513038e12140be873d057a1ca40518d0a818310ac05fceed00023de47bf80f3017e115c235846d08de3dec7c180bb1f0e06a428981c702fa152468585bd1ce902fe05f80070182342c2a48f9109c20bba060cf7f1dda14647bf80011ef2494434086c1017e3bb4079809b01a2020c07240bf9dda3dfc07980071c3e3e0c0d4851309f602ee0008f79005e1afc33f92511a1602ec0e58f7a817700047bc86bf0cfe494468587291f06) (ReplayFast.packedGroup 6 0x29a05fc1751cfd029e0538b8f02d22fcc181826a8177029c5c7832f15b242c43d890bd098a2d748b18742814f029c590890917e1029e05382e90176003432c85fd17b20acc2798bcd004e41bc60a40a78176029c5f940bb96ba2fc4009821e814f180c31087a50e320acc1748897066a0d341af8b8e81470d0c11b40858dd61bb484f871710460b12041cd79224501ee182800080e30a745ef4069a0ce4a92032c9130019018e26683530051017e44c87d480b741a419c84c080af0d4c88d404f9482273c4de820513e101360e0835a809716bc1a6804b0afe0edc9af404b8b5e0ef405a8454809316bc2ff81c303da2154014804785663054013403da212219a017c9a907a6263200ac331016e06740ec4013867216ec30692ca80170cec9654005853e0844017803d000a002c8f38f39060a0b1c48383ef1e8a244484180130a8e3cf494d862f20861db420384150c0e117c36d8f3f1a0a276c1ed80f1047e1cb4397829721b21a140624013a3ce004c298906b0a86181c3b686db0dde276c11f81d504c1004e79c8305058e3d1400a85dd0c0e150c3b687670db61e142ea85db0026011a00acf39060a0b1c7a286210ce224843d08015002644c4023c24313b500f6002800b005e479401e8211000a00bc14f8a491e8612ec525403d805e002c0028211096a18f42ee929b053e4794524849f1e72055470b40338a0e0032017c00500164a0444640158c421e6c3b38f391e8a151c83583050a620b1c0098d0502ae103c0a58f431e7e129c73b40138aba117c0788e7524a23cfc33d857921da278c79a400b84220a7c0058ee5000a00bc005882f06ca1c4c38a879d0c42177c303801309362342009d0bd05822bda005c0330b460fbc2ce855d005e0014108829f008e012402683050016341401e8e550cf619f439290ed0e3e004c73b82df028e0b6c79a8e171e760a54117801519c63cf42038f410f1e3cfa009c3ef1caa19f438f867b03fa0e149e58b2900263cfc25d8407075e3cf201ec041007a3cf470b8407028e3d0479f81851ced002e00581f91392080c4ef400b87de01342ae84b50016056c16f82db009603bc72a81af0d021a147b486c10e82069c7b783ef0422013a025c3ef0422342468d81d1034e0a5411786cf0da61b043a0804b1a46013e28d8d5f019e05f4912861f09f210cc7ab8484809703cc691400b801603cc0778d2280170fbc02681470aba002c025804f19ca34a468f85732796129c68486ad0d5e074486c872f0fc208ba027c55d1caa06bc33d81fd009e15cc7eb93cb1d1d013e73d93cb1ed9012e2ae85710af234a40d78f7480170fbc02681470aba002c67281a51c12347c2038d1d034a01a41f785791a46342428d845f052e033c02b81ab244a34842708cf28017051c1f7855d1caa06bc33d867d0cfe07f438f800b009e012c2bc8f6b087a3dba027c469279639d4742404b9caa19f438f867b03fa3f147438b29070a12ec72f400b83fa15741f781af00ce051c25a840700963db47e88e8705b2069459483851b0e002c8bc404b8e4a1574025404d8aba084479c8d19007e03bc72a81af0cf6000439285730af23eec7d8804b80c63632024c4b504220b1c30483050c423ce40b18d190f421e94417811d00ce00fc0778e550ce61c642be867f06be21840d3867122f2176a023c0330b460fbc2ce855d04220a7c20a840f00920c14163804680933ce47d78fb51f62013409d828706fe36e439391cd1f21011e01985a3082a00bc108829f02a2052c0238e771be63a1424e88d0808f0a7c01985a3081e054420a859d0aba00bc10880470f2a1abc39780491e7a3d041438f3e80931e5435390dd01fa00bc024804a808f38bc7188e331b4a0a1a019c02f000a084414f8f451f720c1416380470066016c746805f02a2013c71a405f84223ee402d8e8d1e8a07e469380ef058e08447a2805f00fa19ec0fe8b2900c712ec468405f88063f7202dc2df02963faa027c1f901fa1e5435390dd0097126c0254033858e3ee41088f45096a27244ef82030066349c0a8814b1c6a3a3407e87950d4e437451784bb009706340924033858e3ee403b80ef006601ec0ad8e8d0cf604740d281fd165204d430382af1aa9011e14f8f0280670b1c16f82db1ee64b947e1402f853e00bc7dc8fb7032e168a017c0050c4a1e9438c802f105e0d9414f8305058e00cc2d18fe302aa053c0ab8e351d1a349c3ca80ef149e1afc3e1818d0a321aaa019c3ef0c4a1e9438c836508f2069c3d0867322621e6c37487c30baa146422f8299008e49a4019806b10be4d44405403381e600ca023c0f3107220ec019c04b0d3900be108829f120e065c7a14005853e084427e890712220034017829f1e720c1416383ef0aba00cc52989cd14e2212442285830daa1c4c3c28243047e0d941af85d50bb603bc14a81a70b8645e403286cd000900ce14f8f39060a0b1c1f7855d0066283c56886c7008e1b543c290ed0486176c33d80f124a24d5471540338a0e0fbc019881b13ca207c363836f0e261e141b2835f0bb617142e181a701e63c7c025d0e90e8213dc242403389aa3d0c28382c707de157401984f509a21d6486c8af3008f1b1c3aa86d50e9a08fa019c507008e1b1c3aa86d5048602440338032808f13547a18f45191621cc4ab8af309e6126c24c8ae71c2e)) (q (ReplayFast.packedGroup 6 0xa7c00081f7046215e479c8e4d001e0fd2000c29f012600042ae85a11f71000600082b301c6186c07e82f281270004002829f05660b1c1838a0f03ee3ce47dc854f0b42157430d82f3025e0a3c3a681d50d961b7c12685bb01263eea097cf391f3a45748ad8251063636e42598ed30312260a07ec335058e0c1c1af87130e2e1ba485e867303ae03f40fb822d0d961b7c09782631f3a027418d83151da606240cd8938825f0a3c777824c81fb0d7c38990bd03ae1c4483186e9058e098415f828f0e9a177c36586df0fce0932070c0e101972b7453c861b1f9e031414f81f71e72032c2ca8b9310f60b8c7dd83350ac631aa070c8c9018a186c7e7912b25021e843d291310e32038419a835f1721038630d8c6b04364d4453b40cb853e3ee2063c1f71a61024e2b8927d2346253a048c669074a21da047c2cf0c86353a028cc8b04ba325200bc01701f23ee200bccb31ba202249d580511fee38f400b9015011e4004048868b0d7e024c808814d1b623c2c06380eb199207148b38fb881270dfc24e83f30aee3c2a047c017202a02240288e3d27563fdc010801f1966374406383e5011e402c1668eda802f32cc0448051002e031c71e401781120084049801707ca4002049c4712002005e00b900a81231ca452784b1202205340658e98802f012c9d58ff706fe01b404480511c7a468c7a780391966374421f8ccb07e21a2c062812f0e4240441d6814d1d3207cc07e8016811f115c7fb8dd108d611cc2389005202e405480589930702332c343871b084e1c3412c831b0c9e3fc2046c9d7022d022e2dd89ba802b047400a40858f164b2a018c0310fcd012e025814111ba13cc477404b8116021402580932495012e042804b011e0244895879b0e060c44453808d0dd2098c4208149044e1faa045c08502822464895879b026e022c1e48bd10109022e04281411232045c025835d0052023c048912b0f361c0c18888a705661ba42ff808b0c3614d49348841041a082c2e7409399ea1dea025c08500961884301808480970384025879b012602140828919027605169d0800c81271de4049809124c504de4778703010a04dc27a80490fd504ee04281050f361c0c0a3883b104a04ec08b88211066322427a882b00921f2209dc79b217a07c47cb8820809703843cd804b0ef2492c04288672182205a09bc13b10cd012e0a0804b0282219a025c79b026e17fc0a28327028e31d4420804b15022432025c4ef009623720a3c79b0dd249a20a2c70302773224453413782822462070c093012203843cd877924c622fa070c0850c42181c45b4085828a0214070813b09ea20ca042c08501c213d44014085826e051c04281f103ee213c0fd88f710c2353c37183c8810b0384042808d0122097c3768717028e3c5c4274147814e04da042c08d0122021413140e1826e03840a380a70fa1051e07087cd02761f243e282a9011a02440fb8268828b03840a287d709ea22ca09dc13b02a6024c04892630efe1c240aa8145028d0556049809124c61dd43da877f0e1204dc0478311269600343e9887482a703843f5814989ea23ba09dc0e1027605043f584f711b90506049809124c616ec476413b826e0ca42d980ba826f04dc070c0e10dce1d7c087814081c3043c070926910910386087808f011a04ec0ba892b01c218dc8be85bb1b3d038609d800d011602c405580e1024b1404092413b821e22b409d87070eea052447081c3123a492c4954149821e13cc4794147912632244294145821e23cc0a284f50fe105164958871028a0cd40498091028e2474925877f0e123224456834d1122183c67d4147828e003432e886a828f2124495881f10e2023404881f7028e1b9c1324147812602445fa414590e2003404881452742207c48e81ff115624aa0a2c145115a02340488849103e07dc13482a7112d051664487070eea0506048809324c624aa09dcc8910e104de3f884f511e504d629f861d000900de01b841d21cd04ce8ab837a814b20dc052413183ba37fa095c40723d904a6266831e824f0d0c06f4123851a174c14141118b221752087cb31001900f601e800d096a043c30e81110c0e18843cc9063250225fc3e0922500522eac27c913d1c461e2c5ba4111824630a201ec111001a043c26384bb043e00f42d783b9159e4ea4862842b244a049628180e4807b00f425d800d096a311c091d12b0f32418c491403d896a003408781110976131c10f8499214246843018645007a47842f68a928223044409184f30976302c8508c08824712d4006912b0f32418c091892310cd048e25a800d22561e6483181111246199461b411383360c8c13990908223045c0f8810f22561e6c85e928110ce0b14891811d09361d0c5ba410f8c3a1efc087811109764a0461b88c51bea2f4461d4111821e12ec0888a292182219a088d12b0f4219cc3cd87790ece181c25d83ef0e7d043e94089a709ea30a2086c2c110cd042e700886682130d0c99841078bd623ea081c48b1ad903b6076929080d701ac3f640e78bde039a080c2b7234d03fe29e87a281e717fc53540ef82a24af2073c5e90dc9034632e8442819f135c74a40c5801a2cc4060ca172502285205dcead001900ce0198b210d722fcc053c7d3001900ce01984f9058e05a45f982dd10ca2faa019c2e900662fac16380bb066a) (ReplayFast.packedGroup 6 0x2b146e98a06801f06545d54001a2561e6c85e88c900b6000408b81f1058a04743a18a7c8003186c02d85af0bfe14d415980010ab20ef400781ef15f2173a007c0990002016c015825b001e012404a4001801e016c015825b069200042d785ff0a6a186c15985fb1b26153c02480970b9e0164229842b09c6423c30d805722360b6441e402b80be00ac94088428057017c007802b069216bc30d805b0bfe14d415985fb011e02542a780970b9e016422a40978c36007c118883d0172115204ac5ff0a6a186c15985fb092216bc2ac83bd01e608c441e836715fa21648c1408f8092016a015c05f1192016c895879b217a045c0f882c5023a1d0c4a540018c3a0004015405f8c3614d4047805b273617fc15985cf041622a202dc03d00be003c43e805f0b5e14d4464912b0f3642f404a912303e2156448d805b0386025a04ac05f0b5e003c02d81c302fa17fc89587a50e320034283809514ba20a442a8a5b0f860d7c1b2848308f60cfc19e8024812b017c2d78535012a07c42ac83bd1192016c0e185ff0c3607dc3fd8172812b232402d805f038644ac04f809514bd027e895879b217a00344e2806c812b003421989fb02f627145a7405f80be2324895879b217a045c0f8912300dd017e464912b0f3642f408b81f12246003c2798b5908fa1f0a02dc8c922561e6c85e805b022e07c4891872309e625aa02dc00f119244ac3d287190c3a017c04a84bd10c607dc53993a120d2016c1af40959192017c2d78095013e16bc29a81f10ab2246c1de85ff22561e9438c800d152e032449981f7127e422c8a489768193186c895879b0e0642f48598187249e09140f785ce813f07c42ff880503ee20d4006908b14d102562d78af900be07c404a809f0b5e14d402f81f10ab2246c46483bd0bfe44ac3cd87030c36173c11881ef048a47a419a885c813f13d42d785350ab20ef400784370bfe158448d88c922561e6c30d87030b9e08c40f7883d048a022415291e91c720cd44979367131102562d7853500be07c42ac839d09ea25b424485e12502335a02fc8c922561e6c85e91230c3614d404a808f057e0a9c2ff809f04160b1402f85ce813f025429a808f119217fc895879b217a448c30d8779057e0b142f182a700be173c0f78cd7048a355a04ac8c922561e6c85e9123057e0b14153809500be16bc29a8559012f0ef42ff861b02dd0256464912b0f3642f4891800f058a0afc2f183490b5e1de42a78cd70b76245c2d3400f812a025c29a808d001e37d4464809f05660bf4064909102ea22c2064c8c90a6a02340078df5012e027c17e832b1161027e895879b217a07c417e9123169e13cc5a64095812a232204bc8c9012e025600684d50c3616c4081825b22561e6c85e8535011a07c416282bf054e448c2cb83ef007a027c04a939b1132488a04fc61b0a6a0234105808f0bfe173a04bc03d06ba165c14f800d09aa3f8a049c2b3273615fc01a85ce811f083467b811680db003489182c5023a13cc24d817d00da2494037d28116d501b6891806d1dfe280a036c06d0f0e1c5415f85df0c42448c037928116a501be3d09131057e177c891850702f620a4185835f06ca17544908243052e0cfc22f804a80db427c3ce926d057d01a64b98a191271012e0258600804b012c8744019809608d2008c04b0d35003e2cb85350bfe01a403680ff001e023c55b82f9217e0ed400883dd09221582007c5350b2e01b42c7800f200203fc00c8025083501b63a2801980d2165c30d868f00de165c80583e10a6a162c6fa8f0700da1014204801880db165c8028df50a6a35842a98ff7095a190c21a870d059e308200cc5350b2e162c2ff907b08420eec496801907ba04540af40258b2e003c69c855120160094802846f0ac90096078845b0b2e01b41f7855d1c860e0c393872b0e521ccc344908501260acc15a8ccd05ca025c7d38ff1004a3b6a049c59724fe024c1ee80951ba2109406b809f01d9024e16380fb022a046474c90f11db501a603485b724b901a629a808d0b2e37d41f7853f0c36405c2c5868f001e0f8c1f08d392016117c01e9011080a35847fb84ad086201043868735200900ae30d8fcf053e00ac2cb8fb8805714d430d802b0f064bdc034858a8057038430d8fcf056617fc93f802b022e10dc2d7855b026e024c8e8812b20fa0364656836708a1024e14f8fb11a320fec1fc87c28057038430d8fcf053e0acc80c854f00563ec47d783f507e20fcc0a68fda8057153c7e7829f056617fc1ca80d9234610a2000c61b1f9e0acc97085790b460a7c07080930b46186c7e780010ada0acc08b85af0ab6032404b80990056034c01183252756389417581588193168c00081170ab60ef42b682b30c364b8411885ce8127364c04940018b46032c30d8fcf053e04bc30d8fcf0af23ec410d80c9066a04ec0008ad106be4c9438a83f90dae090209dc5731f7616ec51f40c98b460acc2b9861b192e14d417a8fbb0af208c415985a3192e032463e80970c960cac049808b1e723e2407984f7077a14ca097c29f025e29c44e682b30c360a7c00282f3066a0d7c38a86d7027607c42a783e7048504ee538861b05660bcc19a835f0e2e19cc14f80050bfe273493f9297026e156c84b8a82826f186c41e93aa825f3ee42b98fbb01fb16ec5534093a48a003c12483f48003))) (q (q (ReplayFast.packedGroup 6 0x13d44b189372432051413a4025805204142d6803f1192009401c82a90c120414311879b217a4bec54f92c7146d00e627c938b0019009608288e9007e010c464861d0066168c01c810522561e6c3748603042205f4028888314aa013c59a89f1227619c46838eeb098e01e414985c30f2613b401240518032041489587992146418c301832f1b0a15f4468811d023e131c0cf80ad001a2154225800908923a549c581e9093e053c27c83cb2056351c8178ea51e32386432a84af034a0a6494640438ffa00fe006803f09fe2324895879b217a0144940811d020a010c5a24051803213fc32e832d033e0a04168404384663b5a01fc01911920cb401f81050c3e07c46c288c080830064196803f8b662a0201cccb30052005c0a5815102ae00f41ae8deb1d7a39847978043031603ac0d28221038a096c35e87fd0d1201c2016c32b1c7d007e302823a803b11f4019401b83e2023200cc019096a190404c4019803a006400d81571945006600c801b0bfe17f402a855d005a007c6328c95191e4bfc7fa90ed0cf602041f78088803f00b4323801b0c9217fc00c805104221f7400f8289104e211c02a855d0bfa32846328c95191e4bfc65285a307de00e464d917724de4f1c64f80b722fe04b43978c790d0a4d5201cc55d0036010401c8c9d08b639d201cc3ef0bfe211c2ae801b0ae2329c22f807d0cf643b4035874d03420b1c0a18c7f034a3212016c01b0bfe00b410881df22ba096c9188061194231946398c9b087e0ffc8a8402d805a006c6458019191e0744632803f25fe32842fe805100aa15742ff85a300720fbc12d921d035e082433d867d0e4a43b4362822b25d2081c95b83d9055215c45158c9d19a20a1c3c7861509120e1c86d405180363194645823d191d00e602a855d0bfe17f42d183ef0032006c6328c8b191e4bfc0d7921d09fa182433d867121da4ba200cc01b0bfe17f400c859d194900662ae801b0c92191c6528ca118ca15e42b980f1193a329c1fc803900a231cc02982851a7e325c03a82df193231fc14c81b10032198c0488c9a80a7006c2ae8c65194a15e464e8573194e32840288c730072322c7f085ff0bfa001427e82d1086601fc9808c9b24de327c8bf84ad0e4e325436f805280ff006c632803f194232741fc803301e2157404f841119360dfc14387270e5e1c7c34283ad03f601fa04fc01b1942319464e83f90066157420c926f193e45fc1c187270e664a04213405180363294650803919160fe42ff86490c8217f4323809d051a001427e82d10866454402881331a7d00e600d85ff0bfa027c9e681310422326c01c8c7304b6029204fc061279902469378c9e8113168c65240778b7630fa02ac01b194a17fc2fe859c805b006c652401d992e006e04885ff0bfa168c048801b005a161402a801c805b015404885e90bce01dc01692a718de008483b40778036015404885ff0bfa4a742cf801d996a31bc65991c10039006e02a8091006617fc2fe801b0b3e31bc07c93ad011232c401083e9196a0fcc65d81571951006e0168055012217a42f3858b215a31bc07c80890042006a02ac091013e41f4323807700aa2bf203bc02d0122027c83e8077006617fc2fe83bf1322136c2838cb719720334658409f812217fc2fe809f0b4632d204fc091006617fc2fe83f90b4632e202ad249089900b604892e0803b00cc2ff8647197231bc1f88cb1077e0074016805513590266293800c812b16ec5c340918fbe0032038c4330591004686c80108067043c0388099006644ac3cd87670ef2025408588670c064afc56a809109ea253446185c6812b01c404a8099813201c4464912b0f3642f404f811703e2457c162811d25021d0c5af409f813201c400688c90bfe10cc2d781c310aa0314895928114ee05ec5c840998e1e01c204ac03321820302047c339101d01c656e80c303ca26340478b6100e22e4c10f8bf90c1a24242dd80851649023e0f2898d00e22e4c19c8183011e29e2038c071001a2b7404a8b610cba2fe404c8a7910d603141558d4d0065026650c80c0812f183c1a18030812b23d459280970c1e0cd432e8add012a29e443580c5006607fc8878bf8812b23d4592832f15ba025406040978c5a09aa04ac639013a3e32047d3610181019683e912480af13d44a2894103ce24ea015c9e122462802007c00f00562eb402d80571752019402f8ba680cb2b140158d711759016e032805b174e299c0078a07053e07ec10883011e71019602d8ba714ce2eb48f38ac480b7015c5d4800f00b600045d6405b801e015c5d48595053e0c047dc40578b7a003c92e80a7175900ae053800f80562e2c02b8ba9001e2eb42fe8065174e14ac006865900b616f44458b951026299c1ef8a0680cb015c5d48b1300ca0894503406580ca2e5402b8ba900562e2c3f987870ec62c4c30985bd04de2e8a032c057175201945338b13140e088c56240658b5e003c5d6805b065202ea02dc05717522c4c5a78127140d003e02b800f1751015e02b80291759015e006865900ae2e9c2fe8a0717562c4c307802b171614b42dd888b172a016c59d8a6680b716cc40989a10279015e00685950c2e161a015c029175a00ac2cd8b13140e00344898809175217cc2f780df037a0cd44d08897116100ae5d3802b097e2eb2015c02b00ca2ea2015cba71626) (ReplayFast.packedGroup 6 0x1e6c85e86e9004e219c546802983ee0b140c78266804f44ac3cc9063219e4b4a012c02527420006012801b0052000401384f525022f444db4027934a497200dc025000e006c013802b006600ec0be8507250200f4014811703e244ac3d0867300722e7c3f9805f178100e689587a50e321e8489886030f860d9489b833d24ba090c22f8793007100ae012801b004e00ec014805f218644ac3cc90631c324b4c70d89a509e63072013c0250036045c0f8802700561f04014800122561e8433985db17a24a043cd86e919e23072015c027004a4a043e0802917a2000455140278036009408b81f1000e009c9408025022e07c4433915f0102298a013c03322561e8433991310f3642f43749281212e090c2ed886708064cfc6a9826716d6047404e93d4803705f401281c3002f0094895879b217a001c2d780170052270c03583272502251c433933f12e1005e01285af002e2b3c1dc845501361f0426a866f0a42012405984f909ba138470c81010056152c00d4017804a187400b85af000216842aa88010bea17bc90483ed023604fc07382fd004e0cd403882fa802f00942d784330a0e44ac3cc90a3000e18740f8803d000225442d085c900861df402589a5105a005c013864f00ae05ec9408980804f44ac3cc9063103233b200bc507000e0bf400b80268097386482e901720963994233814f03663b0a021c025000217240f8808100d60a7c0158fe88073019c025402b804a0004895879b217a2694036882c804f44ac3d0913112d234e480090171e1611a403a8793009500960129281008626cc02184f5186d00960038027004a0034895879b217a00ec577802b2502010c433933f153d009601380250f820032013c61d000a2324013912b0f361c0c85e80150056016c01c81710cf1016e4928026807316cc08e88f9058a07c403c824f12b1009e01c8603005244ac3d28719226e452419a8027005500e6895879920c61e843398043177a2e6c37092d305c22ed427c9225006500ae02192811701001e003806f09ea1512003c043000e4a0451b4007801a00e4895879b217a001c197803b15de23244e182d103e2448c4fc4007807200ac19881c3022e001c15981750225001e01581c3022e07c401c912b0f3642f4000800713f2448c88989d2805700e4000805b022e020408b81f122561e6c85e8bd1005502060ba832b0966472202dc04922561e9438c851d22561e6c85e805b03e2448c040405b8b5e00e489587990c3a180c04289f7225e016c24a885b0a52000404681c8810b44ac3d28719229202069408a02807300a4040800d0cba232418b91a1007207c43a44081805202040068085064e270c4184081805200344648081010b1f0401240818cba4a3c16881f11b0a4a044f9406fa50224da031c0810211010e25f806322561e6c3b38043010a02242a181f10c3e13cc047806e811313cc021912b0f3642f42f1852d16d613d44ca8743023a0432042c06300860214279808922561e6c301879920c61de424987e7061215ea044d12b0f4a1c648a48b9e810b010c895879b217a1d9c042808903e2448c0854089808a187a031c0630112023e042833102ea009c19a8e2309f20d52044c043011243044fc912b0f3642f43818063010a003401d800f01120cc40474089810a018c895800d0076003c3d2871922922ae2031c5d900870244895879b217a1d9c0428043073a15042f182c1023a249404b4043810a02240068091097e47940f882b306524e6c2d98093049e027c14680b5015e1634989874f00c6010a04fc0850b6609b422a40938b66003403080788113024c89580890f35024e04891e522561e6c8608703217a02143fa80150125026630d8018812f44ac3cd80850b66025c40687f4812f4304048409383fe280a048d12b0f36219c044c0850b662032042c135020a44ac3cc90630f361de4163835d010a022429686030b761eb42bd87e70a1213e40da81db0846199c24384e4811304d408282fd111a14fc09a81050422021430e8f4f0b3a186c7e789cb10ce48345314085a4ba44ac3cd86c71059020630587b680a30e8c0194045801a00ee32e832f019e1f049d084ff0076064c01282d1051609ec027403ba7421f0427f83bf0cba033c283825b065e05f41ae85a31e32036c02886bd0d1202045e38dd501d60284022803b1ea603bc6a3408184fa3f2a03ec081010a01f45df408598a20224550835d010a2d1c58182a918be028c5c181751cfe28e404e86388113314432e808900a6317c2dd835d010a02445a383350c1e43443f340918cba1744135827d110e149a042cbbf010a2efc5508b0318be2bbc5c18a19147102265c18c5f065e2c0c04b8b47010b247c17e865d01aa0d4414d8501271501fe2dd835f25961c4c38b85dd0ef219cc47e407d80fa01fc040c935136901fe6248c5f0c1a24242dd8085168d01f61ae8d1700fa0d7468b835e80fb317c38890630fce183462440798652451a03ac297047d005689190b303e2005200cc019012501c600c839e80d7006442a4061803216a202ac0191099014e00c925480a30064845404f80321932021c1770d6900fe85986f70dda08149bb4039804a00e400680190052045c2d7885480730094940802910ce180c310879b217a00e459b8a292432051454640398c0618843cd90bd0052)) (q (ReplayFast.packedGroup 6 0x2b4053882d00c500760ff806e8037183405c4019817e01b405d8a190111005e3218017004d001600b8005017e000c3218026800b006c06f801700320a7c0168005060a3ee42cb801d1f6900b6159801700320244005832b004601fa00dc0170032024400d807905660cac6738023866a05d418f401b8aba005c02d8019058e089411c807a8033005c006865d00d60cac01380190cba0ddc068801b0095006600680170cba009c05f8aef00f20cd4003860f0ea21f0400e400382ea005c19580030bea17dc2f7805480070084011832b002e000c65684eb0bf2066c18f832321220e4407b80f5223a005c256833500d6001427c80170032033406b80731e8d000e010802300d60cac00b800309ce33fc0cd802d0656321c84e83cc800700840118017065617e42478323212246342188121213a01f40cd80030ab1008e19580170a02139c65685f908560c8c643819a804307b400bc1750656066c00b803b004602c40558125229e139c2478036802f089c010807d001614b40ba80351ea2310401e8335006632b427584f9090e17e4481908d048a33e401782a9002d00ce01e833502ea00d41f58f510016108c04d8f0722fa454c26680df085e11b4019914f0be217d401b92f10b2500f601a800b02ea0cac18f85f909d6139c019842309f243ec06f40358cbe014c0ba832b006a09dc0cd403582ea0cac19185f9005a139a019c32b1ea213ac2738f0722fa499c23680350a7643ac282402d8656431a010c02d00460cac0ba80211b2a197c2818501033602ac072402d865600ec0ba80211ea2365406e802d08da13ac2fc848f09220c7c4d1803706da02c4091402d804200ec0ba83eb01ba0cac072803d099a00b42fc85f705760ae4190856704e613ac2888256804305d41958cad229e139c04d85f5072e16c401b89a304e2156200cc32b02ea17e419181ed212212b428085cd0496041a004c009021e0002004c65d0a4a04745e380090cba03dc043832f033221b40264009823a0cbc0cc8e95178e012c59884d502ca0cbc32e806b00120dac436912109c200ec0278cb31cce0de40058019008216bc05e92ad004204e47a3804701b2014401985a48083168c02040198a02002c266882d000e02540638018809f084402c85af0179012e01d865d065e0a841bb4033a06200cc8144047814a024c0fb80248083036c7b1400986f6013c07b827d001100a6416802880670fe4019403d864e04a2017c001001600bc03e80a509e622f405d402f805e00e605d84f3014900be0e180008053002c05480a5005202b4025805d09e601f405d85af00570004035800c80534e0c19c85df046d0066025865d0002002c02d85d1066a0064036802700de0aac11b401989e60092000c02f0016003401c807d019e00ac29a80010052010467b804709ea01d448482e3007a0cd419c861b003201c2023c0c312120b8c04b833501320322014c001008e13d404985d50f0a1ba485e80290149011e006803900fa033c00085af086602bc2ea805700d20b5403080748073002c5f781fb01c2033c2d9800b0b76175445087848003022c27a8000805f02cc27a8024805700ac2d780cd0b42037c2e489432096035427a802e8057037c5678423001603344768ec6802b0aac1548082802342f43818014801700e4050802b013e011c046800d09e602dc307801101460cec1af800b263a1c4c38a85b709f21c0c37e911f0b7e059410d84e909ce489421581070199011e015809f0c1e00440518077014205d427980b7004e236403e86e300164c7406f85b709f237d492f84e9192617c4032402b80ee023c0508011014613cc05b8047011a0ce400880a310ce4d840154077814201dc43380110146023419c818309e602da03bc175014213cc33c80b68003000403b407d800201f204ac001012901a600080688117000404540e1800228b2017c001005d037e00080e281b7000427e40d9800214ca06bc0010cad0356000899c81a700044df40cf8002265a066c0010f55032e00092648193000499340c580022d52061c001175903060008b2e817f000454140bb80022b9a05cc001181902de0008c20816b00045d040b3800224e2057c001129102b60008ad08153000455f40a780022aca052c00115e5028e0008bc48143000461f409f80022d2a04ec0011631025e0008b38812700045474091800229c2047c001154d02360008b86811300045b6408580022992041c001162102060008b7680f3000452c40758002260a038c00112e501be0008a0480db0004510406780022a5202fc00114a5016e00089cc80af00044ab404b80022792024c001141d010e00089f4807b00044b24025800228aa008c001141201140008a090002219c553803d00fa00945c3804306860d141a38001040a448c37b86730dda44c415587af125228fc3aa85d501064d4413385c30e9a03a400840438002219c553803d00fa08140128b8705561ecc51f403d8002003401c865d065e496461084f3187d00e60008a08804b00040128c5b064e2a9c433802b0072270c61084f713762bbc5a58639013a02fa01cc001141200040128c5b0cba01ac01385b48057000451f402780022364947807c804b000428381ed1415006e0549256802f00042dd8b4a800f03f4000c00d0002197400d8025000e29f400b84f52256) (q (ReplayFast.packedGroup 4 0x2c0098011000e007404a4013801e016c0378025005600fc2d7807c8023003c0088a191ac6024c03e84f3005616bc00c4011810a07dc088400d801e0024006400f8002002c0078011000a004c00b80bb011202fc1988339098a1ec400d87e6802f13cc008800500260294040809301920cc4069860d00610046008800f801e004c01b40118026004400b8023003e0ce49b0802480470cac159800b01a616ec30680232595007e04084f30111005e0098038802b13cc05d4013802a002c009802f03860aac03e903d03e2007a009c00b002a000c00b801d0122004c033401d8016286401440178092073402d4015800603140548015010a025421985d505aa01ba00ac1c300fa000c0548081002a005c3c280950ba9005e3b390bd102100560e1807d000600740544003802e000a008c0110016005400180170016009c48484f30181009e0018017006d00560078909012d0046008800f005a025a008c027002a00cc0658011006a00ec03c910d008500ee00a80cb005a00d60488237001500460658033004e00d404e8011006f13cc05a40118c1e00443d887e7001500d60658033004e00d42798183018100d601a811d05de05943804035a16642f4389919880670314041802d9212002a013c0270152000c00b8038804b0094279806c804f) (ReplayFast.packedGroup 1 0x878005000e017c0148005014a00540018000800f00bc002c001000a01140074005801e001c0108003000a002c004802503ee16ec0884007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32291 : (runProg 6 (evenMask 217) (s32291,get4 s32291 0) p32291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4150 u84 84) u106 106),(R (R Z7752 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z880,(R Z5110 u84 84),Z880,Z880⟩,⟨Z1833,(R Z5712 u106 106),Z1833,Z1833⟩,⟨Z3018,(R Z7058 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z166 u12 12),Z4342,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1121,(R Z5264 u117 117),Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z6206,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3355,(R Z7227 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z395 1),(R Z4614 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u76 Z1430 76),(R (R Z5404 u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u109 Z2429 109),(R (R Z6788 u80 80) u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3589,(R (R Z7440 u24 24) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5573 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,(R Z6899 u52 52),Z2656,Z2656⟩,⟨Z3823,(R Z7593 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4191 u90 90),(R Z7790 u104 104),(R u65 Z23 65)⟩,⟨Z922,(R Z5146 u84 84),Z922,Z922⟩,⟨(R Z1870 u104 104),(R Z5748 u117 117),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7100,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z268,Z4400,Z268,Z268⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5301,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2160 u58 58),(R (R Z6514 u24 24) u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,Z7266,Z3413,Z3413⟩⟩,⟨⟨Z459,(R Z4695 u117 117),Z459,Z459⟩,⟨(R Z1497 u125 125),Z5448,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6833 u24 24),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3635,(R (R Z7472 u52 52) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z705,(R (R Z5017 u106 106) u117 117),Z705,Z705⟩,⟨Z1714,Z5606,Z1714,Z1714⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6934 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3862,(R Z7636 u24 24),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),(R Z7826 u104 104),(R u1 Z39 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5193 u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1939 46),(R Z5796 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3200 126),Z7145,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5340 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z6721 u28 28),Z2250,Z2250⟩,⟨Z3472,(R Z7290 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z531,(R Z4928 u107 107),Z531,Z531⟩,⟨Z1564,(R Z5490 u117 117),Z1564,Z1564⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6856,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R (R Z7517 u24 24) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z751 71),(R Z5061 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u106 106),(R Z5643 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2832 56),(R (R Z6987 u24 24) u104 104),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3947,(R Z7701 u24 24),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4291 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5228,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5864 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,(R Z7168 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),Z4547,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R Z5366 u90 90),Z1376,Z1376⟩,⟨(R u109 Z2336 109),(R Z6746 u52 52),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3521,(R Z7381 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4960,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6882,Z2632,Z2632⟩,⟨Z3762,Z7561,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5083 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5673 u107 107),Z1794,Z1794⟩,⟨(R u57 Z2945 57),(R Z7027 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4094,(R Z7727 u24 24),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4162 u84 84),(R (R Z7760 u28 28) u104 104),(R u1 Z9 1)⟩,⟨Z887,(R Z5120 u84 84),Z887,Z887⟩,⟨Z1848,(R Z5719 u107 107),Z1848,Z1848⟩,⟨(R u57 Z3022 57),(R Z7066 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4353 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R Z5271 u106 106),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R (R Z7243 u24 24) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),Z4655,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R (R Z5413 u90 90) u117 117),Z1458,Z1458⟩,⟨(R u46 Z2455 46),(R Z6807 u24 24),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3596,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u46 Z661 46),Z4996,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1689 65),Z5587,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z6906 u24 24),Z2660,Z2660⟩,⟨Z3829,Z7602,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4197,Z7802,(R u65 Z27 65)⟩,⟨Z938,(R (R (R Z5153 u84 84) u106 106) u117 117),Z938,Z938⟩,⟨(R Z1897 u45 45),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3104,Z7111,Z3104,Z3104⟩⟩,⟨⟨Z284,(R Z4408 u117 117),Z284,Z284⟩,⟨(R u57 Z1239 57),(R Z5315 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z6562 u28 28) u52 52),Z2204,Z2204⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z467 76),(R Z4713 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1535 126),Z5457,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R Z6838 u24 24),Z2507,Z2507⟩,⟨Z3645,(R (R (R Z7481 u52 52) u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),(R Z5027 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5612 u106 106),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6940 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,(R Z7668 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4247,(R Z7830 u52 52),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5198 u90 90) u106 106),Z1044,Z1044⟩,⟨Z1960,(R Z5805 u107 107),Z1960,Z1960⟩,⟨(R u126 Z3206 126),Z7152,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4478 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1355,(R Z5345 u90 90),Z1355,Z1355⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,⟨Z3498,(R (R Z7297 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),Z4935,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1571 63),Z5501,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2589,Z6862,Z2589,Z2589⟩,⟨Z3713,(R Z7522 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z781 u12 12),(R Z5067 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1764 u106 106),(R Z5654 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6992 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4055,(R Z7708 u24 24),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5238 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5998,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R Z7183 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4566 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1381,Z1381⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6756,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3528,(R (R Z7406 u80 80) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z621 u45 45),Z4968,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1634,Z5537,Z1634,Z1634⟩,⟨Z2640,Z6887,Z2640,Z2640⟩,⟨Z3778,(R Z7579 u24 24),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z5678 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2951 121),Z7031,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4106 u117 117),(R (R Z7732 u24 24) u52 52),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4171 u84 84),(R (R Z7764 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5128 u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,Z5733,Z1858,Z1858⟩,⟨(R u57 Z3032 57),(R Z7076 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5278 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6410 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3380,(R Z7248 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5429,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2461,(R Z6816 u52 52),Z2461,Z2461⟩,⟨Z3614,(R Z7461 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z683,Z5005,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5594 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,(R Z6915 u52 52),Z2664,Z2664⟩,⟨Z3835,Z7615,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4214 u106 106),(R Z7811 u104 104),(R u65 Z31 65)⟩,⟨Z958,(R Z5172 u84 84),Z958,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5770 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3114,(R Z7121 u24 24),Z3114,Z3114⟩⟩,⟨⟨Z290,(R Z4430 u106 106),Z290,Z290⟩,⟨(R u57 Z1248 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z6622 u52 52),Z2212,Z2212⟩,⟨Z3441,(R Z7278 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z506,(R Z4910 u84 84),Z506,Z506⟩,⟨(R u126 Z1546 126),(R (R Z5464 u106 106) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),(R Z6842 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,(R Z7485 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,(R Z5619 u107 107),Z1738,Z1738⟩,⟨(R u126 Z2816 126),(R Z6957 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3882,(R (R Z7690 u24 24) u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u90 90),(R Z7843 u104 104),(R u65 Z63 65)⟩,⟨(R Z1070 u87 87),(R (R Z5204 u90 90) u117 117),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5838,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7156 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4490,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5350 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2268 u12 12),(R Z6737 u24 24),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4942 u90 90) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1585,Z5514,Z1585,Z1585⟩,⟨Z2605,(R Z6867 u52 52),Z2605,Z2605⟩,⟨Z3725,Z7532,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5074 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5659 u117 117),Z1770,Z1770⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6999 u28 28) u52 52),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4063,(R (R Z7713 u24 24) u104 104),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R (R Z7197 u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R Z4582 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6761,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3563,(R (R Z7418 u80 80) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z631,(R Z4975 u117 117),Z631,Z631⟩,⟨Z1650,(R Z5544 u106 106),Z1650,Z1650⟩,⟨Z2645,(R Z6891 u28 28),Z2645,Z2645⟩,⟨Z3786,(R Z7584 u24 24),Z3786,Z3786⟩⟩,⟨⟨Z864,(R Z5096 u84 84),Z864,Z864⟩,⟨Z1819,(R Z5694 u117 117),Z1819,Z1819⟩,⟨(R u121 Z2956 121),(R Z7038 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4115,(R (R Z7739 u28 28) u52 52),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u84 84) u117 117),Z7769,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5138 u84 84) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),(R Z5739 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z3048 121),Z7088,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4384 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5293,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2147 46),(R Z6498 u24 24),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3386,(R (R Z7255 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R Z4679 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z5441,Z1481,Z1481⟩,⟨(R u46 Z2469 46),(R (R Z6829 u24 24) u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3619,(R (R Z7466 u52 52) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5012 u106 106) u107 107),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),Z5601,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,Z6923,Z2700,Z2700⟩,⟨Z3858,(R Z7626 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4229,(R Z7821 u52 52),Z35⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5181 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1928,(R Z5777 u106 106),Z1928,Z1928⟩,⟨Z3119,(R Z7130 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z294,Z4442,Z294,Z294⟩,⟨(R u121 Z1279 121),(R (R Z5330 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,(R (R Z6682 u52 52) u104 104),Z2244,Z2244⟩,⟨Z3449,(R Z7286 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z517 u12 12),(R Z4919 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u63 Z1557 63),(R Z5471 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R (R Z7512 u24 24) u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,(R Z5634 u117 117),Z1750,Z1750⟩,⟨(R u56 Z2826 56),(R (R Z6982 u24 24) u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3899,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4278 u90 90) u107 107),(R Z7847 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5220,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1981 7),Z5845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3302 126),(R Z7164 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4528,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R Z5357 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2288 76),Z6741,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3512,(R (R Z7357 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4954,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5522 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2611,(R (R Z6876 u52 52) u104 104),Z2611,Z2611⟩,⟨Z3730,(R Z7550 u52 52),Z3730,Z3730⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1789,(R Z5666 u106 106),Z1789,Z1789⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z7017 u104 104),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨Z4074,(R (R Z7718 u24 24) u104 104),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z160,Z4322,Z160,Z160⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨Z2035,(R Z6126 u24 24),Z2035,Z2035⟩,⟨Z3341,(R Z7213 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R Z4595 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1392,Z1392⟩,⟨Z2401,(R (R Z6782 u24 24) u80 80),Z2401,Z2401⟩,⟨Z3570,(R (R Z7435 u24 24) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u109 Z644 109),(R Z4982 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1657 u80 80),(R Z5552 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2649,Z6895,Z2649,Z2649⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z876,(R Z5104 u84 84),Z876,Z876⟩,⟨Z1825,(R Z5703 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2963 121),Z7050,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4134 u84 84),(R Z7747 u28 28),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4151 u84 84) u106 106),(R Z7753 u28 28),(R u1 Z5 1)⟩,⟨Z881,(R (R Z5111 u84 84) u117 117),Z881,Z881⟩,⟨Z1836,(R (R Z5713 u106 106) u117 117),Z1836,Z1836⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7059,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z178 76),Z4345,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1123,Z5266,Z1123,Z1123⟩,⟨(R u56 Z2049 56),Z6266,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3357,(R Z7239 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z396 1),Z4650,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),(R Z5406 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2431 109),(R Z6789 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3591,(R (R (R Z7442 u24 24) u52 52) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u46 Z656 46),Z4989,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1672 1),Z5575,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6900,Z2657,Z2657⟩,⟨Z3826,(R Z7594 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4192 u90 90),(R Z7792 u52 52),(R u65 Z24 65)⟩,⟨Z924,(R (R (R Z5148 u84 84) u106 106) u107 107),Z924,Z924⟩,⟨Z1871,(R (R Z5754 u106 106) u107 107),Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7102 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z269,Z4402,Z269,Z269⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5303 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2194,(R Z6518 u24 24),Z2194,Z2194⟩,⟨Z3415,(R Z7267 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z461 u12 12),Z4702,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5450 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6834 u24 24) u104 104),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3641,(R Z7473 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z707 7),(R Z5019 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5608 u106 106) u107 107),Z1723,Z1723⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6935 u24 24) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3863,(R Z7639 u24 24),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),Z7827,(R u1 Z40 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5195 u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1942 46),(R (R Z5798 u107 107) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3201 126),(R Z7147 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4470,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5341 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,Z6723,Z2253,Z2253⟩,⟨Z3475,(R Z7292 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R Z545 u107 107),Z4930,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1566 63),Z5492,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,(R Z7518 u24 24),Z3707,Z3707⟩⟩,⟨⟨Z774,(R Z5062 u84 84),Z774,Z774⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6988 u24 24),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3967,(R (R Z7703 u24 24) u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z87,(R Z4294 u90 90),Z87,Z87⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5231 u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5958,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7170 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4554 u106 106) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5367 u90 90),Z1377,Z1377⟩,⟨(R u109 Z2339 109),Z6747,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3522,(R Z7393 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4962 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5532 u106 106),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6884,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R Z7566 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z5674 u107 107),Z1797,Z1797⟩,⟨(R u57 Z2946 57),(R Z7028 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4100,(R (R Z7728 u24 24) u52 52),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4165 u84 84),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u1 Z12 1)⟩,⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨Z1852,(R (R Z5721 u107 107) u117 117),Z1852,Z1852⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7070 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z194,(R Z4354 u117 117),Z194,Z194⟩,⟨Z1127,(R Z5272 u106 106),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z6358 u24 24),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R Z7244 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R Z4658 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5419,Z1461,Z1461⟩,⟨(R u46 Z2456 46),(R Z6808 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3610,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z663,(R Z4998 u117 117),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5588 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6909,Z2661,Z2661⟩,⟨Z3830,(R Z7607 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4199,(R Z7806 u52 52),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5155 u84 84) u106 106),Z940,Z940⟩,⟨(R u109 Z1899 109),(R (R Z5759 u106 106) u107 107),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z3105,(R Z7113 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z287,Z4414,Z287,Z287⟩,⟨(R u57 Z1242 57),(R (R Z5317 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6574,Z2207,Z2207⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z477 76),(R Z4715 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1536 126),Z5458,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R Z6839 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z7482 u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5613 u106 106) u117 117),Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6941 u80 80) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3875,(R Z7671 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R Z7832 u52 52),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5199 u90 90) u107 107),Z1046,Z1046⟩,⟨Z1969,(R (R Z5807 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u126 Z3208 126),(R Z7153 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4479 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5346 u90 90),Z1358,Z1358⟩,⟨(R Z2264 u12 12),(R Z6733 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3500,(R Z7298 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z580 76),(R Z4939 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1574,(R Z5504 u117 117),Z1574,Z1574⟩,⟨Z2596,(R Z6864 u104 104),Z2596,Z2596⟩,⟨Z3716,(R Z7524 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5069 u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6994 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4056,(R (R Z7710 u24 24) u52 52),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5240,Z1104,Z1104⟩,⟨(R u71 Z2016 71),Z6002,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,(R Z7186 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z336 7),(R Z4570 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,(R (R Z5375 u90 90) u106 106),Z1384,Z1384⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6757,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3530,(R (R Z7409 u52 52) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z625 u45 45),(R Z4969 u106 106),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1637,(R Z5538 u117 117),Z1637,Z1637⟩,⟨Z2642,Z6888,Z2642,Z2642⟩,⟨Z3780,(R Z7580 u24 24),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5092 u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z5687,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2952 121),(R Z7032 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4107 u117 117),(R Z7734 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4172 u84 84),(R Z7765 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z5129 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,(R Z5734 u117 117),Z1859,Z1859⟩,⟨(R u57 Z3033 57),(R (R Z7077 u80 80) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4371,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2141 46),Z6422,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3382,(R Z7250 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),Z4668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5433 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,(R Z6819 u28 28),Z2463,Z2463⟩,⟨Z3615,(R (R Z7463 u80 80) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z684,Z5006,Z684,Z684⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6919,Z2665,Z2665⟩,⟨Z3837,(R Z7616 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4215 u106 106),Z7812,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5174 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1924,(R Z5772 u106 106),Z1924,Z1924⟩,⟨Z3115,(R (R Z7123 u24 24) u104 104),Z3115,Z3115⟩⟩,⟨⟨Z291,(R Z4431 u106 106),Z291,Z291⟩,⟨(R u121 Z1274 121),(R Z5325 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R Z6634 u104 104),Z2213,Z2213⟩,⟨Z3443,(R Z7283 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z512,(R (R Z4911 u84 84) u106 106),Z512,Z512⟩,⟨(R Z1547 u90 90),(R Z5466 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2518 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R Z7486 u52 52) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R Z5043 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R (R Z5621 u107 107) u117 117),Z1739,Z1739⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,(R (R Z7691 u24 24) u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4263 u90 90),(R (R Z7844 u52 52) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5206 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1975 u110 110),(R Z5839 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7157,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4494,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5352 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R Z6738 u28 28),Z2285,Z2285⟩,⟨Z3506,(R (R Z7343 u24 24) u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z587 76),(R Z4945 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1591,(R Z5517 u117 117),Z1591,Z1591⟩,⟨Z2607,Z6871,Z2607,Z2607⟩,⟨Z3726,(R Z7544 u52 52),Z3726,Z3726⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5075 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7011 u104 104),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4064,(R Z7714 u24 24),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5248 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6058 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,(R (R Z7200 u52 52) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R Z4583 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R (R Z5380 u90 90) u106 106),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6768 u24 24),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3564,(R Z7420 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u109 Z632 109),Z4977,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1653 u80 80),(R Z5545 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2646,Z6892,Z2646,Z2646⟩,⟨Z3787,(R (R Z7586 u24 24) u52 52),Z3787,Z3787⟩⟩,⟨⟨Z868,(R (R Z5098 u84 84) u117 117),Z868,Z868⟩,⟨Z1820,Z5696,Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R Z7042 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4116,(R Z7741 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4181 u84 84),(R Z7777 u104 104),(R u65 Z20 65)⟩,⟨Z917,(R Z5141 u84 84),Z917,Z917⟩,⟨(R Z1867 u104 104),Z5741,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z3059 121),(R Z7090 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5294 u117 117),Z1222,Z1222⟩,⟨(R u46 Z2149 46),(R Z6502 u24 24),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3388,Z7258,Z3388,Z3388⟩⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨Z1487,(R Z5444 u106 106),Z1487,Z1487⟩,⟨Z2472,(R Z6830 u24 24),Z2472,Z2472⟩,⟨Z3620,(R Z7467 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5014 u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1706,Z5602,Z1706,Z1706⟩,⟨Z2706,Z6925,Z2706,Z2706⟩,⟨Z3859,Z7627,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R Z7823 u104 104),(R u1 Z36 1)⟩,⟨(R Z969 u87 87),(R (R Z5183 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1931,(R (R Z5779 u106 106) u117 117),Z1931,Z1931⟩,⟨Z3120,(R (R Z7132 u28 28) u104 104),Z3120,Z3120⟩⟩,⟨⟨Z295,Z4450,Z295,Z295⟩,⟨(R u121 Z1280 121),(R Z5333 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R Z6694 u52 52),Z2245,Z2245⟩,⟨Z3469,Z7287,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),Z4925,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5475 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7513 u24 24),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,Z5636,Z1754,Z1754⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6983 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3915,(R (R Z7696 u24 24) u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4286 u90 90),(R Z7849 u52 52),(R u65 Z68 65)⟩,⟨Z1076,Z5222,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5848 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),(R (R Z7165 u52 52) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4535,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R (R Z5359 u90 90) u117 117),Z1373,Z1373⟩,⟨(R (R Z2289 u106 106) u107 107),Z6742,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3515,(R (R Z7360 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4955,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5523 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2612,Z6878,Z2612,Z2612⟩,⟨Z3732,(R Z7555 u52 52),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,(R Z5667 u106 106),Z1790,Z1790⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z7018,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4080,(R (R Z7723 u24 24) u104 104),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4330 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1115,(R Z5258 u106 106),Z1115,Z1115⟩,⟨(R u56 Z2036 56),Z6138,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3351,(R Z7216 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z387,(R Z4598 u107 107),Z387,Z387⟩,⟨Z1393,(R Z5397 u90 90),Z1393,Z1393⟩,⟨Z2406,(R (R Z6783 u28 28) u80 80),Z2406,Z2406⟩,⟨Z3572,(R (R Z7436 u24 24) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z646,Z4984,Z646,Z646⟩,⟨(R Z1658 u80 80),Z5566,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2651,(R Z6896 u104 104),Z2651,Z2651⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z877,(R (R Z5105 u84 84) u106 106),Z877,Z877⟩,⟨Z1827,(R (R Z5708 u106 106) u107 107),Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7051 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4136 u84 84),(R (R Z7749 u28 28) u104 104),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4152 u84 84) u106 106),(R (R Z7757 u28 28) u52 52),(R u1 Z6 1)⟩,⟨Z882,(R Z5113 u84 84),Z882,Z882⟩,⟨Z1846,(R Z5715 u106 106),Z1846,Z1846⟩,⟨(R u57 Z3020 57),Z7061,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z182 76),Z4346,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1124,(R (R Z5268 u106 106) u107 107),Z1124,Z1124⟩,⟨Z2052,(R (R Z6306 u24 24) u80 80),Z2052,Z2052⟩,⟨Z3359,(R Z7240 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),Z4652,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6795 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,(R (R Z7443 u24 24) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z657,(R Z4992 u106 106),Z657,Z657⟩,⟨(R u1 Z1674 1),Z5579,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2658,Z6901,Z2658,Z2658⟩,⟨Z3827,(R (R Z7595 u28 28) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4195,Z7799,(R u65 Z25 65)⟩,⟨Z926,(R (R Z5150 u84 84) u106 106),Z926,Z926⟩,⟨(R Z1893 u45 45),(R (R Z5755 u106 106) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7104,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z270,Z4403,Z270,Z270⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5305,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2196,(R (R Z6526 u24 24) u52 52),Z2196,Z2196⟩,⟨Z3422,(R Z7270 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z462 u12 12),Z4703,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1499 u125 125),Z5452,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6835 u24 24),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3642,(R (R Z7479 u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5610 u106 106),Z1724,Z1724⟩,⟨Z2735,(R Z6937 u80 80),Z2735,Z2735⟩,⟨Z3864,(R (R Z7641 u24 24) u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4245,(R Z7828 u52 52),(R u1 Z41 1)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨Z1956,(R Z5800 u107 107),Z1956,Z1956⟩,⟨(R u126 Z3203 126),(R Z7150 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4474 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5342 u90 90) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6724,Z2254,Z2254⟩,⟨Z3489,(R Z7294 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z574 76),Z4932,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1568 63),(R Z5495 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6859,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,(R (R Z7520 u24 24) u52 52),Z3708,Z3708⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5063 u84 84) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1762 u106 106),(R Z5648 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6990 u24 24) u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨(R Z4051 u84 84),(R Z7705 u24 24),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4295 u90 90),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),Z5233,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5986 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z7172 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4562 u106 106),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1378,(R (R Z5369 u90 90) u117 117),Z1378,Z1378⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6753 u24 24),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3524,(R (R Z7400 u24 24) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5535,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6885,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5086 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),(R Z5675 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7029 u52 52) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4102,(R Z7729 u24 24),Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4166 u84 84),(R (R Z7762 u28 28) u104 104),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5123 u84 84) u117 117),Z909,Z909⟩,⟨Z1853,(R Z5723 u107 107),Z1853,Z1853⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7073 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R (R Z5273 u106 106) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R Z6394 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,(R (R Z7246 u24 24) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5421 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z6811,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3611,(R Z7454 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u46 Z665 46),Z5000,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1694 65),(R Z5589 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6911,Z2662,Z2662⟩,⟨Z3832,(R Z7613 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R Z7808 u104 104),(R u65 Z29 65)⟩,⟨Z941,(R (R Z5158 u84 84) u107 107),Z941,Z941⟩,⟨(R u109 Z1902 109),(R Z5768 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3106,(R Z7119 u24 24),Z3106,Z3106⟩⟩,⟨⟨Z288,Z4415,Z288,Z288⟩,⟨(R u57 Z1244 57),(R Z5320 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,Z6602,Z2209,Z2209⟩,⟨Z3428,(R Z7276 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4716 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R Z5460 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z6840 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7483 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5615 u106 106),Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6943 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3880,(R (R Z7688 u24 24) u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4254 u90 90),(R (R Z7835 u52 52) u104 104),(R u1 Z45 1)⟩,⟨Z1049,(R Z5201 u90 90),Z1049,Z1049⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5809 u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7154,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4480 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,(R Z5347 u90 90),Z1361,Z1361⟩,⟨(R Z2266 u12 12),Z6734,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3501,(R Z7300 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z581 76),(R Z4940 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1580,Z5510,Z1580,Z1580⟩,⟨Z2598,Z6865,Z2598,Z2598⟩,⟨Z3718,(R (R Z7526 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R Z784 u12 12),(R Z5071 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1767,Z5657,Z1767,Z1767⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6996 u28 28) u104 104),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4059 u90 90),(R Z7711 u24 24),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5241,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6014,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R (R Z7191 u24 24) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R Z4571 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R (R Z5376 u90 90) u106 106),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6759 u104 104),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3531,(R (R Z7413 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z628,(R Z4970 u107 107),Z628,Z628⟩,⟨Z1641,Z5540,Z1641,Z1641⟩,⟨Z2643,Z6889,Z2643,Z2643⟩,⟨Z3783,(R Z7581 u24 24),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5093 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R Z5689 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2953 121),(R Z7034 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4108 u117 117),(R Z7737 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4174 u84 84) u117 117),(R (R Z7766 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1860,Z5736,Z1860,Z1860⟩,⟨(R u57 Z3034 57),(R Z7081 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4374,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5283 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2143 46),(R Z6450 u24 24),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3384,(R (R Z7252 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z5436,Z1475,Z1475⟩,⟨(R u46 Z2465 46),Z6821,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3616,(R Z7464 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z686,(R Z5008 u117 117),Z686,Z686⟩,⟨(R u65 Z1701 65),(R Z5598 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z6920,Z2694,Z2694⟩,⟨Z3840,(R Z7623 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4216 u106 106),(R Z7813 u52 52),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5176 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1925,(R Z5774 u106 106),Z1925,Z1925⟩,⟨Z3117,(R (R Z7126 u24 24) u52 52),Z3117,Z3117⟩⟩,⟨⟨Z292,(R Z4434 u107 107),Z292,Z292⟩,⟨(R u121 Z1276 121),(R Z5327 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6646 u52 52),Z2242,Z2242⟩,⟨Z3445,(R Z7284 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z514 u12 12),(R Z4914 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,(R Z5467 u106 106),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7490 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),Z5045,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5632,Z1741,Z1741⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6966 u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3884,(R (R (R Z7692 u24 24) u28 28) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4266 u90 90),(R Z7845 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5216,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5841,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7158 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4498 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,(R (R Z5353 u90 90) u106 106),Z1369,Z1369⟩,⟨(R u76 Z2286 76),Z6739,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3509,(R Z7346 u24 24),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4948 u90 90) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1600 u87 87),Z5519,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2608,(R Z6874 u104 104),Z2608,Z2608⟩,⟨Z3727,(R Z7547 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5076 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z5663 u106 106) u107 107),Z1787,Z1787⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7014 u52 52),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4068,(R (R Z7716 u24 24) u52 52),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4315,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5249 u107 107),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z6074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),(R Z4584 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R (R Z5383 u90 90) u107 107),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6772,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3566,(R (R Z7423 u24 24) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u109 Z635 109),Z4980,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1655 u80 80),(R (R Z5547 u106 106) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,Z6893,Z2647,Z2647⟩,⟨Z3789,(R Z7587 u24 24),Z3789,Z3789⟩⟩,⟨⟨Z873,(R Z5100 u84 84),Z873,Z873⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z7046,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z7743 u28 28) u104 104),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u84 84),(R Z7780 u52 52),(R u65 Z21 65)⟩,⟨Z919,(R Z5142 u84 84),Z919,Z919⟩,⟨Z1868,(R Z5743 u117 117),Z1868,Z1868⟩,⟨Z3071,(R Z7093 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R (R Z1229 u84 84) u87 87),Z5296,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2151,(R Z6506 u24 24),Z2151,Z2151⟩,⟨Z3390,(R Z7260 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z5445 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2479 u64 64),(R Z6831 u24 24),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3632,(R (R Z7469 u80 80) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z703 u110 110),(R Z5015 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R (R Z2714 u84 84) u120 120),Z6926,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3860,(R (R Z7633 u24 24) u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4234,(R Z7824 u104 104),(R u1 Z37 1)⟩,⟨Z973,(R Z5185 u84 84),Z973,Z973⟩,⟨(R u46 Z1935 46),(R Z5781 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3121,(R (R Z7135 u28 28) u52 52),Z3121,Z3121⟩⟩,⟨⟨Z296,(R Z4454 u117 117),Z296,Z296⟩,⟨(R Z1282 u90 90),(R (R Z5336 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2247,Z6713,Z2247,Z2247⟩,⟨Z3470,(R Z7288 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R u63 Z1562 63),(R Z5479 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2548 121),Z6853,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7514 u24 24),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R Z5058 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R Z5639 u117 117),Z1757,Z1757⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6984 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3931,(R Z7698 u24 24),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4288 u90 90),(R Z7851 u52 52),(R u65 Z69 65)⟩,⟨Z1082,Z5223,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),(R Z7166 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,(R Z5361 u90 90),Z1374,Z1374⟩,⟨(R u109 Z2332 109),(R Z6743 u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3517,Z7370,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4956 u106 106),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨Z2613,(R Z6879 u52 52),Z2613,Z2613⟩,⟨Z3756,(R Z7557 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5081 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z5668 u106 106) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R Z7020 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4082 u106 106),(R (R (R Z7725 u24 24) u52 52) u104 104),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4332 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1118,Z5261,Z1118,Z1118⟩,⟨(R u56 Z2042 56),Z6142,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3352,(R Z7217 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),(R (R Z5399 u90 90) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2407 63),(R Z6785 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,(R (R Z7437 u24 24) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨Z1659,(R Z5568 u117 117),Z1659,Z1659⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z878,(R (R Z5106 u84 84) u107 107),Z878,Z878⟩,⟨Z1829,(R Z5710 u106 106),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7055,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4142 u84 84),(R Z7750 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4154 u84 84) u107 107),(R (R Z7759 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z885,(R (R Z5117 u84 84) u106 106),Z885,Z885⟩,⟨Z1847,(R Z5718 u107 107),Z1847,Z1847⟩,⟨(R u57 Z3021 57),(R Z7063 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z185 76),Z4350,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1125,(R Z5270 u106 106),Z1125,Z1125⟩,⟨Z2083,(R Z6322 u80 80),Z2083,Z2083⟩,⟨Z3372,(R Z7241 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),Z4654,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,(R Z5410 u90 90),Z1447,Z1447⟩,⟨Z2454,(R Z6804 u52 52),Z2454,Z2454⟩,⟨Z3594,(R (R Z7446 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u46 Z659 46),(R Z4993 u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1675 1),(R Z5582 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2659,(R Z6902 u80 80),Z2659,Z2659⟩,⟨Z3828,(R Z7596 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4196,(R Z7801 u52 52),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5151 u84 84) u106 106),Z935,Z935⟩,⟨Z1894,(R (R Z5756 u106 106) u107 107),Z1894,Z1894⟩,⟨Z3102,(R Z7107 u24 24),Z3102,Z3102⟩⟩,⟨⟨Z271,(R Z4407 u117 117),Z271,Z271⟩,⟨Z1235,(R Z5308 u117 117),Z1235,Z1235⟩,⟨Z2198,(R Z6530 u24 24),Z2198,Z2198⟩,⟨Z3424,(R Z7273 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z464 u12 12),Z4704,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1530 126),(R Z5454 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R Z6837 u24 24) u52 52),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3644,(R (R Z7480 u80 80) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5025 u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R Z5611 u106 106),Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6939 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,(R (R Z7650 u28 28) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,Z7829,(R u1 Z42 1)⟩,⟨Z1032,(R Z5197 u90 90),Z1032,Z1032⟩,⟨Z1957,(R (R Z5803 u107 107) u117 117),Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z7151,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4477 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R (R Z5343 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2256,(R Z6726 u104 104),Z2256,Z2256⟩,⟨Z3495,(R Z7295 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z575 76),(R Z4933 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1569 63),Z5497,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6861 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3712,(R Z7521 u24 24),Z3712,Z3712⟩⟩,⟨⟨(R Z780 u12 12),(R Z5066 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1763 u106 106),(R Z5653 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2836 63),(R Z6991 u24 24),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4052 u84 84),(R (R Z7707 u24 24) u104 104),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4297 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5237 u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7173 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4564 u106 106),Z334,Z334⟩,⟨Z1379,(R Z5371 u90 90),Z1379,Z1379⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6754 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3527,(R Z7404 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨Z1633,Z5536,Z1633,Z1633⟩,⟨(R Z2638 u52 52),(R Z6886 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,(R (R Z7578 u24 24) u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z5088 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5676 u107 107) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2949 121),(R Z7030 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4103,(R (R Z7730 u24 24) u52 52),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4170 u84 84),(R Z7763 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5125 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,Z5732,Z1854,Z1854⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7075 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5275 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6406 u24 24),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3378,(R Z7247 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R Z4660 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5424,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3613,(R (R Z7456 u80 80) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u46 Z670 46),(R Z5002 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1695 65),Z5592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,(R Z6912 u104 104),Z2663,Z2663⟩,⟨Z3833,Z7614,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R (R Z7810 u52 52) u104 104),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5159 u84 84) u107 107),Z943,Z943⟩,⟨(R u109 Z1908 109),(R Z5769 u106 106),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z3107,(R Z7120 u24 24),Z3107,Z3107⟩⟩,⟨⟨Z289,Z4422,Z289,Z289⟩,⟨(R u57 Z1245 57),(R Z5321 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R Z6610 u104 104),Z2210,Z2210⟩,⟨Z3430,Z7277,Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4908 u84 84),Z493,Z493⟩,⟨(R u126 Z1542 126),Z5462,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),(R Z6841 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R (R Z7484 u52 52) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,(R Z5618 u107 107),Z1736,Z1736⟩,⟨(R u126 Z2815 126),(R Z6954 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R (R Z7689 u24 24) u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4255 u90 90),(R Z7838 u52 52),(R u65 Z62 65)⟩,⟨Z1054,(R Z5202 u90 90),Z1054,Z1054⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5812 u107 107) u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 Z3231 63),Z7155,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4486,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5348 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),Z6735,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3503,(R (R Z7302 u80 80) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z582 76),(R Z4941 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1582,(R Z5511 u106 106),Z1582,Z1582⟩,⟨Z2602,Z6866,Z2602,Z2602⟩,⟨Z3722,(R (R Z7529 u28 28) u52 52),Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R Z5073 u84 84) u90 90),Z811,Z811⟩,⟨Z1768,Z5658,Z1768,Z1768⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6997 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4060 u90 90),(R Z7712 u24 24),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5243 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z6022 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,(R Z7195 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4575 u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1387,(R (R Z5377 u90 90) u106 106),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6760,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3534,(R Z7416 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u109 Z629 109),Z4972,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1643,(R (R Z5542 u106 106) u107 107),Z1643,Z1643⟩,⟨Z2644,(R Z6890 u24 24),Z2644,Z2644⟩,⟨Z3784,(R (R Z7583 u24 24) u104 104),Z3784,Z3784⟩⟩,⟨⟨Z859,(R Z5095 u84 84),Z859,Z859⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4114,(R Z7738 u28 28),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4175 u84 84) u117 117),(R (R Z7768 u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z5136 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R u121 Z3046 121),(R Z7084 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4382 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5292,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R Z6494 u24 24) u28 28),Z2145,Z2145⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),Z4675,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5439 u117 117),Z1476,Z1476⟩,⟨(R u46 Z2467 46),Z6822,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3617,(R Z7465 u80 80),Z3617,Z3617⟩⟩,⟨⟨Z695,Z5010,Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z5599 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R Z6922 u28 28),Z2695,Z2695⟩,⟨Z3854,(R (R Z7625 u52 52) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4220 u107 107),(R Z7815 u52 52),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z5179 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z1926 46),(R (R Z5775 u106 106) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3118,(R Z7127 u24 24),Z3118,Z3118⟩⟩,⟨⟨Z293,(R Z4435 u107 107),Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z5328 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z6666 u52 52),Z2243,Z2243⟩,⟨Z3446,(R (R Z7285 u52 52) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4917 u84 84) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,(R (R Z5469 u106 106) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z742 71),(R Z5047 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5633,Z1744,Z1744⟩,⟨Z2825,(R Z6971 u24 24),Z2825,Z2825⟩,⟨Z3886,(R (R Z7693 u24 24) u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u90 90) u106 106),(R (R Z7846 u52 52) u104 104),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R Z5218 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R Z5843 u117 117),Z1977,Z1977⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7163 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4506,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1370,(R (R Z5354 u90 90) u107 107),Z1370,Z1370⟩,⟨(R u76 Z2287 76),Z6740,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3510,(R Z7355 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z592 76),(R Z4950 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5521,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2610,(R Z6875 u104 104),Z2610,Z2610⟩,⟨Z3729,Z7548,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5077 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7015,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨Z4071,(R Z7717 u24 24),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z141,Z4316,Z141,Z141⟩,⟨Z1112,(R Z5254 u117 117),Z1112,Z1112⟩,⟨(R Z2024 u104 104),Z6086,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3339,(R Z7204 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z363 71),(R Z4594 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,(R (R Z5384 u90 90) u107 107),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6773,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3568,(R Z7427 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u109 Z641 109),(R Z4981 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1656 u80 80),(R Z5549 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2648,Z6894,Z2648,Z2648⟩,⟨Z3801,(R Z7588 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z875,(R Z5102 u84 84),Z875,Z875⟩,⟨Z1823,Z5700,Z1823,Z1823⟩,⟨(R u121 Z2962 121),(R Z7048 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4130 u84 84),(R (R Z7746 u28 28) u52 52),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4183 u84 84),(R Z7787 u104 104),(R u65 Z22 65)⟩,⟨Z921,(R (R Z5144 u84 84) u117 117),Z921,Z921⟩,⟨(R Z1869 u104 104),Z5745,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z267,Z4398,Z267,Z267⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5299 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2154 46),(R Z6510 u24 24),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩,⟨⟨Z450,Z4688,Z450,Z450⟩,⟨(R Z1496 u125 125),Z5447,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2486,(R Z6832 u24 24),Z2486,Z2486⟩,⟨Z3633,(R Z7471 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5016 u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1713,(R Z5604 u117 117),Z1713,Z1713⟩,⟨(R Z2716 u84 84),Z6931,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3861,(R Z7634 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4235,(R (R Z7825 u52 52) u104 104),(R u1 Z38 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5188 u84 84) u117 117),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1937,(R (R Z5784 u106 106) u117 117),Z1937,Z1937⟩,⟨Z3123,Z7138,Z3123,Z3123⟩⟩,⟨⟨Z297,(R Z4455 u117 117),Z297,Z297⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5338 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2248,(R Z6720 u24 24),Z2248,Z2248⟩,⟨Z3471,Z7289,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),(R Z4927 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1563 63),Z5488,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2560,(R Z6854 u52 52),Z2560,Z2560⟩,⟨Z3692,(R Z7515 u24 24),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z749 71),(R Z5060 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u106 106),Z5641,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2831 56),(R Z6985 u24 24),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z3939 u107 107),(R (R Z7700 u24 24) u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4289 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5225 u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7167,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4546,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R (R Z5363 u90 90) u106 106),Z1375,Z1375⟩,⟨(R u109 Z2334 109),Z6745,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3519,(R Z7378 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z596 76),Z4959,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5528 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z6881 u52 52),Z2625,Z2625⟩,⟨Z3757,(R (R Z7559 u52 52) u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5082 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R Z5670 u106 106),Z1792,Z1792⟩,⟨(R u57 Z2941 57),Z7021,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4086 u107 107),(R (R Z7726 u24 24) u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z164,(R Z4334 u107 107),Z164,Z164⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨(R u56 Z2044 56),(R Z6190 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3353,Z7224,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R Z5401 u90 90),Z1427,Z1427⟩,⟨(R Z2423 u45 45),(R Z6786 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3579,(R (R (R Z7439 u24 24) u80 80) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,⟨Z3809,(R (R Z7592 u28 28) u104 104),Z3809,Z3809⟩⟩,⟨⟨Z879,(R Z5108 u84 84),Z879,Z879⟩,⟨Z1831,(R Z5711 u106 106),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7056,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4146 u84 84),(R Z7751 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32291 ok32291)
