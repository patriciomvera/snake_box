import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26961 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1008918475777507404) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 8634085144969901506636) (lf 15503515811) (lf 15503515811)) (node (lf 936861435992506508) (lf 1044925283435839508) (lf 936861435992506508) (lf 936861435992506508)) (lf 1941693)) (node (node (lf 112710479126669) (lf 9150422815860589019164) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 630578720528236552) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 6272613645666841002010) (lf 53332287348809) (lf 53332287348809)) (lf 3359035)) (node (node (lf 10256777031044682629126) (lf 1035937872303685672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028256) (lf 765686709349597192) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 765702102512386084) (lf 15504023779) (lf 15504023779)) (lf 3539307)) (node (node (lf 6375858207) (lf 8486403099391829803072) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 7674539165976971395084) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900334283) (lf 127556101013566) (lf 130307900334283) (lf 130307900334283)) (lf 126452897726504))) (node (node (node (lf 1597587) (lf 125351037157387) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 1117018059967332438) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14966989007) (lf 1044949472692011028) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 1433739) (lf 9150485866255372320796) (lf 1433739) (lf 1433739)) (node (lf 104465954128022) (lf 6493929528659879837704) (lf 104465954128022) (lf 104465954128022)) (node (lf 104576584816600607743361050) (lf 828759098794573850) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195205)) (node (node (lf 50031738724379) (lf 1053962166686400552) (lf 50031738724379) (lf 50031738724379)) (node (lf 869298094524989600) (lf 127555697967112) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108474425541) (lf 1044943976207532068) (lf 128108474425541) (lf 128108474425541)) (lf 3424633)) (node (node (lf 4362346513) (lf 8486484164185122619456) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 7453250294686092181516) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 127556100227134) (lf 7449960551) (lf 7449960551)) (lf 1008908580172857402))) (node (node (node (lf 13221666949) (lf 1026943869403299936) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 9150639026026098540640) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 7674584207470803320854) (lf 123709085573325) (lf 123709085573325)) (lf 3195163)) (node (node (lf 3288604689) (lf 8634058096983858167836) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 6125039683181291503624) (lf 105015911276699) (lf 105015911276699)) (node (lf 12839366271999406604316) (lf 7674593220167616217120) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3359063)) (node (node (lf 15944730714125) (lf 900822185827434554) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 999873890375893000) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 891803991590617126) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 126452897726475)) (node (node (lf 2617548835) (lf 9150503904843137646664) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 8191264172823892541452) (lf 129206509478091) (lf 129206509478091)) (node (lf 24696717360) (lf 127556905533514) (lf 24696717360) (lf 24696717360)) (lf 105558888153099))) (node (node (node (lf 900799099506311300) (lf 1117021359777448042) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477609) (lf 909820591472197674) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 8781442895090918227990) (lf 14698569923) (lf 14698569923)) (lf 3457321)) (node (node (lf 10134659219) (lf 1053944574500093992) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 738665111585325064) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 1044943975939096608) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 88521223348365) (lf 8412697184591615311930) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 666609716570521612) (lf 15369543813) (lf 15369543813)) (node (lf 136904835915977) (lf 855785096081817648) (lf 136904835915977) (lf 136904835915977)) (lf 102263641554984)) (node (node (lf 6778331173) (lf 9150611991234194735176) (lf 6778331173) (lf 6778331173)) (node (lf 51132727140365) (lf 6272586620770541846548) (lf 51132727140365) (lf 51132727140365)) (lf 8121147479) (lf 109960491614280)))) (node (node (node (node (lf 1106053) (lf 1026932871938015243) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9150639015030982262860) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 7453250299084138692628) (lf 1695823) (lf 1695823)) (lf 1949886)) (node (node (lf 918813498284261508) (lf 8043645193033766928412) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 20669939732) (lf 6051198663690790535176) (lf 20669939732) (lf 20669939732)) (node (lf 5973401673) (lf 7674566195271317061658) (lf 5973401673) (lf 5973401673)) (lf 3506491)) (node (node (lf 5972877333) (lf 981896874993221672) (lf 5972877333) (lf 5972877333)) (node (lf 106115691421881) (lf 7305703361494888349704) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 7305703376888051138596) (lf 15772475619) (lf 15772475619)) (lf 3375473)) (node (node (lf 14966595743) (lf 8043699256020504772672) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 6125039685380314759180) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 936857586492899398) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523944))) (node (node (node (lf 4630585349) (lf 128649974693899) (lf 4630585349) (lf 4630585349)) (node (lf 2885984269) (lf 8412724223781565628506) (lf 2885984269) (lf 2885984269)) (node (lf 16040714443) (lf 6272586621870053474326) (lf 16040714443) (lf 16040714443)) (lf 3326221)) (node (node (lf 1695879) (lf 8412634117704157593628) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 7674521149379438624776) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 891797394520850458) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 102815008792731) (lf 1035953265466703912) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277955) (lf 882780299661443080) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 999889283538681892) (lf 130307766132933) (lf 130307766132933)) (lf 3539321)) (node (node (lf 123708011454623) (lf 8486511185782886891584) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 7305703363693911605260) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411994831) (lf 1044943978355015748) (lf 131407411994831) (lf 131407411994831)) (lf 1026922976333217803))) (node (node (node (lf 188423) (lf 1053965467167572064) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 74775045799944) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 7674593214670058078230) (lf 123709085556881) (lf 123709085556881)) (lf 3391773)) (node (node (lf 10805715085) (lf 8634085118581622439964) (lf 10805715085) (lf 10805715085)) (node (lf 855787295844221082) (lf 7305631303900850290696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321435) (lf 828759099197227040) (lf 15101321435) (lf 15101321435)) (lf 3440987)) (node (node (lf 10477894764999764770828) (lf 8486403096093294919738) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907571876035) (lf 5682263784414951669772) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 127554489614374) (lf 131407277777095) (lf 131407277777095)) (lf 900805696709787676)) (node (node (lf 12013838499) (lf 1035937872303800392) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 5903633724897170210836) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 127558247759960) (lf 974899) (lf 974899)) (lf 1008911878707740736))) (node (node (node (lf 1138699) (lf 918820090991149084) (lf 1138699) (lf 1138699)) (node (lf 4362477585) (lf 5460866824533992112136) (lf 4362477585) (lf 4362477585)) (node (lf 1720468) (lf 7305793441184017317910) (lf 1720468) (lf 1720468)) (lf 3375405)) (node (node (lf 10403111059) (lf 105558888153128) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 828753600028393480) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600452128) (lf 936836689329520672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424613)) (node (node (lf 720662262378037388) (lf 8486511182484352008250) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 6051207673089068548108) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108541542600) (lf 101166881636400) (lf 128108541542600) (lf 128108541542600)) (lf 105557411561483)) (node (node (lf 11074289796) (lf 981896874993303628) (lf 11074289796) (lf 11074289796)) (node (lf 12249052440094493409292) (lf 6051252713483388846100) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 25233924214) (lf 1026930675263766600)))) (node (node (node (node (lf 1597573) (lf 1117004866834595916) (lf 1597573) (lf 1597573)) (node (lf 1333091880732491784) (lf 1053962166686400598) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 7674638249566820237332) (lf 7449747535) (lf 7449747535)) (lf 3187075)) (node (node (lf 647185) (lf 8633941003393546321948) (lf 647185) (lf 647185)) (node (lf 12416606375) (lf 7231790284410349322248) (lf 12416606375) (lf 12416606375)) (node (lf 8120967257) (lf 7453232287984164061210) (lf 8120967257) (lf 8120967257)) (lf 3350935)) (node (node (lf 2214764553) (lf 119852807929896) (lf 2214764553) (lf 2214764553)) (node (lf 106115557171377) (lf 8191147077034557440008) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 8191147092427720228900) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 12819095703) (lf 981890277923536960) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 7305631306099873546252) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 127556906319946) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 900822189115768890))) (node (node (node (lf 9463472261) (lf 1008926169741606923) (lf 9463472261) (lf 9463472261)) (node (lf 164929563033612) (lf 8486529214475047567450) (lf 164929563033612) (lf 164929563033612)) (node (lf 1712209) (lf 7674566193072293806102) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 981870486714236956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104751532957909034) (lf 8781325793804024987656) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489179290) (lf 6125057710773940551712) (lf 122060489179290) (lf 122060489179290)) (lf 3260747)) (node (node (lf 120409073868947) (lf 1117021358502264872) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 891787498916200456) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 7453277330577507614758) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391869)) (node (node (lf 123708011454609) (lf 9150620994035402981440) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044949476249747592) (lf 909828289194442764) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911055) (lf 127556502880324) (lf 16040911055) (lf 16040911055)) (lf 1116994971229945914))) (node (node (node (lf 1237127) (lf 1117015862219309152) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 765696607303057434) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 7453250300183650320406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845)) (node (node (lf 11879456905) (lf 9150638988642703196188) (lf 11879456905) (lf 11879456905)) (node (lf 12953559227) (lf 6125057697579801018376) (lf 12953559227) (lf 12953559227)) (node (lf 14967070879) (lf 792721501253402656) (lf 14967070879) (lf 14967070879)) (lf 3342685)) (node (node (lf 10478164980977407000588) (lf 8265060181606887161914) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758963909) (lf 6272559594774731063308) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 1044931881982099498) (lf 131407143297191) (lf 131407143297191)) (lf 981870486713761803)) (node (node (lf 15235080355) (lf 8412697192288196706376) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 828744804740546580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811059) (lf 1035933476472012864))) (node (node (node (lf 614411) (lf 1026906483658653724) (lf 614411) (lf 614411)) (node (lf 105564995960976) (lf 6051162634893771505672) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 1044943975268007958) (lf 52232775721031) (lf 52232775721031)) (lf 3506477)) (node (node (lf 14161240211) (lf 1035933474257109032) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 7674593206973476683784) (lf 1564859) (lf 1564859)) (node (lf 15101313232) (lf 1071944679627096096) (lf 15101313232) (lf 15101313232)) (lf 3408231)) (node (node (lf 846764701413179532) (lf 9150611983537613340730) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127007083520195) (lf 7674521151578461880332) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 882802289893998640) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352424)) (node (node (lf 125355399856260) (lf 1117004865827684428) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871749) (lf 828750302298767380) (lf 130305886871749) (lf 130305886871749)) (lf 16712007864) (lf 1053952273296474184)))) (node (node (node (node (lf 1204363) (lf 119852807929867) (lf 1204363) (lf 1204363)) (node (lf 129205167022243) (lf 1053965465221333078) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 7674737328758622568468) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 1302673) (lf 8265042150715703230492) (lf 1302673) (lf 1302673)) (node (lf 12416508055) (lf 8191020976244990836744) (lf 12416508055) (lf 12416508055)) (node (lf 52232909840411) (lf 7305676349792728727578) (lf 52232909840411) (lf 52232909840411)) (lf 3506497)) (node (node (lf 1261056276323024916) (lf 136347495612456) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 869299194305118384) (lf 891813890416492552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848542244) (lf 7305793448880598712356) (lf 195719848542244) (lf 195719848542244)) (lf 3391859)) (node (node (lf 4362346525) (lf 1053947873035206720) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147973) (lf 738667310608580620) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 15570763864) (lf 15906726093) (lf 15906726093)) (lf 918836583665713163))) (node (node (node (lf 10000375941) (lf 1035947767908483083) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 9150621008329054142554) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 8781370837496880168982) (lf 6510223433) (lf 6510223433)) (lf 3227927)) (node (node (lf 5435957261) (lf 1116978477548617756) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559979) (lf 7305604282303086018568) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869853) (lf 738678305724858400) (lf 6241869853) (lf 6241869853)) (lf 3457357)) (node (node (lf 8043618172539877081226) (lf 8043645209526441345082) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 909801897425715208) (lf 15235375299) (lf 15235375299)) (node (lf 1062977070777794724) (lf 127555698212902) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506557)) (node (node (lf 8265006124671624773776) (lf 8265060189303468556360) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979639883) (lf 7453376395475658784780) (lf 58829979639883) (lf 58829979639883)) (node (lf 24696963152) (lf 999907975236354118) (lf 24696963152) (lf 24696963152)) (lf 900825487919087680))) (node (node (node (lf 2751602697) (lf 1117018059967332363) (lf 2751602697) (lf 2751602697)) (node (lf 12819226791) (lf 936836691678330912) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 7305703369191469744150) (lf 6107619411) (lf 6107619411)) (lf 3260711)) (node (node (lf 14027202705) (lf 102260353220648) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 7231862342004387381256) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 882793493800976416) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)) (node (node (lf 103914654638235) (lf 1008908577555529786) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571875973) (lf 7231790286609372577804) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071984270166769830) (lf 882798991359115306) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 8412724213885960978504) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 675621313871790100) (lf 44535388921869) (lf 44535388921869)) (lf 1859763) (lf 1116998269764829248))) (node (node (node (lf 1663115) (lf 7527109337371195686940) (lf 1663115) (lf 1663115)) (node (lf 483379) (lf 7231754255613330292744) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 127553415872534) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 10537312389) (lf 109956934729768) (lf 10537312389) (lf 10537312389)) (node (lf 1564831) (lf 6494019600652427411464) (lf 1564831) (lf 1564831)) (node (lf 1859683) (lf 7674593222366639472676) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 4228112411) (lf 900825484362317888) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278150) (lf 6272586616372495335436) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355992207350703931434) (lf 8191291214212866113584) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 123154362794024)) (node (node (lf 88859811084653856798556166) (lf 8634058123372137234508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 720657310145576980) (lf 114912724033677) (lf 114912724033677)) (lf 1007707) (lf 1117002668079775816))))) (node (node (node (node (node (lf 548869) (lf 1008918473160097803) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 9150593979034708475980) (lf 15503581351) (lf 15503581351)) (node (lf 1062963875027697804) (lf 6494001592850987663380) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1933500)) (node (node (lf 112710479093893) (lf 7379562406379015110684) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 5534689829625983565832) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 7231844337501482516506) (lf 66526963769431) (lf 66526963769431)) (lf 3391803)) (node (node (lf 86871553228934) (lf 1053952271081603112) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047604256) (lf 828759097586614280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 1044928583044513828) (lf 15772459235) (lf 15772459235)) (lf 3260783)) (node (node (lf 10805829787) (lf 8633977051981774651456) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 1044919785340747788) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900137643) (lf 891820490707484740) (lf 130307900137643) (lf 130307900137643)) (lf 126450682626059))) (node (node (node (lf 1597603) (lf 125353654517846) (lf 1597603) (lf 1597603)) (node (lf 8633913991695749628042) (lf 1053968763756265558) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 999880487445659668) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 1695883) (lf 918820091662532636) (lf 1695883) (lf 1695883)) (node (lf 101167016493206) (lf 828744803935240200) (lf 101167016493206) (lf 101167016493206)) (node (lf 104576584825607806998102042) (lf 7453277323980437848090) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3342661)) (node (node (lf 85231410240267290920763402) (lf 1117012562409111592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 855758701897170952) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 936838888352776228) (lf 128108474425509) (lf 128108474425509)) (lf 3449251)) (node (node (lf 6510092321) (lf 8634058116775067467840) (lf 6510092321) (lf 6510092321)) (node (lf 128107132035269) (lf 765688908372852748) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927759) (lf 7674737355146901635140) (lf 7449927759) (lf 7449927759)) (lf 1008908577555300363))) (node (node (node (lf 13221798021) (lf 1026943867054456843) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 738672808166719510) (lf 123709085573321) (lf 123709085573321)) (lf 3244315)) (node (node (lf 5436088337) (lf 9150566931048665137180) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 6493974564656153624584) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 747685504979615776) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 18143888187405) (lf 8043681238323460374586) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 127552476348424) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777123) (lf 936839987864404006) (lf 131407277777123) (lf 131407277777123)) (lf 85771235426332)) (node (node (lf 2886000675) (lf 981894675970048072) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 936825694213242892) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007735) (lf 999913472794493008) (lf 1007735) (lf 1007735)) (lf 105562445103168))) (node (node (node (lf 900799099506311300) (lf 837755296490520604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 401449) (lf 936845487771353136) (lf 401449) (lf 401449)) (node (lf 14698569875) (lf 891813891356016662) (lf 14698569875) (lf 14698569875)) (lf 3522857)) (node (node (lf 10403094675) (lf 1116994970222805032) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 8191093033839028895752) (lf 12953575611) (lf 12953575611)) (node (lf 53332287299617) (lf 7674755349754201849888) (lf 53332287299617) (lf 53332287299617)) (lf 3539297)) (node (node (lf 103914654638229) (lf 8634058113476532584506) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412634141899923931268) (lf 8191020978444014092300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 882806693846089776) (lf 136904835899593) (lf 136904835899593)) (lf 102258474024971)) (node (node (lf 303109) (lf 8634112164368642523208) (lf 303109) (lf 303109)) (node (lf 12249052440094493458500) (lf 7231817312605183361044) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7986798679) (lf 981894675969933323)))) (node (node (node (node (lf 1138821) (lf 1035940071326973963) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1008926169741606998) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 765693306419363860) (lf 5436465227) (lf 5436465227)) (lf 1818814)) (node (node (lf 918820095555379338) (lf 8265006121918684200988) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 169328146415636) (lf 6124985639985762959368) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120901719) (lf 7453223280784909303834) (lf 8120901719) (lf 8120901719)) (lf 3522875)) (node (node (lf 2214780937) (lf 1008918473160097832) (lf 2214780937) (lf 2214780937)) (node (lf 106115691389105) (lf 7453277314084833198088) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7453277329477995986980) (lf 15504007363) (lf 15504007363)) (lf 3408241)) (node (node (lf 10671579287) (lf 8265060184905422045248) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 6272613637970259607564) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 108863999901766) (lf 129207851638955) (lf 129207851638955)) (lf 136347495235595))) (node (node (node (lf 1409392645) (lf 136348502523990) (lf 1409392645) (lf 1409392645)) (node (lf 3288637453) (lf 8486511200076538052698) (lf 3288637453) (lf 3288637453)) (node (lf 14966972615) (lf 6051252714582900473878) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 1433759) (lf 8486421093999130017820) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 675614716802023432) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 909811793030365210) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 102814874558611) (lf 1053967664244621352) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 8191237149027105013768) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 127554355396644) (lf 130307766132901) (lf 130307766132901)) (lf 3187075)) (node (node (lf 106113677893777) (lf 8634085138372831739968) (lf 106113677893777) (lf 106113677893777)) (node (lf 936859236700815496) (lf 7453277316283856453644) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994799) (lf 936856480538820676) (lf 131407411994799) (lf 131407411994799)) (lf 1035930175722176523))) (node (node (node (lf 319495) (lf 1053965465221333003) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 693631316683603980) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 747680007421476886) (lf 123709085524113) (lf 123709085524113)) (lf 3440925)) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844155546) (lf 7674566185375712411656) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 7231916398394055458848) (lf 15101321423) (lf 15101321423)) (lf 3473755)) (node (node (lf 85837127537679366701088780) (lf 8633977048683239768122) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13758931139) (lf 5903624713299868942348) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 828759099868315690) (lf 131407277777063) (lf 131407277777063)) (lf 918820090991050763)) (node (node (lf 15235063971) (lf 1053952271081717832) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 6051207677487115059220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007715) (lf 1008911876090232843))) (node (node (node (lf 106507) (lf 85767678656540) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 5534653800828964536328) (lf 105564995960976) (lf 105564995960976)) (node (lf 14094467220) (lf 882787996242837526) (lf 14094467220) (lf 14094467220)) (lf 3391789)) (node (node (lf 12013723795) (lf 981890277923356712) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 7231871349203642138632) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738332016672) (lf 8191291205416773091360) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457381)) (node (node (lf 846764701413228692) (lf 8634085135074296856634) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98530627489893313900199942) (lf 6272568601973985820684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 127555698294832) (lf 136355080093896) (lf 136355080093896)) (lf 105562444922920)) (node (node (lf 15302172834) (lf 1008918473160179788) (lf 15302172834) (lf 15302172834)) (node (lf 114912724082885) (lf 6125039689778361270292) (lf 114912724082885) (lf 114912724082885)) (lf 206716307161176) (lf 1026930675532202056)))) (node (node (node (node (lf 1204359) (lf 1117004865827602443) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1117012562409111638) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 792714904183635988) (lf 5302214727) (lf 5302214727)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 7527172387765978988572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606359) (lf 7305577260705321746440) (lf 12416606359) (lf 12416606359)) (node (lf 8120901705) (lf 6494019610548032061466) (lf 8120901705) (lf 8120901705)) (lf 3408193)) (node (node (lf 5972959253) (lf 123151745466408) (lf 5972959253) (lf 5972959253)) (node (lf 106115557171361) (lf 1044931879700398088) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 1044931881579446308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506545)) (node (node (lf 14966579351) (lf 1008911876090413120) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 7453205258689818394636) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062978719843958954) (lf 114361558040656) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 900822184887795723))) (node (node (node (lf 10000343173) (lf 1008926172627337306) (lf 10000343173) (lf 10000343173)) (node (lf 164929965686796) (lf 8634103167064992415834) (lf 164929965686796) (lf 164929965686796)) (node (lf 6510223439) (lf 720658409657204758) (lf 6510223439) (lf 6510223439)) (lf 3293455)) (node (node (lf 1187857) (lf 1008892084881113116) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 5903651732698609958920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410617757850) (lf 6493992592248802672672) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 6862900449933387776138) (lf 7379562422871689527354) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 8191246156226359771144) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 7674638259462424887334) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3416479)) (node (node (lf 864779649745649808) (lf 9150639008433912496192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044949476249731208) (lf 101164465717260) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 936857580050448454) (lf 16040911023) (lf 16040911023)) (lf 1116994970222805003))) (node (node (node (lf 1368199) (lf 1035953265466703883) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 909811795379175450) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 765694405930991638) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162407)) (node (node (lf 14026940553) (lf 864793387331960872) (lf 14026940553) (lf 14026940553)) (node (lf 12685107357) (lf 6272631650169745866760) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1044931881311010848) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151)) (node (node (lf 10478164982626875768844) (lf 8412634134196832010298) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125907840344261) (lf 6493920523659648335884) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999238) (lf 101166478983210) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 1008892084880637963)) (node (node (lf 12013887651) (lf 8486484168583169130568) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 7305586274501646270484) (lf 1679437) (lf 1679437)) (lf 679987) (lf 1035933474257109003))) (node (node (node (lf 1155211) (lf 1116978477548240924) (lf 1155211) (lf 1155211)) (node (lf 105564995960976) (lf 6124949611188743929864) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 909809594007109654) (lf 52232775720983) (lf 52232775720983)) (lf 3522861)) (node (node (lf 1220629) (lf 1053947873035026472) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 747672310840082440) (lf 12819325103) (lf 12819325103)) (node (lf 15101313184) (lf 828753601907441700) (lf 15101313184) (lf 15101313184)) (lf 3424615)) (node (node (lf 2214846491) (lf 9150620990736868098106) (lf 2214846491) (lf 2214846491)) (node (lf 927851487757353094) (lf 675616915825278988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355992209000575549514) (lf 7674737344151785357360) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 9060401192)) (node (node (lf 15302172804) (lf 8265123241897275113548) (lf 15302172804) (lf 15302172804)) (node (lf 112713566560397) (lf 7231844334202947633172) (lf 112713566560397) (lf 112713566560397)) (lf 2039992) (lf 1117002666804314119)))) (node (node (node (node (lf 1335435) (lf 119856096297046) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 1117015860944044118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 891794095985967124) (lf 7449862223) (lf 7449862223)) (lf 3449251)) (node (node (lf 1433745) (lf 8412616103305648078876) (lf 1433745) (lf 1433745)) (node (lf 12819259559) (lf 5903633718300100444168) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357961290) (lf 7453250302382673575962) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522881)) (node (node (lf 1261056275651919880) (lf 1008926169741606952) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 869299194305118368) (lf 936849886690279432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1603336999258325028) (lf 882795692824231972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 6509830173) (lf 1116998268757917760) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 1044925282898968588) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 130857454469230) (lf 15906676941) (lf 15906676941)) (lf 102263641784378))) (node (node (node (lf 11074117765) (lf 1053962166686400523) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 9150639022727563657306) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 6125057705276382412822) (lf 5436416017) (lf 5436416017)) (lf 3277079)) (node (node (lf 2214731785) (lf 8265123215508996046876) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559963) (lf 7674539163777948139528) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 8191093047033168429088) (lf 6510321741) (lf 6510321741)) (lf 3490125)) (node (node (lf 1286173) (lf 8265006138411358617658) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 936823495189987336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7305793449980110340134) (lf 1892455) (lf 1892455)) (lf 3539325)) (node (node (lf 1008911880453079184) (lf 8412634141893413404744) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99739700883462732043010058) (lf 7674737324360576057356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696963120) (lf 127556637098054) (lf 24696963120) (lf 24696963120)) (lf 918839886160166976))) (node (node (node (lf 4899282953) (lf 1053968763756265483) (lf 4899282953) (lf 4899282953)) (node (lf 16040452263) (lf 87969185333280) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 7674638250666331865110) (lf 1794259) (lf 1794259)) (lf 3309863)) (node (node (lf 7674638256168252833928) (lf 981886979388424232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356244527) (lf 7305649318299359805448) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 8191237162221244547104) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 86322065875085) (lf 1035930175722405946) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 7305577262904345001996) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 891806190613872682) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1053928081825431563)) (node (node (lf 6778298403) (lf 8486511190180933402696) (lf 6778298403) (lf 6778298403)) (node (lf 42336231399437) (lf 8781325800401094754324) (lf 42336231399437) (lf 42336231399437)) (lf 1728691) (lf 1116998268757737483))) (node (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 7305541231908302716936) (lf 417811) (lf 417811)) (node (lf 65426780905495) (lf 1071939182068957206) (lf 65426780905495) (lf 65426780905495)) (lf 3473717)) (node (node (lf 85771907383428) (lf 981894675969933352) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 7231889363602151653384) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 747687704002871332) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 6375596059) (lf 8043681241621995257920) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 7231817308207136849932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 1044949474571059248) (lf 131407546245347) (lf 131407546245347)) (lf 123151745089547)) (node (node (lf 10847144907794660253702) (lf 9150566957436944203852) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306155323533) (lf 6125057704176870785044) (lf 130306155323533) (lf 130306155323533)) (lf 1007675) (lf 112159514869836))))) (node (node (node (node (node (lf 548899) (lf 1008918476045942860) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 9150611993433217990732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 7674593213570546450452) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040845503)) (node (node (lf 702640716170477700) (lf 7527136358968959959068) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824083) (lf 5682263782215928414216) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 7305631313796454940698) (lf 6510288983) (lf 6510288983)) (lf 3440955)) (node (node (lf 2214780949) (lf 1117002666804314152) (lf 2214780949) (lf 2214780949)) (node (lf 1441187619047604256) (lf 7010555456314998652936) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 828759099465662500) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 10805829783) (lf 9150485886046581620800) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 8781343810401557757964) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962059) (lf 107764488273988) (lf 131407411962059) (lf 131407411962059)) (lf 128649974317067))) (node (node (node (lf 7158066364012550996100) (lf 126452897726550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288686629) (lf 1117019159478976598) (lf 3288686629) (lf 3288686629)) (node (lf 13893198023) (lf 127553281654804) (lf 13893198023) (lf 13893198023)) (lf 3178765)) (node (node (lf 1302663) (lf 8043699236229295472668) (lf 1302663) (lf 1302663)) (node (lf 104465954029718) (lf 7231799291609604079624) (lf 104465954029718) (lf 104465954029718)) (node (lf 122610245066955) (lf 127555698114586) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 1026943867054456872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 8191291207615796346916) (lf 130307497681093) (lf 130307497681093)) (lf 3473785)) (node (node (lf 106113677910173) (lf 9150566950839874437184) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455598217) (lf 1044928581433901068) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 891820484265033796) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008908580441292858))) (node (node (node (lf 1105927) (lf 1035951068658057312) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 9150639028225121796196) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 1044925283570057238) (lf 123709085556937) (lf 123709085556937)) (lf 3277083)) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 828750301493461000) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 1044926383752790048) (lf 53332690034775) (lf 53332690034775)) (lf 3178841)) (node (node (lf 51129505521677) (lf 8265042167208377647162) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 1071931485487562760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 1044949473899970598) (lf 128108608643271) (lf 128108608643271)) (lf 864776894657298443)) (node (node (lf 11208532131) (lf 1008916274136924232) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 127552744783884) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 127557308186704) (lf 974947) (lf 974947)) (lf 981890280943468608))) (node (node (node (lf 109960357789828) (lf 864776894657396764) (lf 109960357789828) (lf 109960357789828)) (node (lf 532529) (lf 127555160989744) (lf 532529) (lf 532529)) (node (lf 14161584277) (lf 101165136805910) (lf 14161584277) (lf 14161584277)) (lf 3195179)) (node (node (lf 12013707411) (lf 900825483422728232) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 1044925282630533128) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 909815091565248544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375461)) (node (node (lf 103914654638221) (lf 9150566947541339553850) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655337027) (lf 1044916486805815308) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117020816129425608) (lf 891813893100847152) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102263909990440)) (node (node (lf 827429) (lf 9150620998433449492552) (lf 827429) (lf 827429)) (node (lf 12249052440094493458444) (lf 7305604288900155785236) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2039929) (lf 981894679258415176)))) (node (node (node (node (lf 1204357) (lf 1053954470104891403) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1026940568519524438) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 828759098391920660) (lf 5436465223) (lf 5436465223)) (lf 15973728446)) (node (node (lf 918820095354028164) (lf 8412580074508629049372) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 20669825044) (lf 6493920521460625080328) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769417) (lf 738675007189975066) (lf 66526963769417) (lf 66526963769417)) (lf 3277119)) (node (node (lf 5972959255) (lf 1026932871938015272) (lf 5972959255) (lf 5972959255)) (node (lf 106115691389089) (lf 7674638242969750470664) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7674638258362913259556) (lf 15504007331) (lf 15504007331)) (lf 3441009)) (node (node (lf 12819095707) (lf 8412634137495366893632) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 6493974566855176880140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690250) (lf 999907981276201030) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 864793392096739386))) (node (node (node (lf 4630618117) (lf 136347495612427) (lf 4630618117) (lf 4630618117)) (node (lf 164929965735972) (lf 8634085152666482901082) (lf 164929965735972) (lf 164929965735972)) (node (lf 16040714439) (lf 6493974572352735019030) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 1695903) (lf 8633995046589074866204) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 8191029983444245594120) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 8191264180520473935898) (lf 122060489244874) (lf 122060489244874)) (lf 3342663)) (node (node (lf 120407060603027) (lf 1117018059967332392) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1044942874816839688) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 828759099599880230) (lf 128108474179749) (lf 128108474179749)) (lf 3219847)) (node (node (lf 123705863938193) (lf 9150593972437638709312) (lf 123705863938193) (lf 123705863938193)) (node (lf 8560226109437932765320) (lf 792710506137124876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 1044949475913236548) (lf 16040943823) (lf 16040943823)) (lf 1053944574500093963))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 792710508485935116) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 8191102048734865047574) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3473693)) (node (node (lf 14026940557) (lf 9150611967044938924060) (lf 14026940557) (lf 14026940557)) (node (lf 846779546229620890) (lf 720650713075810312) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 7305703374689027883040) (lf 15101321375) (lf 15101321375)) (lf 3490139)) (node (node (lf 10478164982626875818004) (lf 9150485882748046737466) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907840311491) (lf 6051198665889813790732) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 7453277332776530870314) (lf 131407143526599) (lf 131407143526599)) (lf 918820095219302428)) (node (node (lf 11476983971) (lf 1117002666804428872) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 6124994653782087483412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007699) (lf 1026926277217255488))) (node (node (node (lf 221195) (lf 981870486713860124) (lf 221195) (lf 221195)) (node (lf 12886352046) (lf 5682227753418909384712) (lf 12886352046) (lf 12886352046)) (node (lf 14094467220) (lf 7674737329858134196246) (lf 14094467220) (lf 14094467220)) (lf 3440941)) (node (node (lf 14161207443) (lf 1008911876090232872) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 7305658325498614562824) (lf 12819325103) (lf 12819325103)) (node (lf 12986944727638820388896) (lf 999887084515426336) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539301)) (node (node (lf 846764701413228684) (lf 9150593969139103825978) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217785703672605851654) (lf 6493929530858903093260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 7305793455477668479024) (lf 136355080077512) (lf 136355080077512)) (lf 109960223064104)) (node (node (lf 125355399856260) (lf 1026932871938097228) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323595) (lf 6272613642368306118676) (lf 130306155323595) (lf 130306155323595)) (lf 25233924184) (lf 1035937874786959432)))) (node (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 7181131819) (lf 1026943867054456918) (lf 7181131819) (lf 7181131819)) (node (lf 7449731147) (lf 101165002588180) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 1187979) (lf 900805693153017884) (lf 1187979) (lf 1187979)) (node (lf 12819308711) (lf 7674512142180183867400) (lf 12819308711) (lf 12819308711)) (node (lf 12691900407449987498056) (lf 828755800259641370) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440961)) (node (node (lf 5972860937) (lf 125351037157416) (lf 5972860937) (lf 5972860937)) (node (lf 106115557105825) (lf 8781442887394336833544) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 101166076330020) (lf 1876069) (lf 1876069)) (lf 3539313)) (node (node (lf 14966841503) (lf 1026926274868330560) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 7674566187574735667212) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071985919098699946) (lf 127557308973136) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 900822189384204346))) (node (node (node (lf 11074084997) (lf 1026940568519524363) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9150612001129799385178) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 8191075027137100775446) (lf 5436448841) (lf 5436448841)) (lf 3326223)) (node (node (lf 1140957193) (lf 1026906483659030556) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957843482) (lf 6272586614173472079880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 7453223284083444187168) (lf 6510321755) (lf 6510321755)) (lf 3375437)) (node (node (lf 8043492070650799079562) (lf 7527136375461634375738) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1044943974328483848) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 792724799788285990) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3441021)) (node (node (lf 1008894837821505680) (lf 918844280918343752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 127555697999884) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 8191291226307494019142) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116994971498381370))) (node (node (node (lf 1630343) (lf 1053967664244621323) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 936833393143447578) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 828759098526138390) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211559)) (node (node (lf 11879587985) (lf 900822184887795752) (lf 11879587985) (lf 11879587985)) (node (lf 12953559197) (lf 6493992579054663139336) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 7305793446681575456800) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 88521223397525) (lf 9150503897146556252218) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369576645) (lf 828743704692031500) (lf 15369576645) (lf 15369576645)) (node (lf 1071984270166999206) (lf 127555698245674) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1026906486007955484)) (node (node (lf 15235113123) (lf 8634058121173113978952) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 7453160227091591118868) (lf 44535388921925) (lf 44535388921925)) (lf 13651140118577370775602) (lf 1053947874981527616))) (node (node (node (lf 1269899) (lf 7084387479601361141788) (lf 1269899) (lf 1269899)) (node (lf 12886352016) (lf 6272523563778688778248) (lf 12886352016) (lf 12886352016)) (node (lf 48934106488855) (lf 936831191771381782) (lf 48934106488855) (lf 48934106488855)) (lf 3375413)) (node (node (lf 237589) (lf 1116998268757737512) (lf 237589) (lf 237589)) (node (lf 12819325087) (lf 8191102041038283653128) (lf 12819325087) (lf 12819325087)) (node (lf 123709957996704) (lf 7305658340891777351716) (lf 123709957996704) (lf 123709957996704)) (lf 3457383)) (node (node (lf 4228128799) (lf 9150639005135377612858) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 6051225687487578062860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000575549482) (lf 891809489148756016) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 5771689995)) (node (node (lf 1368103) (lf 8412697194487219961932) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 7305631310497920057364) (lf 130305886871693) (lf 130305886871693)) (lf 16712007864) (lf 1117002667811340360)))) (node (node (node (node (lf 1597579) (lf 123154362794070) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 1035953265466703958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 909808494495481876) (lf 14027448523) (lf 14027448523)) (lf 3482023)) (node (node (lf 1695889) (lf 8486403079600620503068) (lf 1695889) (lf 1695889)) (node (lf 12819161239) (lf 6051207670890045292552) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961242) (lf 7674611231267590848538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 1261056276323008520) (lf 1026940568519524392) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 869299194305052832) (lf 101164197281800) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 195719848296484) (lf 7674737337554715590692) (lf 195719848296484) (lf 195719848296484)) (lf 3375481)) (node (node (lf 53328528777233) (lf 8265123235300205346880) (lf 53328528777233) (lf 53328528777233)) (node (lf 128107132035271) (lf 747674509863337996) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233612) (lf 891817185730150462) (lf 130307833233612) (lf 130307833233612)) (lf 102260353220619))) (node (node (node (lf 13221601413) (lf 1117012562409111563) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9150612004428334268512) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 6272631657866327261206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326231)) (node (node (lf 3288473609) (lf 8412697168098940895260) (lf 3288473609) (lf 3288473609)) (node (lf 103916399583387) (lf 693629115311538184) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 1044925284241145888) (lf 6510321693) (lf 6510321693)) (lf 3539277)) (node (node (lf 18143888236565) (lf 9150449853951027707962) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8191291192222633558024) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 882796792335859750) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 1008911880453062800) (lf 8486421118188385828936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 891789697939456012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522141232) (lf 936859779073704010) (lf 202317522141232) (lf 202317522141232)) (lf 918839882200645643))) (node (node (node (lf 79791760605864921497911300) (lf 1117019160754192486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 792723702625468452) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 792716003695263766) (lf 1728707) (lf 1728707)) (lf 3408169)) (node (node (lf 1204243) (lf 1008908577555300392) (lf 1204243) (lf 1204243)) (node (lf 11732417495893935505438) (lf 7453223270889304653832) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332555800657) (lf 7674737335355692335136) (lf 53332555800657) (lf 53332555800657)) (lf 3473761)) (node (node (lf 103914386186389) (lf 1116994970223034426) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758931077) (lf 7453151215494289850380) (lf 13758931077) (lf 13758931077)) (node (lf 136904835916005) (lf 7674755355251759988778) (lf 136904835916005) (lf 136904835916005)) (lf 1116978478555529244)) (node (node (lf 335909) (lf 8634085142770878251080) (lf 335909) (lf 335909)) (node (lf 51132727140421) (lf 6051225691885624573972) (lf 51132727140421) (lf 51132727140421)) (lf 15168323762) (lf 918844284475113544))) (node (node (node (lf 5167620109) (lf 8264979100320919928860) (lf 5167620109) (lf 5167620109)) (node (lf 1532083) (lf 7453115184498247565320) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 6051252716781923729434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506485)) (node (node (lf 1237015) (lf 1008916274136809512) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 7305676339897124077576) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8191102056431446442020) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 4228112407) (lf 8265042170506912530496) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7305604284502109274124) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 999895880608448560) (lf 131407546245323) (lf 131407546245323)) (lf 125353386082344)) (node (node (lf 10847144907794593103878) (lf 8412724216084984234060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 6493992585651732906004) (lf 130305886822541) (lf 130305886822541)) (lf 1007709) (lf 981896874993221643))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874287022156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 9150621000632472748108) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027648652) (lf 747678907909849108) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1949918)) (node (node (lf 7526974222789667537028) (lf 864776896133988380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 20669939748) (lf 5903624711100845686792) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882121) (lf 7453205266386399789082) (lf 66526426882121) (lf 66526426882121)) (lf 3473723)) (node (node (lf 1543675913) (lf 112155958018088) (lf 1543675913) (lf 1543675913)) (node (lf 175926222913568) (lf 7231916385199915925512) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 7231916400593078714404) (lf 15369789603) (lf 15369789603)) (lf 3309935)) (node (node (lf 12819112095) (lf 918839882871832640) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 6051252709085342334988) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 127556503666756) (lf 131407411962027) (lf 131407411962027)) (lf 128652189450280))) (node (node (node (lf 2483101701) (lf 126450683002891) (lf 2483101701) (lf 2483101701)) (node (lf 3288686605) (lf 1117021358502264918) (lf 3288686605) (lf 3288686605)) (node (lf 14966972619) (lf 1071938082557329428) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 1433735) (lf 8265060165114212745244) (lf 1433735) (lf 1433735)) (node (lf 104465551376534) (lf 7305586267904576503816) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610245066907) (lf 7453340374375221149722) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 1117015860944044072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 7674728314962298044424) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1044949473765752868) (lf 125909316706469) (lf 125909316706469)) (lf 3506553)) (node (node (lf 123705863954589) (lf 8412724209487914467392) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595131529) (lf 828759097855049740) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943847) (lf 8191246189211708604484) (lf 16040943847) (lf 16040943847)) (lf 1026922978682372154))) (node (node (node (lf 73735) (lf 1035951066443415563) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 9150639029324633423974) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 6494001593950499291158) (lf 114912724066449) (lf 114912724066449)) (lf 3293467)) (node (node (lf 9731940489) (lf 8486511165991677591580) (lf 9731940489) (lf 9731940489)) (node (lf 855787295844221098) (lf 7231844327605877866504) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 7453250305681208459296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359067)) (node (node (lf 51129237020685) (lf 8412616119798322495546) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495683) (lf 5534689831825006821388) (lf 13490495683) (lf 13490495683)) (node (lf 128108608643239) (lf 999890383050309670) (lf 128108608643239) (lf 128108608643239)) (lf 900805692213133323)) (node (node (lf 11476967587) (lf 1026930672914841672) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 1071933684510818316) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 1071984268622544976) (lf 974931) (lf 974931)) (lf 981890277923356683))) (node (node (node (lf 109960827576454) (lf 900805692213231644) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362477609) (lf 15570264152) (lf 4362477609) (lf 4362477609)) (node (lf 1720516) (lf 999900282413105174) (lf 1720516) (lf 1720516)) (lf 3260715)) (node (node (lf 14161191059) (lf 918839882200645672) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 6494001586253917896712) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517664) (lf 8191264183819008819232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391845)) (node (node (lf 103914386137229) (lf 8412724206189379584058) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 8781316788803793485836) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 936849889374634032) (lf 136355080093924) (lf 136355080093924)) (lf 105562176487464)) (node (node (lf 6778298373) (lf 9150639012831959007304) (lf 6778298373) (lf 6778298373)) (node (lf 12249052438445024641036) (lf 7674539170375017906196) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 206716307161176) (lf 1008916276754251848)))) (node (node (node (node (lf 1335429) (lf 1117004865827602439) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 1035947767908483158) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 7305703368091958116372) (lf 6376005711) (lf 6376005711)) (lf 15973728446)) (node (node (lf 253969) (lf 8486367050803601473564) (lf 253969) (lf 253969)) (node (lf 12819308723) (lf 828743704423596040) (lf 12819308723) (lf 12819308723)) (node (lf 6510288969) (lf 6272640667264605274138) (lf 6510288969) (lf 6510288969)) (lf 3309887)) (node (node (lf 5972877321) (lf 1117004865827602472) (lf 5972877321) (lf 5972877321)) (node (lf 106115691323553) (lf 792708307113869320) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 792723700276658212) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 14966579355) (lf 9150503900445091135552) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 7231844329804901122060) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690218) (lf 127556637884486) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 864793387331960843))) (node (node (node (lf 4630814725) (lf 1008926169741606919) (lf 4630814725) (lf 4630814725)) (node (lf 164929965735948) (lf 9150593986731289870426) (lf 164929965735948) (lf 164929965735948)) (node (lf 16040845519) (lf 828750302432985110) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 1695919) (lf 9150503880653881835548) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1044917586049024008) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 127553684307994) (lf 122060489244826) (lf 122060489244826)) (lf 3457353)) (node (node (lf 120409073885339) (lf 1117019159478976552) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 7674737322161552801800) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 7305703377987562766374) (lf 130307497435301) (lf 130307497435301)) (lf 3375485)) (node (node (lf 123708011454621) (lf 9150611986836148224064) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044945627757707400) (lf 1044931879968833548) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 999906875724726340) (lf 16040943791) (lf 16040943791)) (lf 1053944576715079738))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 909804098797781004) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 6494019608349008805910) (lf 941365585509941392) (lf 941365585509941392)) (lf 3490077)) (node (node (lf 10805715081) (lf 9150620974244193681436) (lf 10805715081) (lf 10805715081)) (node (lf 855786745484361882) (lf 8781370829800298774536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 7674638256163890004000) (lf 14967070927) (lf 14967070927)) (lf 3539291)) (node (node (lf 10478164982626875817996) (lf 8043699252721969889338) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543875) (lf 6124985642184786214924) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 792726998811541546) (lf 131407143526567) (lf 131407143526567)) (lf 85767678558219)) (node (node (lf 12013854883) (lf 8265123239698251857992) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478226456714) (lf 6272568606372032331796) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007667) (lf 1026926274868150283))) (node (node (node (lf 352267) (lf 1008892084880736284) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 5903588682303826657288) (lf 11879694480) (lf 11879694480)) (node (lf 1605780) (lf 891795195497594902) (lf 1605780) (lf 1605780)) (lf 3457325)) (node (node (lf 12013756563) (lf 1026926274868150312) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 7453232278088559411208) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 127554086961184) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 846763051944411276) (lf 8634103149472806371386) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821735768226848774) (lf 7453160222693544607756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 7674728336952530599984) (lf 1925227) (lf 1925227)) (lf 109960491499560)) (node (node (lf 125355399856260) (lf 1035940071327055948) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 6493974571253223391252) (lf 114912724082829) (lf 114912724082829)) (lf 2040040) (lf 1053952273028038728)))) (node (node (node (node (lf 1597575) (lf 119855827861590) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1035951066443415638) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 7674728321559367811092) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 1187975) (lf 8043681221830785957916) (lf 1187975) (lf 1187975)) (node (lf 12819308695) (lf 666607517547266056) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 7010528444612839030810) (lf 1794139) (lf 1794139)) (lf 3473729)) (node (node (lf 5972959241) (lf 126450683002920) (lf 5972959241) (lf 5972959241)) (node (lf 106115288670369) (lf 882806691161735176) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 127555698196516) (lf 195719848542276) (lf 195719848542276)) (lf 3359091)) (node (node (lf 1318945) (lf 1035933474257289280) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 720652912099065868) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726117) (lf 122058139484248) (lf 15906726117) (lf 15906726117)) (lf 918836587625283642))) (node (node (node (lf 13221568645) (lf 1026940571136852058) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 8634112174264247173210) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 1044923084546768918) (lf 6510223437) (lf 6510223437)) (lf 3211543)) (node (node (lf 2214731789) (lf 1035913683047989276) (lf 2214731789) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 6493947543058389352456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 7674584212968361459744) (lf 6241869901) (lf 6241869901)) (lf 3391821)) (node (node (lf 8043618172539944263818) (lf 864793388808405050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 7674755336560062316552) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 1044931881713664038) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473789)) (node (node (lf 1008911880453079196) (lf 8043699260418551283784) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979623499) (lf 882782498684698636) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449747505) (lf 1044949476047454278) (lf 7449747505) (lf 7449747505)) (lf 900825487650652224))) (node (node (node (lf 1122313) (lf 1117018060974129252) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 792721503602212896) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7231916392896497319958) (lf 1728595) (lf 1728595)) (lf 3227943)) (node (node (lf 14027071633) (lf 918836583665713192) (lf 14027071633) (lf 14027071633)) (node (lf 105565801365660) (lf 828752500516749320) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332690018385) (lf 7674728328156437577760) (lf 53332690018385) (lf 53332690018385)) (lf 3375457)) (node (node (lf 88521223397517) (lf 981886979388653626) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490495621) (lf 7010429357724455305228) (lf 13490495621) (lf 13490495621)) (node (lf 1044962122311188646) (lf 7305793452179133595690) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 1026906483658555403)) (node (node (lf 8338730055520019054755) (lf 9150566955237920948296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 7674521155976508391444) (lf 51132727140427) (lf 51132727140427)) (lf 1859795) (lf 1053947873035026443))) (node (node (node (lf 1400971) (lf 7379535384781250838556) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 6493884492663606050824) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 999881586957287446) (lf 47834326425623) (lf 47834326425623)) (lf 3391797)) (node (node (lf 10537312403) (lf 918844280247222312) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 1044926382142177288) (lf 1564847) (lf 1564847)) (node (lf 15101198496) (lf 7453232293481722200100) (lf 15101198496) (lf 15101198496)) (lf 3359083)) (node (node (lf 2080595991) (lf 7527172407557188288576) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 6125012663782550487052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355992209000575352874) (lf 936845485422542896) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 119852807553035)) (node (node (lf 10846892702916925472774) (lf 8486484170782192386124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323589) (lf 7674566191972782178324) (lf 130306155323589) (lf 130306155323589)) (lf 1007723) (lf 1117002666804314123)))) (node (node (node (node (lf 1335443) (lf 125353386082390) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422538) (lf 1053967664244621398) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448519) (lf 936830092259754004) (lf 14027448519) (lf 14027448519)) (lf 3514795)) (node (node (lf 1302667) (lf 8633977032190565351452) (lf 1302667) (lf 1302667)) (node (lf 104465954128038) (lf 6124994647185017716744) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584825608357357895706) (lf 8781415875692177211418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178821)) (node (node (lf 1269787) (lf 1035947767908483112) (lf 1269787) (lf 1269787)) (node (lf 869299194036617376) (lf 999900281473581064) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307766132963) (lf 891802892078989348) (lf 130307766132963) (lf 130307766132963)) (lf 3408249)) (node (node (lf 53330676293661) (lf 8412697187890150195264) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614601) (lf 828755799320117260) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 936853182003937342) (lf 1957999) (lf 1957999)) (lf 1008908577555300359))) (node (node (node (lf 11074183301) (lf 1117012563684425818) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 9150621011627589025888) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 6493992586751244533782) (lf 114912858317001) (lf 114912858317001)) (lf 3490073)) (node (node (lf 5435957257) (lf 8486484144393913319452) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 6051252706886319079432) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 6494001599448057430048) (lf 6241755165) (lf 6241755165)) (lf 3211601)) (node (node (lf 18143888236557) (lf 7527172404258653405242) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 1044949471886704648) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 7674737338654227218470) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9060401163)) (node (node (lf 1335331) (lf 8633995070778330677320) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 909804096448970764) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317522141232) (lf 999910174259609674) (lf 202317522141232) (lf 202317522141232)) (lf 105562176667712))) (node (node (node (lf 79174032212100) (lf 1117021358502264843) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 127554355683364) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8191147084731138834454) (lf 1728659) (lf 1728659)) (lf 3424553)) (node (node (lf 1812127763) (lf 1026922976333217832) (lf 1812127763) (lf 1812127763)) (node (lf 1432179320012783646) (lf 7674584199774221926408) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332555800609) (lf 891800693055733792) (lf 53332555800609) (lf 53332555800609)) (lf 3490145)) (node (node (lf 103914386186381) (lf 8265123232001670463546) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 7674512144379207122956) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 127554758049834) (lf 128108608659657) (lf 128108608659657)) (lf 1116978477548142603)) (node (node (lf 6778331173) (lf 9150593976835685220424) (lf 6778331173) (lf 6778331173)) (node (lf 44535388872717) (lf 6125012668180596998164) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495) (lf 109960223178824))) (node (node (node (lf 81000833945388945089052676) (lf 8412553052910864777244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 7674476113383164837896) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 6125039693076896153626) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522869)) (node (node (lf 5838725143) (lf 1026930672914726952) (lf 5838725143) (lf 5838725143)) (node (lf 175926223028272) (lf 7674611221371986198536) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1044926384021225508) (lf 7181492323) (lf 7181492323)) (lf 3506539)) (node (node (lf 6375596055) (lf 8412616123096857378880) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 7453178237092054122508) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 127555160703024) (lf 131407546245291) (lf 131407546245291)) (lf 125353654517800)) (node (node (lf 11745419427) (lf 8486511192379956658252) (lf 11745419427) (lf 11745419427)) (node (lf 1062963875027697860) (lf 7674584206371291693076) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 25502367836) (lf 981896878281670732))))))
set_option maxRecDepth 524288 in
private def p26961 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe34e867e8ce71a7433946638d3a198a328c69d0ca11b7e37086de8d9b1b8436646bb8dc21aea327c6e10c9d1bde38886fc8deb1c4437a46b98e221ae2357c7110d5d1bae38886ea8bab1cf42ea46ef8e7a1bda348c73d0ddd130634884c08d471a4435146d58daa1c1a369c7050da5184e39686128d431cb435045ff8e7617fa398c7390bfd1c5e39885fe8da31cdc2ff46158e6a17fa2eac7170ba9130636884c0800f185400346138c26001a395c04b0e553a9e2fc8ea69c6b01dc71a4e3180ee38c2134c07704d138a603b8e289bf7035c6fd43cb80f20f2a046c073011902260398088879b01e41e6420580a60812111c0770445086e03b821a843b01dc10e421f80ee087a6f2c0771bc9088603b82209bd301dc6f4437580aa0dd2033c04f00cd021e0398086811701cc045410380a2040a031c04f00c5375603a8dd4826b01d409a413380ea04ca1bbc05506ed0de602a83789c130cc47044e7f81a639fa76fc59b0c050cee282833a9dbb143c0124edb87f2113a76cc67b0cdf1c443374ed787f6180a76ac6030b3607b2042c0730109380e2778e029da700c406381bc9da31a3c16f4eb59d6a0b7a1bdc05506f53b3e06b844e8d1f1b5434746b38d221aca712c0351c49199633282169bcf01dc6f34631809e00d403140938c62024a766c0351bfd3b2e1d080629d930364763c42101613b1623c89e89d8702c400c81029d8309441394eb7819a05c2310ce750c41399e38a869d0d360c1a732c3271d6d07ee0fd80928e5708fc73243cf80f20f3a315c047012618ac395862100ba000473343d180f20f4275ec17900da3af275fc09d015e09ba75ec0df1cf53aee04e82728c6b18d40494eb9813202ac1374eb78ae20ef2733ce6703f11a96352872b0d3e0d0a75aceb501251c6639987190ba9196e01f80fa83f7196c0fd4eb58c621a36382868c9d6702ac13946438c72190a758c0e11d5f01440c9810285bb05e403682dc9d5b0144070818502051ab634886ac85bb0b74091868f0daa191a755c1c703d118b631680929d533a7c1834ea7896a1164262849c9ce302ac7384ea581c605c2751c261060d186e30d865e8d071ccc341437380aa107c19483729d43032c1354e9f8e421a5274ec5e91d3717fc38f87330e613a661ad85369d2f19ec330c7110cc1017e04c80a500bd3a5622a84e69d27099c17f47218e461c82319c63301253a4608282889d1f09e41444e8d835e0c72745c279050d398e0648e629d0f108c0584e7384f23a1a332c0931ce61992744c1c30a7a07f232bc71b0cad39ee02480931cf60402743c2871c1a0aca340c73d0d013a161438e819c9e17a2313c72d0c4d39b628c85d51cda1b9273cc72d0cc9196e73c86568ca706bc190462580963a0230cc173027e185e049807f0c561cac31246118d5a024c30c86348007194c32d86110c2e188435580028c5f18bc049400380060172741c65b0daa1aaa740c1c303f139fe01a8dfc80bf00cc02f4e7d80f2107405846398e3618e273dc6391cf31c6c317400380060db2731c07302c2398a322c7050c8939de1d384669cdf39bc32946418e5a190273ac72b0d4939ce396862c826f01d409b4e71813209aa737c72b0c4139b639e871683e701dc0f94e0780f2381a735c6170cb51be639986f89cd3093c065826e9ccf196c04986170c6507ce12a821e83d707ac00781f29ccb070c0fb4e6380720212032c04f00c939860298259038a0812387c5bb0c3b18743874e5f80aa0ca41bb4e5d8022008c0f44061806e0182397c72f0bfd396e068826e9cb310c41ff413980ea04e272bc42b09e138367068680839f073c0e885dc9c670b547194e558ac217ba729c4bd0336139a728c081080d0536090814c9c9f1c7c33bc7330ced393622d8e4b86a2119a724c45b08d139062ff84e91c821cc2723c2a90be5391670580249c87068c1804e418e661b6230dc61b0d29383639e86748cf30a2431fc5ff1c1a19e230fc61f0c7d38fe01f81ec8d8f1cf43634e3d835e13da360c73d0d8138ee16482cb0506087271cc64b1c6f1c8c33c4513803e00842894e3583aa095c10e4e33835602040b6426984aa086a0d0c26903420c1a718c253043938be2cd835b07fd38b62cc83c707fd38ae27284558e421c8c36d444d889a027422a4e29838e086a713c2e30591389602780d100bd37c61988df09c4701e4212833107a1388607080fa9c3f026404e84d29c3b064c2694e1b813a02b40da4e19870a2cd270bc05506e51aa6354863b8e0a18ea70ac5450bb9384e05180a90049384628e8e0f8bfe1ba4706c7230e69382e0e481cb0bb9382602a842506e5381e21383d09c0b10bc0584e03884238060c484d29bff033c0dec04f00bd06de0de8099036d37f602783a900c537ee277842108a537e602783a700c537de06a82709beb03546f9c31704e537c603c8425079537be03c832b1bdd018602780d3074a01826f7c3eb083a0f2a6f6c5ff05fe1cc439986929bd70b543014de98afe379e12b821e9bcb073410d4de38bf20edc2bb4de18bd214646efc71f0dcf1ccc3734ddd845a376e2ff866f0e221cda6ecc5f9096e0edc2504dd78886112c05845eb8bc2122c2f54dd581e204d26e9c45d08be00926e8c2650b81373e25a85f9098a116424d43e389760f8a6e6c2650459372e21a84391405) (q (ReplayFast.packedGroup 6 0x38a21b4c0df02ee0124316862f1cf6184c32b836903f93ed628e8ddf9bbe17a27d9c4fd0a353ec61328dec984f3d6c2ba4bdb8b762f5630e8724979f2f545e78107022a31ec2b88c52979f309c0878bcf0ae22f6a613cc0b0ae2309a7d7cb61021e2d1a7d6c5950b320f2a7d5c3d900fd048e0bb80df02453ea636f87309f4f01dc12a80b09f4b16642c74fa387f63e227d0c6130c453e7e28585dc9f3b0b647cdc213058d09d6065808884db09d404d826c9f3338dc34a4f9785c209f41634f9589f61462348c6910dc939b627d8e6c9f27038c0994f9186a211ba7c7c45b08cd3e3612b8e289f171b4430e85c09f1303340444f878ba2145a7c2c45b08d93e0e22d835b08d93e0639786ef0aed3dfe1aa846e9efb1bbc3344f7b8d0a38dc7474f798a0616327bbc1af06353dd61e384ac9ee7193c3984f71867a119a7b7c12f095d3d7e1a984068d7f1a8435f47d38fa60a227a8c33d0a2d3b9e07c846c908f141c2828024907319ac413c06b00de3d8a405c4bd1ea11f4e2e485e68f570f1c3c1c45b09591d66097874188b612ba15ac2b50d9619bc035806f0f051bfe038806f0aed0c0e74f8300857706b40d380b0856b1bfc42388270e8201a4036806f1dce0c0c7af88390576202c25f875908b612bc09787ab056a3b9c03487410dfe211c41383031ebe20e415d880b08b612b425f87590d0e19bc3e986030afa181a3e9c06b00de0b543e98f6384ca08ba15dc3c7057612c27afc06d00d601bc25c84b70eb2202c2cc8f6290b708bc3378686904f01b403884c3099220e441384a388b2128a181c85b0dfe211c038806f0c16181c16c859f04ba15dc2da870108461a6c34584f51ebe065c3e9826506050ad615a8f5385b2182a773cf531dce20e27b6c6bd0ce608c215dc60b031a181c12e85990b5a180c05882bb08923ccc0d684f49ed71bdc3684f6987ca3d9621884f09dcf1bfc42384c908b612bc256806d00de182c30382d904ba10a42da85850bba0b043d585fb1dce0ad27a9c06d00e2128422c88268dff1bfc036806b00de3d4c25e87591ec7180c16987ab04f20adc7b486869ea71bfc7b187d31eca1eac301806b00de3d4c3268f698cde1e0e11881dd0f053d962fd806d00de3d927b1c06d00de3d8c3d58f678bf63d9639782790d020ada7b1c6ff1ec30b443014f5f80da01bc16c82b505c61eaa7abc279056d214e0e3821c8dff3d7c37f8f571eba202c2cc859b10b63d3c4294f5d80e201ac7aa4f578d723d5c42985971ec13d5e35e867300d601bc7ae4f4f80e201bc7a746ff9ebe01c403586ff0dee1aec7ab85991ec3216c2fb86d09ebf01c4035806f0976202c2cc859b10b6214c27e85790e0219cc7aec23103be1e0a7adc7210df53d6674d85e69eaf202c7aac43707c93d46036806b1ea13d4e1698f53097a1d627a9c06d00d60b4c3ac8f51833e053a7a7c4fd0af13d3635c864c9e9701cc06480b09e9300340f44e339c660b54058807302d93d1e30083fe9e8b0abc16f4621879e0f44195840686db0db4310805c9d8f062406b8ec69e8714242c64f419ae235d41c78d6c9ae30e0c1c48d709e7f094479ec4230b693cee0c580e902653ce62538dd49e6f03446fcc0371bf13cd6071818302aa04ca77bc5971ded3cce099813701e212b2798c26f015e113a797c47302013cb60c881029e5703641374edd8a223b72794c49709a515362a685dc9e4f116c2594eb381aa3aca19ac33506661772332c06f04820abc3324f25849e0c2c78e4315862a180a791c41f06e93c866ff8185001a040a78fc18502053c7606c82729e0303547804f1b89de06ea78cc03f1e2f1bf478ac01f01f53c4e18b80d504e93c462cc85929e1f16646f54f0d8b5a181a785c0d10e753c2628185309e0f12d430a4f0584a209ba781c0ab03653c0618782729dff093c1394efd849e06547644e05832a381277dc42b06f5381612e8e049df310ac1bc4ef78a06164a77ac3291de710ac70b4ef184f20ac2777ce8b1c1a0ac26fec0d31bf93bb620f8e169dd715241bd4ee9819206ca396c0c90e593b9e340872e9dcb0ca470b4ee380460d8a770c6a107a60d1276bc32906f53b4600a81e898e700e40424c1d9c1607c25eacbd5020e04546394bd597aa043c60e4ecb86460db275ec69b0bfd3a26064816501093a0e2cc86029ce714b40f54e65819a0fe40444e198bfe1a6c180432d865e0cb42ee473d819e1cee01981bc8e731cc436f84e48e6f038402f81028e6b1aec398473381c2040a396ced7089d1c8e741836c8c8f3b4432341fb809607ea30cc0b70c31000e02680028e3701c47324717848a3af2388c04d1d111c1e02a8eca8e0b17ec73946fd807e07a2379c3911c310176023805c8aef17dc2bb45798bee15e22bac5f70ae915ce2fb8572894717e4251449f8bf2127a24dc5f90935048e036812283ef012c0fb412580da0492093c06d024d0db6026836c86d701341b5436f809a0dba0fec04b03f907e602581f88203012408043bb80e20eea03fc06b00fd0f8e21b83e2842f01bc10b43bd80e20ef2158c5fb056112862fc84a0893b17e424e42b78bf60ada15ac5fb05690ace2fd82b28dd31c8c37946c38e461b0a32fc7230cbd1b8639186e88d6f1ccc38b469d8e661ada335c7330cd519263998648800f1c6c003469b8d3a1a6a345c69d0d15) (ReplayFast.packedGroup 6 0xdb4537814115650db60a1813d14d900160f2851c80030014000836c8d4331c40858ce08c470d14350862295eb0aa42f848079c8e41fc84e880715ea317c2f780a5012e06ec0538009002a312c104820b210e07bc2b1907904e6334283fd09d100e029c052809700a6013c004801515e617bc72381bb159a41e42b18273161e07bc570820720fd42764038af51c8e029404b81bb2136029404b81bb009e2b34053907f08721f241398267161d426e02a8051070e31bc661c10b19bd317e2188055009e317c3bc480795ea10c402a804f100e1de43b9848118bf1db41d58351086e1dc2403ce4715ea10c4052809700aa013c0048015037631341d888070ac607bc62f8cc2900f10c402a804f07620eac2b18841086e0d444034c5f83c2025c053827300a2013c62f8ad5021e30fa62fc05500a2013c1058a9d18be2b6a84cc6770d263a8a61dc4751875425e0f087cc98bf11d462f509580aa014c0278aed19eb33d41068d2ea1270154029804f070a0e44576509188b6134a847c1e1186d351e1038209161d30de7ca8c359fee0a1a57ac0a51c8e025c0dd8051009e2bd46a38c37211e04345548c35155d423e61b804f159630d42f74c3780a2043c08b8c31186a30da6a3cd47211e33a461a8ceea11f01440858c75186a31e26a3c04f167630d45a14af59c8e029404b81bb15ea029c0278009002a07bc6618d47210e423c59d8acd20fe081c78e8b0ea11f014c02882090ef21d9c83f84eb18661b6437181070cee1a6c144830104ee423616c82a6a10f0144027908598862b840858cb89a8f029404b81bb1986002400a81ef210a351c843508b9512042454e5089841604545fe50878152029c0528097009e134c626845b1c9609cc2288d0d04162b7a842c779090a1dca6a3c209040e351a6becaa102122a326a3c0a9014e029404b804f09a6313422d8e4b04e611445864cc3801200540f78c4b15a2351c242877903c22102625c05300a2013c5798c4b0216330a61ac0a9012e30d26bcc05300a2013c6bc8a9f022a2f326bcc053009e043c0848a8a95a3014c028804f15a1351e004801503de014c028804f0ee6207c0f08ad195a2043c61d4c4d989a207424787de989b121424487e6986b158c2294af58be60aa461a805118ee2bd458880a5012e06ec0858cec986b2bd46268e471622014405280970376045c61a4c4d95ea043c588c05500a2013c5a08aad08ea2cca57ac05100a6013c5888d4715ea043c6264c5f84ce1efa588c7730be6182c5888c5f014e025c105820904e617bc00480151af23444833856303dd317e028830b0ee6082c6be810f18bd2c4630585f3009e2cf47928b110ee6099c15487bea1072c740868aa2985f04145514bf197e2042c0888bd097e32fc40838c2ea10306ec16a81b4a0ff1de40d18766a0fb081c589507b8cee0a2283cc7e703461eda83bc1dd15a941d6053809704e541ce17182d1063941c6029805105e209f4153506f84160824682506d80aa014c835c5010aad41a6004801503dd419e054809708a507e6053809704dd000e00181f8a0cb062c081506386460e041b55061848e07e2824c0312091417e0088017003a008c235cdd308d541762168374a0b702b404e81baa0b30cac1e55057894e04e257fc227043a2bfa82ac2d30c05414e24c8126a0a305dc06f8100a09f01240bf8632a09b0ce42ee504b847e07f2824c0c700c5411e1b0803f0a6d0c0e18185eca08b05747c950438362112427a504182da05c40718138a07f10a42c28339079940f615d84f4a0771b4437b8572a07304f418350378dee1b2a7cbc2d11f2d3b0e0288ec2a06b014c102801b016140ce38f86e70a2d40c60198064a05f15a42f7502d8ba20a2a815c4fd0a2d40a6173860aa04f409c37585190b8a17442f48e4f0515409e33d8725051640962e485e89d1b180474650238c0205b40b5803901113e367c6858ca0430f1c202500f8a02403a80fc6d10d720fa27c3ce370dc23e1c14443e389761cd41f1501d8b4213fc2b9434986920d64012501b807a023280cc6e10e19405e079828aa02b0d541d75013898613a2808cd55176a089c6b5500f8abe14c2806c2d90c11402e0ef851ca01310d42dc50079f52139a802c5fb1d39400e22284f69d0303cc7408e8ea003134c3064fff8e3e19dc7474ffd85123fee33f87290bcd3fe628c8ff78dd619ea7fac07300ea05ba7f6c2d500e601d47f64ff39c6e3a2a7f8cbe9027e2d3231fc63f1d153fbe38f86771d152f8610a8be097db01e403a84c909612f8603b8be11fde04fc0a08bec9fdf2f84039807716a204f45c54fed835e05b27f5c3b70ae53fa627e85189fcf01e403a8f269fcb01cc03a816c9fc7002c00d81e89fc3130c24e4fdf8a8617727eec6d10c3a16e27edc70f0da13f6636886eb0a2d2f86039807700ea2de4640814317c13f5e0058fd5803607ba7e9c6d10c3a16f27e8c5fb0d6d3f162fd8fc49f9f114c2014fcd84f219e25c0c143027a2e027e5c0a1012a09ba7e4c253039a08127e3c03d01113f1610a872f0d020ac27e1c1d303aa17727e0c5dd03aa0b326dfc1c504090dbe29e836e99cf13642718b3c99b7339c26b84e319b5339e6d784db19b133966738dbf09b63392673c4d709c6339a7dfc0d51f7b061c0584fbb81aa3ee60c480b09f6f10b41bc4e7b8496))) (q (q (ReplayFast.packedGroup 6 0xe2483f8ce895330df483380551532313484d8db29533130c02a8051009e2b245988ce7154e11cc40e43f7809e2d0a1f5c3871b890e5605380971be502de0fc8a99016e0e541fb83890706014438c83eb19b2042c63543eb953202dc1ca838907ee1c6402883eb19de20060858c7887d72a6405b839507120fdc02880151002317484e8c4307d629fe1158b7290032a6405b839507121c64400810b19a1200654c80b7072a0e2438c8c4b016e082c5828a988d43079414686259fee14721fbc3f707120e0c1be80a9014e025c00a860308f635c4227859907f608745db82271ab10fde1c48383070e0df400b8009002a37146d58d770c0642742948d2306c60ff41158bc2872b2a641ca80b700aa01441fb86250722043c636462580aa30941be80a7002e002400a8d8b1b660e346d2909d09ee347c38c86030a5237d41b18d7507fa42ba275c23f0c490fde05b805100aa0fdc6378395153213ac2778cc287ef02dc1ca8a9909d613bc02a805107ee1a8223dc0a9012e11ea1fbc0b7071e0e5454c84eb09de01541fb8cd500aa01440858c6887ef025c1be80a9089e2a6405b8015213a0fdc3018a7f10022b1c12f820b212929fe30180130012338402a805120ea043c62c44eb86fa02a404b80551b720e3c1c88da71b6a13cc38c84ea816f0e5454c837d00aa013c05b871714fe2cc45978b3507162c940278055002a427456d80a7002e002427b87190c0614a46fa836316120ff41158a7a94ff1c5c027837d014e005c004801514fe2cec5a1837f1652427457084f70e32180c2948df506c62c3c1fe822b150129fe38b804f06fa0e141c08b3f164e013c05380170012005427b87190c0614a46fa8363161a0ff42cc8aff14fd1c66009800902c603ea38bc055009e2c6458e8385163502de54c83950e32014402784ef016e2a8c58e810d158902de1be80a9012e02dc227430987022c2205bc39515321c6405b830887d7025c0048ffe86130fac0538097009e005418487170c0616641fd826f043a2a045958b0e8e2f013c570805315e6029c38b8b0f040e2c164008ac784ca1d9a400c01300123382184c4ef00aa01440278309154e0434564471786223c72184c051009e0e04552810d158d02de1fc8a9907ee02dc18485ef05550c267b0830914de0fae00a86fc8613013c3018311162502de1fb83f907d60e5454c871909de029402a805300a2013c00a909d10023d84537860306120c448228b0516122b9c5878ac315422c2c53b8ab708ea104c05b871696672a74570810d157d29be053804f002a086c5958a71044a29d2400ca9907ee004c004860310020b4c07d480187f20e5454c8719014e3c7400a909d09de013c400821b165601440278a8114de04345354b2b844e08ac5694b1f84ca1efa524c5a70c112006028804f161e2b0c0868aa08e33013c58f804f00aa2ccc5a0838116560e1459e8b1106fa02a4052809709e6124c41582a90366058c275c60308f70fdc22744779ff63a3a1cad09109d6201c426805500a60e541c38389214a42a44229079103a17842f3871f0e4a1b9c30e90a10ab6167c2dc439589d60e54403884d009e20742438b42872b42442758807109a2a64028804f21562aac524909f08ca42a4422881d08ee11ec2f3833d00aa014c38f87250dce1abc85083950ab617742d3827710921c6421a84fd10020d6c42050a986ce2072852c383070e0df4054809708a636aa848d0a50152029402a90ab1b72424423350a589d62a6402a804f002a42942189093215642a2858c0a5012e01540da8161215f08ac5de50a589d62a64054809706fa114c85250ad8b920a22855c4eb100e42ac42650a580aa014c02780151a7e429459750ab890e2072854cb31214b309484e90a5214d424e02a80531a82424c69f50a79a3e0e4468e4c259b6e0e446dd4c2398320e4460d4a99809e015454c8a9300a22f4c0878c1a980b0df48334a9995320e246128a9909d60df4611906707060e1c60b8c05190a2ffa602c053180a4296104877898472a641c483871846307c02884ef17b2042c5fc4a99809e2a641be90a5189a2a5a852c04f00a22a0c8528a87021a2a5a852c4ef21472a5c1c28a94a1430cf427c85210a2e2102275c4d509d5338616a80fa89d7201c670843909d60df40548097009e114c59d507d8a0214ca57bd07d15ed427e05480a5009e119c22d84d316820e0459550878ada15ac28085368ee308e402286331cd607da30cc06d0c3113ae21c837d210e0e243b885ed0e4e1b7c27580a9012e0144229907f821631d23b8d08707120e0c83f877108720df440380a9012e014c00a84531a8636ac84e8d2304121e2284ec52d1c7d421e4038ce108720df4843507986fa02a404b838920f1421e054809700aa427283fd07f210d42762298db2a10f201c67080551b7541fe1c4843906fa02a404b907988a637123b8c43906fa02a404b877108a63082834c67705191dc621c837d0152025c02a877108a630623b8c43906fa0e0c1c49067182e1dc4403856c9c57029404b81ba8ee3014c602880706b614b45ff82090f121dc42f684bb1c553ffe0b38084990b14b48344b919ffe32140a08b909fff050c09e8b7c99c31234240882a98e30c340dd4c5f8e3e2ace33b8286950b07847454a6d9ffe17b21b6c36d150e29a409f8a8486db) (ReplayFast.packedGroup 6 0x10c40cb80d7035206bc1f286bd0ca2052c3abc14f0eb5052e038806b0f3210c41f286bd0ce619441e9806d00de165c045884b01e6052c3ab8db983ca08c2425c06d00e201ac234846f1c9237546f78b7e90871e64038806b00de212c2cb884303ca08c433686690ce238dc36386bb07ce0cf46dc846d1be703cc1464db980da01c422b845b094220c26dac7210bd1369e0d784f490ab21543cc4d9b8aba17ba42ac5f700e201bc7c0807100d601bc6ed822f0b6e1b4435c83e48f3301c4035806f10aa165c2cd880d0bee3dac2bb85790b3e174430487991b13376c117479985b209943de8fc50f3121566c4806b00de20242cc88550bee366c11782650f9e3dac2fb806d00e201bc2bb85790b3e174439786810c120adc17187a89b3717dc6ed4d8980de01ac0f282310cda38dc33982870b9e17fa6c1c27d053d33d60f085188f330b8c3cc4ce78cd608ba670c2e30c1133662cf8cd585ce1822661c1df1f29321600f800d03dd31b671a82ce98d30f2c77b4c639eb6179a626c5030b2e14ca612cfad0b1d308e2e08c0f97aa17b2603c5db0545000e21482570b1216d2000c001000530160e1904a97a736446cd85711aa91bce280855287d70fac59f86f316850fae1f58c2481e303c482b4b41831e3e4a0a6c4b902992c7e2ee832d1633143401243bb864a0f541dd4aad839a38c2552c04303d912ae07884ab02711afe0aa8dd48d4b33d41058b188a1f166428783c50b1918460ee81e510e110f61c583df005a1034191843d0d4a418a21ec38b07be00b405c848506861afc21e447180da0134238817b0c22418a53fc06700ca02740088e1683f3177c27d90330bd102de29e9060808b011453f80b706fa2a941c48051070e31d41c18c6b18f207e462e8c0716e632141158c42954b0144027805315562a7c1c2838115522a9455781f91542301458f8aad08e2321454e82070ee52c7e028804f155613bc54cc113153529be26484f48c2f3ea4276447b857238a2022c0b7020e02dc084804487f30c1c27686df0d31011605b804507ef03cc2374045809e02dc0828acd181e03cc0528097008a06ec186805300a20da623481658bb60a9a022ca7f06fa02dc0798c0f009e041456683f907ee029400b8013001200540228317062606bc58786030a5239242348363026a176c1fe8e271daa29ba022c37d14fe013c05b80f3181e041456683f9167610341fb805315e6029c0528097008a005c00481b3027605943018df50a522c3c1b18239018a0f4c1fe8b1f150203fc035802b0c2d05962068053009e2bcc053801502ca05641698a81157a086c035802b01722c0411f81c306d10fe602780a5012e2f4c23d8b3920ce13bc3018b41153211e40d9815907f22af2607c0b7009e303c08381091639303e53f8051009e2a8c1c48c64980f02a404b8eda976f3a7c2f64a7f816e29fc0838bb697a739246f74bb780aa014408a8c6e965709941834b1b82ca180a58cc2091a112c5e0848aa694ff02dc027805500a22a9c0848b3094f714c453cc5d708d91cfe0048ed08e5b1404298471785a604d2239c67f05190fe62588499102d0e561ca8b19071e360a1cac38907022c5a18ac5e10bcd02de05b805300a2013c00a831507f20e5438b8473082e0fdc3968b0f16762aac57980c504720dfc23c8b290e7e42748278ae11cd61dc60e0820703ed1cb6261837d09e23132239c055009e130c0288b2f16622a9c26b847309e2207238bc05500a21c5c849872d072231b46b9847314f51cb602a8c250986014400a8db31aea31bc1c68da5213a429c27890b119851c5e0298051002a105c1f5838307120e1c6d58d4318ea35dc84e817f08f202f41058d230e7e07043b843f9862a0df4054809700a2005453c872d07060e2438b8bd918ba31ac63c909d1886113c1fc8a7e8e2f02dc396847906fa0c5453c8c0507060e2458d871714f6304a38bc47906fa130c564871714f635c258dc4c300a6301c58d8d3c8e5b02dc53c8c0509860df402a80510e5a31bc5e9838f15921c5c634472d816e0c5453c8c0509860df402a872d181e3d0458dcac90e2d1cb605b8a79180a130c1be80a9014e025c02a8015021e042c60d8cdf1592180c396844f177a166410e82271ab52c162f48a919c9e0a2253dc20b0ee529e66028a91062a02dc261837d0152029c04b804f001200545648a79161e113c301859907f608745828a8094f302dc548831509862b241be80a9014e025c02a804f001200542278a791612180c2cc83fb043a2c1453d4a79812e0df4054844f09862b2402783810e2e2c1c02780a700120054301859907f6087453c8b059daa2caa564c71909e52a4618a80b709860df402a8051009e2a345498a8f15062a5c23c8381152211ec58f80a9012e114c54cc603062613ca1cac055072a308c1c484db870e307a1cac055009e428c5494315816e0e5418a84db062241d218ac60109860df405480a7012e114c27983151e390e561be8055009e0e5426d8a9916322c741c08717162d2a6602a80511532362c0878c629533136c1be83830712361438bc47b0c05136e02a871709b60e241c38d9289b7362c1c88d8887ef013c1f583f7070a2cfa1cac0b709860e5427984da87d70e241f544db86fa419c54c8ac9189a01440278acd16762aac26d8aff88f22072564c051070e)) (q (ReplayFast.packedGroup 6 0xb22883c27d05e20b1a882c6b722071a4c183464b8c96054a880c59f0b750f9621b807d07c9001600290191ba143fe6928c4108f2347287ec265033232ca87dc4bd097622b287cc4290c0d31b663685c30b9e3ff287bc1d921e12ace2e88ab2a1eb07947dad02701e63ed4879c33d08dd3ed60f28fb5000a172461a482990520a22878cf5b0bd943be25e84b51181192e32586511c6e17fc876c5cf051143ae241848d139543a622c849aa1cf439c25b84b51405439e51784bb13f5439628685dca1c7116451250e1a1c228bc25c88caa1c312d425e88c2a1bf2ab416350d38bae434a4c5d0df131612dc4ce50df896a12ec4c450dd896a21b286dc889096a222a869c2010ab50a2e71b86e10516434c28d50d988b6119c724832b21af01041b148c78976231a636cf590c2a172463650d583ba24927d9d0b51f65434e19e88289ff33fe414650d1a1a222bc25d88caa1a312fc25e8a02a197432c25d84bd1151433e0798e48910b22144c584bf1115221625d84bd1109433625f886ea19727f425f88c4a193116c863c043007e11b2862c27d0bb93a6e74d821ca187040c15350c184fa0b3a6efcddf2055383e707902a9d37141c74d50bf8cfe42f62e48286a177007c10e50b786ce121c85b50b985ea182a85bc5e70e4a1bd429f50b59fee0a32859c69b1d4542c603d8232a15f3e6414650ad8bbe17a2855c03b01190b3616982cca09b0cdc826447388e617fa854c1e505190f9e03e83e69c4f0b4413e8e26a14f067c70c50a5883a0f32851c2f10c15428619884250799427e7078518a07717dc27e903aa13b02741e8509b89062842849cf5b0bcd424603c8dd308ce11a419580f7004941fe2629006a0f30f4420e8406a0cf066c30b506583362232830c02107a1415e1ae8ee6a0a7038c07d504f9e6a13ca3fac0450fe91ede02287b68fdf01143f7504ba10e14e252ac5e114a9411607982889d53111c05847099d52179a377c6ef0e1140ce19c83d09fff0bc43074ffb8a02156a7e6ce0d1de13efe2fd8fcc9f5b10a412b822300460f42631c5df18c640727d4c353201d3e060c580e902693de60ec85369edb035c2294c5f98be17b27b5c6b70c2a1c7c71b90ad0bd11cb62ae872c9ed31c2c2dc4f6589fa33d27aece3705192ede5db83069eb741a438f4f4d9f320c1a36bc6c70dad3d1600881ee9e5f060c18e4f1d83c2409a76dc0ab0375115622a85ec9dab3d5c7068e8a9da30d9c29f4e9b838e14da727c55b0aaa158470b4e35814e00926f2c44509e135761a985369a1719fc1444c6d9c6e0a22585c1d90519094e0e6825304452b7674d85ec94ab120c7ac4a53833e185a332c1790cc911c620b847094a3033c0334a4f84823d12525c5d918d921560bd905282ff05fc797436f88320dba38dc24f1f7d1c46209871a8487090c38843bb88160eea421c2511be9202e07490648e0f034438347fd85a2389a3d4c5971ef103c60c780f088f7095423d4799831e3ce23abc5871c691b761298de48d9712d425d87fc8d7f0f3c1e6845b065611b2000c53d00011af609784b0859b04bc25785db05991ad63ac83ce89eb01b40378f56893f10bc12b80b0829f053c56e820b1a15053e10382091615052e0a586b50d961ae435e865110aa01b403884c309ea1afc24f883b0eae1d6c0a786dd09861e641e9806d00d610dc27486d1032e294c5259023019a29523abc06d00d603d40a84735886e1392365c85500da01c426184f50d7e127c41d880b0f311afe42a879900da01c403586cb0d9e1ae43288f5d07ca210c21884f7032e06bc3ab46b582961cd42fc86bf02961cd435a84f510aa1e641e9860100e201ac03784a914a629845278a5101161ea406480cb05860c7235fc59700d601bc41a81e51eda1afa529c8550f3204bc26487a91eba210a39ac73514a3052c35fc07100d61e641f2843107ce0cf442a8f5d108601b403784f708de119c0c48e6308b61afc5bf858316f11f5e3eb85fe905303cc23647d78ce6209a27ac4f510aa1e643eb88270ce219bc35d8ed110173d740a747d789ea209c2cb885509861e6403680710cda19a433886730dc21b1c35d85ff093e3d742e58843099220d40f285188d6b01b4038806f14a6160c52844f590aa130c3cc806d00e21f5c2cb880b0cd219c436386bb093e3d743e3814f8992210a0a5c14b029e13d442a879900e201ac35a87a98d7a1ae433987a88d6b3d741f28f651085053e3cc807100d61ad47b4814f0b2e1af43398827101701ac0378db90f9d1ad60a7859710aa1e64035806f10863d7435e86731c9d053e42a87990eb61f5c0a788431eba3d34405414f8f3201b4038806b09e213cc218819707ca3d340a744f58eb221543cc83d30d6a210c27a88550d6a210c3cc807100d620ec2fc86d10d723da227ac06d00e201ac0378829086213d4303857d0afe2e840ab8c9a9053181c034806d00e201ac037857d0afe16bc2d68d5d1742326c7c480cd0252002405846b590aa1e647ae86b50d7a1b1c33988289da320ec74fc5f90da120a6035806f1052165c727c22f046209940f287ce905301c44148dcf1075052e42a814b108621543cc8f5d0d721af43398e310f511eb62fd86d08f531b442fd87ad0b2e1ea2718c2e30c151ea6035806f1b721ea2425c25f0639052e42a879900da01c403584f109e6) (ReplayFast.packedGroup 6 0x177c2f487290d36025c053827304ce014c69a8c6184ce0154028804f18c22c2462c8e2b02163332630c051009e14f46308b1502160c1a807c355201d492e2a89200949f05e45274fad8b123eb274cc59b1d3140862cc9020a11308248444f4d9e9a3a3a924c4b70c29491e303825d0c1549162188dd0a48700cc03152418b66182291fc12109393cfe79f860c9c73053471c8e8ea47b182412b91cf059603bc09a51a7a34e1ca291dc279247303d47fe5237863248d61288fba85d70bac17480b09d1b0ba430482511d1944c61689130982b3054919cb1d020e3192918c03700c948be01e804102d134562c786dd0ab52ece6b48d1504562eca916c07300f21012915c0c7011148a6282834f0a6138d60508e348fc3122c24987e0a44f0b540d78170a44b116c22f81389db7026c76d5223830604e289dc281027104ae012812b2275486e6958b4304123522617c2151ecd2fc610a822c958b2fc45628c2f151d484e1ad8406a41f0774907505f869e417a6a7cd4f12be12dc4a84d4f896a12ec4a74d018426484a5d1c07924352e665cc8d4f175a08a46874b99973208941158ba297332e641138d00a443092c10f521f849609442c74e658a0614cc7329185808614c20e4c5d90392461290ec18d02713d2600f8f48a4370cac0124bd9a4322fe454b810b17b148665668aab022230ca566c105020e2b3290bc3370795485623685db08be374c0e28f2d85463cb414f52138b3e163a908c2590409483e7498f991d1535be5868d6f070635ca709c463025a384c906d15f0965384e25684af079a04b4709506f88f22712679cb350bb92ba60d18ea295af2ba456b906f19e53f1613c8fc4a2671244899520b83ba083a904c1dd1d15481e151920581da17726a9cd691a2a08946a94e658a06164c7558532966b09fc59a4d2d807a3992574cae91a592cd61408024955f2abc23c8b34a40701143b6520184b608128ffcd5f1b420abc65751f1a3e244aa574c20d040e2ba269ccb211ad6082c69c51fd9ba6009407b8468a3f7176c14f51f982222c0a696cd2d20de2c0a8fbc0e501ce17728fac55d0aad47ce140829ea3e306240b54665838619928f7d17f0b7d47b6834870aa3d710e421b89b6a3d311841e651e784a218228f2c1e51ff1188621583b0877f100c31083bf1c0d478e1f68602a3bf39348ef51e18bb6119a312c625050d477e1a884451c9611bc22e84f709e205848eece070801476e09784b2a3b311741a58466a3af13c427b84cb0575475617886089edf13247b74ed18b423b427b4c6e71ed145be8b7872ea3a70b4c17a8129059147461a0900aa39f0bcc89082c6a39b112422080b0a397122c50a51c9832e01ec0b84dd985a604bc8844b198bee12dc6ec450b8a162c628e3c12f059147161a5846ca1e703cc87951afa35e3a9a8e1c2651ba21384183451b8dc238dc146828701e6174428d846ca1bf0bc486f51c18cd61a4a8dfc4c30b3e183a8dec1a3159a041c61951bba2de19d28dcc263236f016c10850df84fa437c6c151b58dda1b9c34d870b201b0bfc80685baa367242c25b891aa363447430551af823e05aa8d6c4370c2d46ae1329152a3531a4c595451b867a146a8d3c69b1655469625a86789c1f17dc70751a384ca36228d0c1a31e99467e0f28c35986a3fa28cec1e52337185471b86e123330a1c2e88518a32f10e40d182651ccf399c2e0519584ca37448c9d17f05fd406680c85c0a2033ec435b82d90e1644043044a338bf217dc51951918c12463e217860aa0ff12d483f518d884e134a8c5c429209a0f42754c43f1d5140de81b85729e4f04bc7935189866a0dea8c3c2630b7d4616298804303d142de2f090b6a307158c2f751818872308a8bfc61d0d2d45f62cf917b8986181a800c0af04ae40028bcc71309c940362cf900c9cb30ed472c517784ca098c47550b3a16617fa8bac2630b7545ce1318c22a2e309947ed4fd384ca3f4a8b7c6c7093945b62fc85f713f11c4e36f87129ea7130c7a9516ba2a245a601e816ea2cf2ab48b2c295058d458e13285baa2c3099413188ec9c770b8c71d515f884e0f328aecdcd22b70774491515983ba24c28abc5010a69453e169914ea2ab130c305515383460c1a8a7d109025204ac8a7515182d605bc0648088a29f3e5c55690c2a29b17e42fb8a2ca29714042ee51498b9e0a1a613cc270bd1020e2cd801101060d7c83c514784c63e2a8a2c26304593f3e0398079012a028c7e750b789fe168485b5143850a0b1a8a0c0f708d944fe1e790f9884e43e289ec4ff0b4215d2858d0b1080d44ee16482cb00ee0a1289cc07500ee0b2a89bc42f1c0144d604a809f03763f9288fc2d3221204ac88f51338916124c4e2511f85a6442488f812902050a16141828500491cd625d87349c770b2c03b8e3aa25b0a2433b912ca2630b8c18d512f88723742896c6931c8544ae0b5816f019206ea894c5f90bee28ea83cd0790809449e20280cd08a54496125821ca247099417f4e3b85c638ec165912184ae182288fc27d05e2437c153511d89a610bc304511b815e134a88cc2c70eae17726ecc72f0d8e376288bc43709761ce288ac0f318d93e6e37b8f9aa22706ac18e50c385c209f4861511183ba0a1a7cdc57504fa3e6a887c42d1c2d3ea62cd8fa8a21b166c82a510b9c1607a2884c27d05e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c5f08786900b166c4024c6d842a01e4039807700ea01f45d08b79076e04843d747878f0e496c3bf483381ea31b2402c35b24591ffe4198805096a1ffa419c4b7097620ca882c5e50555429e2619028a06f131439c4ff1876e40dc24d43e980fa0fa25f7c4bd214d2fa60cc80f517dd2f767f88bdc970f2e1c63e814117d12f9622c849c972312f42fd8b89833e441253bc141171129d65c88be494e329d49328a71044a29da932c22704522b52529c4bd14a5498e04a800b03792be603b807505e24302569c07700ea0b441654a7594ea2b4c1158af88aa714242a94a7986b629e474c52618bee377e25f86b69a1740ac6ef86ed0b92342a622c02108c212cc62284aca4bf497c4af84bd10f5497e25c84b510f9436e86d84bd0972267292ec4bb097e21f292dc07700f23bda877d0ef119212e45165259897a1ada2a0c1f50a8143560f290d4a4af17441435255825e389a708c51d0dda19fc8a48e10a4a706bc279469f9cea1a7a15bc279042a0ada91bc21903d9309e27f85a1184d44c617191910c1618241689130858b0b143cc9118a26348dc8984eef84f23bba928c337094a0f42927d1f70049493614f82a30322481c0814b4189662d0425645538b4e154a68ecadf07123472771c00f1dc548fe01c802501ee023291ac1e11f6948ce2cd835b0a6148ae15592198b4e335280cc35b08cd34de217923499ff169c3034af7a0321472572c42f084e3d0a553c5a70aa901360268af715c90136026820b0412344a026ccff041a34da024c0470092013455351f58c0205b277ec6071dfa1822018c0312455188e01d8f888a73010423343258b3614e205ac143027a2dda000c419000100a6014832507b6188c05a805ca31f463c2da51bd84ae088a896c41f06f1320e175860a971f13c406b84f296f72dec0a0813d171d2dee5bd814319052f965f28b5a97bf2f7c5a74beb8022018a5f1cbe3027e2fca5f2cbf5027e2f925efcbdf027e2faa841c1e5125931966329082a25744ac08b810b18b944ae8968aa08f4f44ac08b87a6a25b0434587512b95c2043454e4c65822e042c6325095839e0812842cc5d15420e2462c506d8136113a833d1f701f5382e7058e3ea0170b540b64ffb9f86086a7d0c427095241627b4c42720b12a0e0868a829d4f064c234845f020538ae0cb84f29b2f07342a582049b1b3f0c1344cdf8bca15b22a3c2910a8e177263bc099015a113a638c3b50959319e0cb84f6988b063c0994c4380de01b45bc4bbb882210645dd46a38d4618a2619c03503d12e8e895818502d5109606781ba86631094198837a87c30f8411947978656457a2d2c5970f2d106e20d85a496230f1c2594aff899212ba480c4b9247d215e2eb84af09660ce48af484d884e0f2a420cdd308cd078e0f18e8a905712e435b482580862e8a40fc5fb20cd204648085a112051ec606784f686d7104c193836a8f37087c10d81d50b191e5e281858e8ec3210434947598ef21d643b0882b092217b438f86770f3603cc3cb479b8eb21d84415879b055602a405290291c92134a3cdc779092217b438f867700a2013c91987979d1e41c43cd47618ef21d6402287df100e1e5c261860b00a2013c00480150be6460c3b0881f0ee607bc0f090848f4f042c62147978986181c2cf84d70bde460c2b0881f0ee6209427d8f6919e91d86052809718e11d663bc80a9014a025c3ac84c309a6201c3b081bb00a2013c242921908b641c424287970fb21ec43fa81a31d1e392c33e88110dbe12ec2734797890a01142f58c450e4e1b7c3c687910346392c3cb84e68ec31d6426180a50152134c403907100a6014417382a70bb601143d387610f211e9e3bc87a70fea1e244268f8e8f4f1de42428afe8ec3014c028907105ce1ec415387610bd609dc38f86e70cee20a419e835520161e9a426c5fb06a20d5440888570976078431f4759909a2c448148779090a1314052809700a2013c009800903762f6407d8c3303461e343ac87c4986701540288c3296231de424280a5012e0154028804f162240a40dd9219188a1f640d18c33986611e466f4c458bc211da588c60b05b22c4472385ef04f21edc8c185610ece1f3484b8c370fa12c4613c8779014a025c028804f05f644b40dd91bc95ff17848678476909b1de4052809700a212144268b1118ee042c67681bb061a182a426c05500a2319c6cb84751b19212625d86b6908b04bc16982c890831a0c3f3479789761e5a40ec1211d4d1f9e13c82b28f433e8402e47798f421de23e4c05500a601442ab85d9054d1e8642280450fce20742af884103c21f2442487a11fd11f2642285a70f91207657f884d108a0154029855720da1424420881d10912bfe02287e7108a01540288009002a201c6308561108207bc0f08c4515fe3482697c25f03b2081c84a4c618a02015402991f4908b31844268845008a1f9c8c1884109f6078467a87a18dda19fc74590710f41318642285df0bd21c7c33b907124121e823e4ccd500a601543e48ffb0ab6142442488410ab201143f38561109a207602287e70bae02a404b8055009e207472585e108a2377c19e83aa8f931f2404b80a704e621146978e2b109a177c2f487290d363182697cd2f109a38ae8bd88069a5f025c053827300a61f2413380551a5e01446238e2b08ea2072715c7c9108a) (ReplayFast.packedGroup 6 0x12c0748b4904ba2d5c12b8b51055e070c1288b5325020004057806d046a037401086550cae39e4320862f042e049c209856f017d023e02c8b6701da03ac1224059800202440748b4900da03b40758235011e2d4c125824d16a22d3c0b98059048629a45b280931c2a2d6a049cb4f0096106431680bb012501660b986550122023c5a9824d169e012c0748b4904962d440e1800100da08d420a862d02f22d6c05b824300b229a20bcc091015e00841bd417381d22d24048808f16a6093c5ab824b16a20abc1268b4f03860004057823501ba008473c8641042e049c2b78571017f125c1e88b5c811f023c8288b4e811f1c8c010808f082210645af8b5b250a2d92047d281001a023c53485b716ca37f45af408f800203a45a4806d046a02440578021011e2d6c29e81fa811f0dec70b853b06fa18aa000c091015e026c0748b4901da03ac11a802100260064047817b02e605e45b18b4b16ae3814355871b04b22d9c5348b53169e082c05f8b5b24ea000205fc37b0bba15145b240939e262d2a048c09116ae0a5c5aa4091a0a22d3c02580e9169201b411a80dd003e05e404880bf012619140e08409085a10bc214863516b62d8c5ae86b30932215419382af033a0ef20e0c09101da03ac1228021012202fc0748b4920a22d3c07580ed0382024c346801f047e08745278b50847f012c2b785dd0b0e19945a841fda4da2d6a0e0d26d16b608fc2098b5c8127024405f80e9169205e48288b4f009601b407680eb046a024c0e0840d08162d6c5ae854d0661070601080eb01da02440748b4902f201b411a9051169e012c05f80930032004c0618409016207f45b18659003e2d7c76480d316a629a410581c116b6104c5ae823f0a7613ac5a88589043908fe2da85850bb907f6207841716b607062a6927920b902fe0098019018602cc05f80b108462d7a048c0e9169205e48288b4f046a03740098019003e030c5b381c1016602fc0588b5f083e108420e8b5b16c62d7429e849901221c0c358841b0e2206762b7821d16a1024605f8b5f08422d8c20e8b5d0932024432286d3024a131c09d84d5033a386c5a541c196ce08fc0748b4900da08d40bc9051169e012c20a86350d6618cc36a8e6b004207045b181fd0a7a2d6c5b2833106ee4a145ae839916be12641dd8b5883fb41445a78235003e106c2b7821d180a2d420e0c41500423bec5ad9051169e14f402580e9169201b411a81790c6639ac07680eb001a007c60281fd03f617745a881c10e4608745a68b530a0648dc73d44158832105493e423f96ce03a45a4817905b241445a7804b00da03b4075823501ba008400f85dd0a1208745a881c3055e08fc10b857116ba199c0498645024e125c703860e8ccf00840098019018610242088419079a2d7c5ad8ea91dd908fe036823501ba199c73c86450c5a049c20c8415092e2d6c7118b5c846b08fc11a8b6704922eea354c1010d520daa11ac23f046a007c8314b618a9e1772123caad059d09167ef8b64847f2d3c1228b5704722d4c0618019046a08fc93b8a6900261c6c5a5811716c108fe5a7824716ce08fc5a88235003e16b410e5285873a3bb2869c27f21a6439293fc251016209cc2179028a40b030c0814e8784a23a1a789cf1316a911c606980668187030c5a5847116ae0644790d205168d11c60618b4b240a2d1c0c9847116c5030e3558f20817f02fc061927ea5073f0c1115281818202f493fcb4b0d5629a25ddcbbb16ad3c867908a68a4f71aac5a59205821a2d82831d27b040911c65b08f2114d21aac5a5810d168e2d542388299169d11c65b08f2114d21aac5a5810d168e062c5a48099048a2d9408b8a691bf22d6403383a107522d6c5af80c308e13c865b08faf022e06145a54e25866611b2612c4a5184a49426ffc1bd14d1365e12d842d0b691aae5b2928116b638945b3920516c21aac20b840d16c62d7c1d48dfa8d57033c6fc8b591bfe2d3c7128b671b2e3c8483186ab1cd63b3493f8b4ca5030e84528527f838207dc103920596aa210c5a94e6f81d6481202ece6f00b949f65ae833116b549ee2a58b64a4f32d7c1ce8b64a4ef013c06880b0a4eb0e245b0527381d2040a79bc3a72461365e11a8237047208f45a88b4f1b2e2d9a6ffce2516ce096c2a58205001e37fa712ce2524e62d4a712cf3716b210647908b6120c61aac7358e25169a49dc1269274a4ef2d3c123853d038207f2939c0cf00ce0ea493952759bee0c5c5aa52738b6e2d7a790d2731e422d1a939c47516c1414614c8b549ef7109c9284bbb852a2d52391c20704162d945a68a690b6e39fc5af40c5818a091c10583870001090e5b2926706fa3cdc5ac83a107522d6c5dd853d06461c8c12147e79ef61f9a321d0510c86048a938ce931f324442594d27116520e1c6d5527186fe0e0c59d526f8bee49ba271c4e309ae32ea5e4c10f022a045c5e44b6996d208a41128b6c96d32da41138c3ea4df17e42fd8962a49710b4925855100460dea936c42d06f50fe625e83f8a4d749ac0d1819b10c949ae476819910dd03be0778132a487034c921526983ca23ba031c03700c5499e0688066a4cb16242014fe188b23f823b0c76105fd468e03e82152345192e03e864a97c312ec8d647af8bf617dc3d744ed886e13b23c3c07900ee01d416785db09651d0e039807502d2)) (q (ReplayFast.packedGroup 6 0x3fe62ee8fef894a109c90b441b853e106c09c40c387aa030a7dec46308c20092619c1c518653eee13288f49f5700ac0a08faa9f7313dc0c484f08183182c27980c109e1309e2ef8c2699e312ec866449f821e33c220dc41b059d0b0603b849e81df063416080ee88a7026405684529f5f3fbc2f34f9b9d5e0a9a7bbc04f0066493a69bc5d70b0212ca317c6091a6e182a11bc06f046e18ba7b9d133090a277a7aac2e301b93a5e74b82109e4344cc4e6848f14353c6e0ec8e8a9e2707843124f118992182a784c2f724813c0e388855a9ddb40642eb8e9886a731341a9856a882f180420b4ed7886e1702765c8991d8b12e44e74ea98b4e3d0a74ac0f511053a1e2af907c9c871b6434981a31c863d4c2734e7b8a06177273cc353011d39ae21483ca9caf2f240898a829c8b107c72b4e3b803203ea0c2c4f3030a2e3a2d5c5ab1e85301e09091bb1d1d09661228259180d2e3e5c781b309e51f4e18086930d2a19dc39087d29c5b254425e8878986b17645a44c2984f2078461a4ab5990230a40858ab49c4b48041534e1b8a6e0e6429949ab8ffa26ac0cc88c89c27220c0d188989c0f40fc2564e058bb64a0a6ffc4bd0cf12d362848b4c8183035c0604c45968e447a2b7c2810add0f0e1e18c449bfb0b548894ddb83123c6a658c01f196132960558ca49b4713541df4d978aa2365a6c0c0d91d812a9e2848aa6810f05840434d558b2e3c22621c06b18853546179923c82570b4c0954cbf8502481a1f2c4bd07c932c60068e12994b0ba48004acd82122b32627c4bb1ea930f626890b8982b09fc8724c05865238921ddc4a907752f6e01f8e44965309347dd4b2781f601047c74b25807e00940f8834f108108f611e8b2907120e141c08b26847b08f4592838f07162cba592cda307222c9211ec23d1b492f4607c80f70a152eee2cd844511230d4c1ff47fd8336068c44844558922115472943f9833e0fe2276c4bb09d9129e2ed8e31094e1ff25d2c2d11c750c5674a831496d319bc11943b187663b5c1d84b678402075a5b2cf8909ed2d8e08180e101da11a25afc4b9024245ba5aecdd1165610c46334b5b97b617a25acc5011d31030621180c096af0bdc304423d847a36ca5aac4c90c0d2d4e0e585231c7d2d460f28c36969f01f425f8ddb04652d362d386dd0b29088e284850d0445058e0b18313036d1c5e38b8b6916d5035606a81ba969742d47ca4b4985420a8c12c909486330c643054b478b324152560c2e3063238c255fc4bb086e3e2a107c65d0d26083c17f81f52119023e2cb808e954707848cd4a8f8b3e16dc809860e8d47187433d4343805a0d0c351807e94d307942b84a4f83ca1b9c33b919890ab06742eb8b109037042c0868a808c4b09e4312417b8a0606742cd808f2042071c01d817a902f132c395c5b10c0d1c8e1a9832486330c6c18c8d370c111c5e03d8b69187a08ac6274711866a385a381c09b1e051b5e4a281a312651b560b6803902d51b4e01f803b02dd06e604a809f03711ace30a85cb0a2d05367b9814c8d63038c09a46ab99c60f6c5ca4087819200e4043468d83c23fe224dc4e70dae126a333c4351ccd1996288819c8caf195c3328ac3041232fa332c20d040e2b0232bccb3157e082c6584645858603c231ac03500c918ae42385348b0b10dc2dc45718dce19dc81685188adf389c7cb82e101d23f24153454d86ba11b2275c5cb1bc1104e0cc80f51e990efe1df85e10b92182416c82f105ce255c4c8841309d6283413382ff0d261a0c15882130b4a085450844eba46a104a263c5ed0232187c393440f9b0235541578ca4877f17842078415077e282a23bd1930b75106607a8678882f101c201832b07a10efe2cf85b30b62105c20c85e1102e206c4e183bf0c0a0be45c780b0877f182c26685e1102e206c6eb8a110b86171427b8f4b057622c41df8601098e27a425f84770da23e6c4ab44c79c960d44928840088ef170c25f91a2877f178450885c3201e0efc50689e9097e3f7481d83d51c1d10662f088171036270c4c89029099a02c46eb81b109ed105e2f08a110832167c2f0899108ee124c2f0841712ad11de1738e271f2e09f4405841d955a0a9a20cc59f0832124c2f6441b8e2e0b1a20cc7250c3a458a20bc5c50bda1c7c37c82150ae910562f085df141d104e2f08910881f17842ef85a7141d102e010801101f5102603c84271f7102fe05f8baf173608945d243ef8c020c621dec445080d0eee0c7918c864f063c09c429f84fa44ea125cc1504962f4408a8aa28497043c0848a8e848b176c1504243a402163a11fc2d51eed08f6594838d166108d628485030ac9085e40582a083fb3b6414341fb8b4216e20e1c59f0b4907060798476833b0f1c788417b810a026c0668e2d043905e6066808482e7176414f40eb90164302060c25d1f7902de06080b681bb0b5418e40c389323b1205fc0bf1aa208a468940bf8456089c68140bb87de3e2400890a480b30f042cc8f42800301640004037806e06f205bc23d0c5d01663558b4b00b23c82049c3a908e10246206837f1d95023e2818536800329a400080c302063eba02cc0012409012e06c8e86800300045a3927b1f5e29a2000c02100b22d9c04781fd012201645b3825b169e000412b8b51001a026c1288b530e56082c6ff4001812201645b3825b169e) (ReplayFast.packedGroup 6 0x250c4a084c9128a130c13989330bee252c180894d0bfa17342e185cb0b3e169c3028949090a139c36d86c30dd211f407e82a90a820a92139c27306de17ec4a285fd1c8612144a0436f8bf217ec4a185cf0cee433c14443018bf217ec4a185cf0b8609cc4a28491219e3ff2139c0090bf217ec4a184c90f2a09ae0608b548307488c0b840a7897245ba02ac59b080d014e264897c80a3060c0aa81b2809f08042aa40178bce2f5480440159cde040a004c015002e0aa400440158be60022009c4ff1da100263ac8009002e014c0288013062e0c3c1524013802a1e24004825f09ee10c4611848b0ee500260538009002a1e2402a804f075e0cf41aa877d03f21e0418087c8801300243ac836f002d002613580150026002407d9203074611ba135c015014e09cc13543f786aa023a180c2e7002d09ce02a804f075643d41aa877c84d700543c440a7802a480a022c2d50ca5005600a87f5008a00543ef85eb0e3e19dc83892090f21005600a8758812f166c4484015802e09cc053809704de00541b7875c802b09ac079801521ea3dfc3aa401581e6005400481e9014e025c1378017035e0c02135c0a7012e09bc00b836f002a00240f4801301f60774135436f835e0b9c06e430180a6013c32b805122561e9c5ec82071af109ce053809704de04ec0098009002a07a407d81dd01ea09ae029804f17f62a241058bfc829f300c546820917f902960a78cf71a6208345774017802e0294139804f04d62b843bc9075161d09ae1358273041641d43e6426b814a09cc0538053189633ec6fb87791a69029613980a704d6005c6fb80a50f9a082c1068ad0814b029c1358273002e37dc0298051009e0294550821d953e081c54e40a5814e09ac0528017043a37dc04b81b302c2014c027830115ce29cc1158ad08603029c1358273014a005c10e8df7012e06cc0b08155027601540278301040e2c2455b847501be05dc0278055161209cc02281010c861aa431b863d055a053c32086ad024a0dbc24b8b151f5a29c2180c0a704d609cc00b8df707ee013c1338ad4843b09cc0538051009e35e41808df7043a081c8454301822a043c1048bca843b01440278d7c802f005400b800903de1f1410e830084d7005c3e2830100a2013c00a871904d6395c3df4719a0ea09cc0298051009e1bf632b912b022e04343d38207153d09ae71f821d8ac60aaa00bc27307ee029c04b8051009e09ac130912b002e07b65618c2d021e334200bc1ed04e60fdc1308097014e09ac052804f002a06cc00b86fd0e3205843e68a71043a1f462cb86028f9b09cc02987cd021e343c1048d348f9b014c0288c3f0e7f082462341ed84e60fdc1308097014e09ac0228051009e002400a81ed0fd2077c56a8c3f021e343a00bc0a5012e06cc053826b00a2013c00480150e7e005c1698e89043602a65388b99021e1c5a00bc73f0602025c053826b015201440278017001200541558c610c06166c2cb8089079a08742da87ef179e29c23e2c015001209cc029804f012e029c13581e900991ede2d091628edb125c1e542738f8a011413987810f6e1e242b0876c8f8b17bc3db87888f7f01440278bc9153604245434273a4061f143be84fb014e025c13983f700aa01440278ac70f7e44ac733869308621b9c7a883aa8f8b1edc02287c50eda158c3c447c5a406015402790148f7f0fdc028804f04ca44ac59547b7a20a0c023c6cf8902d11de6029804f041a081c57946e58bbe1b923b3c6e70cee495c67a46e58b422d6a2eac5f924910c562418314898f13ec8da851886030fdc028804f049603cc632805300260c0414482771e590c0602980510cee1a4c18082d905490fde1fb87b686132c1c1848b0e87ef0fdc053809700a6013c0048015098e1f642f885630ece09cc0f78ad6898f131c3e883f7014e025c029804f0ece09cc8568ad70e3e076433b878c898f131c1fb80a7012e014c027876704e634e2263c0a7012e002400a855f0ece09cc0f783f700a6013c56b43f78ece0aac3df87b707ee201c8c187cd1caa1f44053809704e6178c26384c90f8a17e422c84fb19ea1b942ea82790ef1131e3db918300a6013c004801503de425c6888ae3041633f21fbc7b707ee1f643b384c723061f32263c4c70fa213ec28a909719ea1bb433f878d9d161de6838878c898f1edc1fb8e550fb10fde26183f70fa22abc3ea84c70ef12abe02a80530f7714243d5c5a70ab51de61fb87d10f6e1de42af87cd0ece13f43df805300a2013c2f08de116b608341038d2f08f22a7a3bcc3f70fa201540298051009e156483585570b3e1f3427c87bf0bc22abc6f08b5b041a1d9a1fbc4c307ee131e2cf860687ef1efc245853b014e02a48bd85b50bbe17a4392861d0dea130c3db87ab0ef20fdc23c853f09f61f342cb860315923dfa1fbc7b700a231e427984f1032e0e8c1fb84c68f57029c05485b50986161426287bb0f561f125cac20d15e52e1e02091688317116c6ea40e99e7603a40c590c295830b441719139158108d611a85a70c0e3bcc2ad4b758b1a164c12b8ffa94f70954702469f887210dc49f43df8b360d6c53d4143a3ee11945ed413f82862f7209ec13d028204fc5fb413d800204f45ca4143970e050c09e8b74868b36c46dd837f1b8900b61ef802d06fe0c8c048869f06892dfe035807116fd))) (q (q (ReplayFast.packedGroup 6 0x167c30446ef842a168489e86ef22c51b5e58883c70b321aa609686a916e9194e13889450dae1de425a89430a37116c0f28b2b0a361a520fcc7eb03f2194c49987b90182132c2668b63205e3c2452b88e5057640c40f081eb04da1e9c1318cb28ca7194c2668b630fd62a440f5826d13ca176c5d18a5701e640c413281e515aa045c7a64ba391aa07841338a4f041d2a463f581eb04da09940f28d0e94af11bc19e862583ca18924f2c7eb08d2119c079833d0d41194e303865309e51fae0fc897f0fd627640d1894716561a4c33b920911fd1fae3f580c1099613345b1902f1e1223fc3f480b104ce10c452b80d32256399a0fcc1f90ff243d43f5477d970e0d8a23ec3c70ef907e65fe81f9098611f413889e508b6139c548898513be2e8c4eb4a9189ce311a4f2c47d08d203cc4f2894d130a277c0d187551e99279623e84e708fa2ff423480f901e6119c4f28363065a09dc5484ba3834612d480341f988fa139c5fe847d174607e44f2c0f304e2279422d8c47129a277c4eb82792349279607c80f708ce0d2c5608aaf03ca27920fcce4908de0cf4303827103f226144e689df13ae30b60d1907e97472ff423e8ba301e630b486c8782985b09c46168c36974739242378c37067a181c0fcc1f90b4e2e8a5fec47d13c22764248847d17f9311e2f68a4f0e3d2a4654885ec986f09c44c289c113be439c0d191ac985b2b745368d4e83f309c456e81f91807276c25a89d297fb27844bf89d90bda068c8d34bed9bce07cc30749e59f6a25344f28279186d2e8e13885ed15ba1c7c373902b13ba12d44ea475990162e8a23ec56d08fa0aac0f581e51a2d1c762eb85db1e051b067fa8469057648940b540c18182181a2b7cbcb05763adc058447d928e27844bf8279138e17842f5848b0e3e1c7439486770d821a6c2b782d90c16130c26489d108b211f47488b2a8adf1d6417f41358286389c814856f099a04d25eec2e3223a38c25edd25317b613dc265906c97b7494c3f484cd14ad050e2648e30801300240a1446b801211aa160c00905812f560048fbc818300240604bd180122f6a317c0090c5d2ca60048b28979f00245e8431980120c62592c009164918ae004862a881300242044bcb801240f2285c0090a152cd60048e7c904b0024412404b8012012a58fc00924fd2c560048cf2908f00244234aef8012320a573c0091df92b8e004923e908300244204ad78012450a175c00905d504ae004812a95a3002490a4ac9801247f2563c00923992b060048b34850b00241424ab780124242557c009163d0d260048348953700247d3471b80121c6a539c0091e950aee00482ba94cf00247194a6580123b1a52bc0091d9102c600480b0920700246eb402580120092448c0091ba51bc637c86f0909707948578b2a900f067c75147fd84ce3b5a3fac199060d09ce26482728fdf0bc4883857f8afe18223f4c00923ad1f7e2648aff23d212c23ecce090ab51f5617f8a4f0d251f366358dab1b5e369466d906e8f933ccc25847c5801202b463b903c8f7f48d447e479184ce23f23c4c009102e320a3c0c5091a291df62cc8ea88ef32a8c46a477385b23ec23aec5e1138d1d6613388fe8eab099c48247198aa62a9c6f88b4c8e27048403e81508dd3485c7f78f0c8db70d84823846c811b023480d803b011d1af690f8ea08d5b33d413391b4859b1c2c8b142738d7a41542c182cc84e309c41398e48875f079444d43018d521772141c19f09d909ce004827108b609cc233804106020b4c0978f2721220a0c7e0430184e2116c233804104e609ac18083af0d5a002422d84671fce0cac1e382850db50ebe0db85f7139627741d7848514b51b6e73d90d88d5b12cc0988b268d53002476e43af8ffa2772135c00909922fb413542718d5217e4180897b04e217e41b742718bf20ebc4e7830112f609c430482d905fe1a5c30e85c123d617dc4ea86ad0a0614242b446ad8bf20ebc138860704e617dc4ea85990c120bd48c6858c8d5317e4180897b04ca09b4532427184e60bc430585f90bee27542d783af139e0c044bd82730d5a02640c486a904e2474c1328a57033e225a356c3af23611aa613e82728b9b10c434d8c67060d0ebe2fc85f713aa09cc1d782f30b0b16bc30443af8bf20c044bd83af0b9a1614329c59f032e190e595863da2fe458a1d7c5f9075e275c2f7827323aa17e42fb89d50b2e169c2b445cd8b0a00242fc85f713aa169c180897b0fca09cc13e82f12146133482a8b6309ee225c153804b1b7e23ec0ee90fc8b0b18241788272875f17e4180897b0b8617a4394869b075e167c30482d906de0bfa1d7c5c30bf20c044bd8b5b06df099c47d4301801209cc2fb85c30bf20b441718ad306020ebc26484cd099627541b789d70c12167c2d780b116b606c442543af84e6150415483ae8a83002456043af84e60b8c1d784e714ce15042cb8a490ac915067b0827289cf3dcc79041c38426070a1d7c5f70b9e170c4ee836f13ce43ac2f3871f0cee4444481436f801209cc1718ad3055244c2180ce3104e717ec2fc894304e625142648e2b060109ce18085fb04e624cc2fb894b06de3a0c16a819b10ed0dbe2fd893f075e17ec30586090986167c4a0848506de1cd21d7c5fb04e60b9c499436f8e261612180c5fb04e624cc81485fb04e624cc66a85fb0bf2) (ReplayFast.packedGroup 6 0x205c78482bb0eb91efe814842f19a91ee61ab8ee68f2312e4603477d84fa0bc485182a7099a202c08190bb059d1d763f484f3099a240a38cc27d05a64424178871790160a9a36bc5b30b6202c22a6c5f712dd05160a28232886710cc2a688968a37277425d89be89af251425d893e878706bc06e436f8fb23d0a0c0cfc30441039638b810f14e1021e0728e4706de060407280870786135c55243c3a05213245ed8aa486df0604138836f0bfe19fc07a90a8875f463c304436f810e09c445086b70e3e17ac44a418181ca021c44d8181097a12e44ec89d10287050c3f94181875e2782072c08701ca06041b7897f04e22a8c472436f910612f425c897d06de25ea1d7c2710eba3a720c0c181010e0f0c1d786d7097a12e44e781990a351b5e04381810786224c1d7c8991c260ebc25a851b112d0ebe13883af23350f0e44d89d9097a09c440088fe830306042f780e50ad209f417890a30c121334107c54b16c60a9a0c0c08701ca083c1e187c50302135e25e87bf13bd06062738180878706dc7098a530fed083e04380e506de0f0c10788928787021c45089b911350dbe61e84c9171d083e25c86d713ae1f342f640e581ca24cc043888304e23a5413c8e8f0cea1b1c1078dff12f9083e49987b90fe603044bc897b0986053622c890081cb083c1e185ef010e09c48178947169a0dbc0a6845b1c923e3c593833d01ca47dc7ef84f90c12145c16c91b517de1e420a6c4d702990dbe13888d5128a1df41338b88841f021c3f9820f0e32053425c8b3311f505367e88693033205341b78306829b09c40cc80f50299083e43b889b0e9203042668b6310ce099c0f08a851e2619dc19e91e1041d1c66138871911aa20060cc90b289af12f476243c3810e2e8c1e1894d13be200445043c39766021c5d183c309ae1df425e84b9138a273c2f08e811c91135e1388add1d3a185435b85c50b8e178437086d90a2e25044e2833d1722067c5f78f8f05b2270c5478b5f09ae3f721e1c899112a120c1e14bb3810e2e8c3e2c9e113b212443e24ba38fe6021c5d18aa517662f6e25c89d7246a23ea5d9c4d504e22ecc4a687f9139a275c22c8b5f178b130c0604bb384e21cbc3408e9d0b8e17242f083bf128204845af82b39ea60aca5d1c7f3010e09c444d89e1138e27442f084b91d39294e450849111311fde2b68cee8fe7116c7248aff0992413a219c4b9097e26da0c0c2ad04e22b7439886b70fee1fcc4ef86df0d2606645298e5317de06841838433030208ec75a47cd8e521a6c3e6489384e21adc34987cd83322caa2a6c4b711250f0e3e6827111421d2444c8add0bda154c25a871f112e1b9c22d83c314da03cc2a6846d15820cf42ee84f90a2d2d3643b88831c26219c84c8a84928f251c4bf889b11fe2cce1338412954b22844dcd23510cd20063aa8b908f9b09c44a6877d15b91f1613889e1113627643c1c4bd15b91df643b84bd1289143e2d3850e8e3321dc25c89428aa7154c25f84bd13711ba621b8fdc8aa7226425d88928a1f143c70b855283f30b5c3014129813a02b40d94087810e31140fc80870dd23d541718ad305aa295c5ed871901f209d4805812917b91c662378171007a09d2374c6e9188a295a374c1af034a2f722b7ce4908d2117c06145658f4e2ccc65c810f18550fb6078871884530c3c317416f89f61a32043c0871c8e07e2043c1f905aa180c043859902de03dc2b7822908b611945d190291ef637ec200422983f2021c0b780f9183a15bc374900b05aa3f9407b83ed0c061664273846706960fc401281cf1f861c640c78139099e385c1148609063a094460a85b484531814114850b0ab508a62b28bc51a5608a46af47198f8a182a374c1f9010e05bc07c8c1d1e6a15bc07b83ed05aa180c2cc84e708ce0fc425986e91c0202bc2178609061a3c045d946e997da182c1748f01173115be0fc808702de0b5473180810ade1824782831c8adf0b9c0fc43fd99de20045a143ed85aa180c0d7818320160d0c2648a6f07da1e0a1a1d21d027208d6266860a83073fb404083fb1b4e132c2668e8d016105be23482d50c06116c22f80c307fa11ba061c18302dd021e0fc856f05aa180c2ce877d089a04ec2738aa50bb6116c22e86e908ca021c061856506ee37146dd8db11b822f141ea832301720d0a061c719169a08d2043c4e701f203dc0fc82d50c061674226815b010e022404c809d02061c442698cff0f9a15946e28c791b76370465780c31b912a962b781f905aa180c2ce877d09ce119c7718aa503f20b9c66a8a49240215b4818921b1a56079447f477d85aa3924234846f08be11741b1877d007a060a5d1d00b243a03c43054b658c1644dc30447c58f0648722b7c56f03f11b0609c900a8adf0b54301859d035e15bc07b80f90f8a1b04266813916ca402a3e2c4c916aa15f43c146c1835e369c3058f89243a402a2b7cfed05aa180c746856f09961b022b7c6070f8a16b42b746c1899a1b02548c2d304fa0bc48e991c7236129a67cc8b2a94af436479341f983f241541698c450fde16724dac3c71e4d1fae24589b48daf275c24589c28ca7116c7b741f98fd607e4329897d03ca24cc13c87b904e218fc25a84bb12f625dc22d90570dae467c4c1465383f21fac32986258c4a0cf423780f314d209943eac7d50e160b644f2d1630ef3)) (q (ReplayFast.packedGroup 6 0x486c1038f0b1afd242625a84bb121136a639e8da9037934be1318b5a9433122c50c4c6598ca34ba6f0c30d1c02182a6b7cca51c5100f6061803d22d50e366b7838d1bc11e8656384028c43123c3d043b18c420ec2702d2470b6937fe46784bf140d0e2e1b3838a97c73e342c94bc785422eb6757860a973b2c641958ef696f73bfc304462996f62f8c0004585890a394a260c5fb0bee25d210dcde703e618220bcc21b04d2161209bc137031a063c3054085a0f200e40bc808507fe027481940c5978e2eb45408bc3177a03145ce407f80fe13043144dcb8bc2177c50e4c638b8a427a0fdc1fb1cb2318a6e2cd1107fd36c62fc85fb0916255a01ec03d1ad9156612985589b1312fc03e8d889b5b14247d286dd0aa936a622584f69b3f3ee40d984f69b3b39141bc45ab8a1216ac71485929adb35b40614ac3958633341c18cca9adb022404c81388d2304bc23083c909650e2e27d853f0d2214621a2c345071636b41c28da887170e2c1c08db69a8f08543da4c279b96309a591cd9f16460e1c6ce4d3f897227ce25e89f29a6b17e42fd896492c317e42fd896093d7122c24889ea99f72c341c28b0898db0364210844e86db01f411940b5816a0db21c6c38d070e35b2545ca89040e2a2a596cc6d165a0e3c1c58b3e965b2cb41c88dac972f10e421a890a96e72c3c6bb83871ae9206e5b9881b172d05ce280817298db36c46e2838d1685309e4e0843713bd301e0eb82c10ab504fe1758c06816b04fc10480b4963b38247db87a89437085461344e789ce44cc50d4395872a2c72575caed07022baa5cace090a921ea23f8c25704351f763ee8d4715c2082c68747dd9a6a2e5467d479595c2348c1c38d1e8e931fc43ee87950e9231b43f24d3d9a7a2bc41c28aec9a7b0e241c88d3e95e734f45794dfb95e635041c38d429a7b34f41c18d40836b026c05581b49bc32c1c1bf8b089b1710e46c54ddb871e0e247a0820d1a31375606c8f309437123c2448a1a9b0b3be47db8606963b2c746c24d8ba2f217025fec2510b692c7658e83831b151e8621c87a094570d8407c8f8493ff20141ad8bfc914727a425c88a293ef375453c43ed88be0fb24e1ca2b13ee12d44ff48ab938622aa6ebc4bb096e12fc45d4dd586b6166c82f90790076021404e80cd1ba70f447174dc99f723ba24a7c48b132121e643c84bf096e21ea43cc94f097221e26e0c5e11b4612e425b88a28fbf254c25f887e8f9308d46dd84c916aa1f2421483cd0fbe00840994dbb85e23c420a2cea304c207740a24cf188b633c419584b2914f12e425b88a69b5f21bc25c891a8a173e7c2858b149b4b177c2f089969af313e47bc4d5183b208c2698c4371ba11ace2f4871f0e421b9c35942bfa37a0afc3044d2f945212e44624d15897622ea688c331075533f686d8f83110933de2cd8cf3a10e0c92678c45b241a1d0266dcf911c9a392c1a8844508ba13c427b8e6323b922ce45984b914150446751828d0222084265cc1d901e629e2659c4e11d4532c607c80f7108d320e53c8e9901f203dc402884687af40741eb81fa98ff0e0c5904c47980a0dda452cc47114927e64fc819920ca269a199c33308cd1fbe30087ee817302e47d544eb8b8613aa19bc427066d013e286804e98ef035c6ed4b7f804232c253dc06d16fd0afe15f8a7a96bf11748e242c585860b1240fc5fb16bd1e8625e881e808f011c3d0449b896a126a612c0ab1aa10cde19b8c2498e312dc7f84ae380e62b8a31fc5fb0c7d2bfe2cb8e6495af44e456b40138bc6004a4fcc88d0346231247fce0907fd22b64fc88ac913322641e680ad1f2623fa077c5db01de2bfa2acd1bd0ab131ae23285dc8fff1ffc56e4c678c023f3a632c4b5097a22f2630c7290d361c9430e8265201928064fc88c1096e22b24fcc4b9097e27e2464d0fb119212fc5004c4b835e489c071900a971f12448e549f5971e12fc4fa4c3d8b66155261bcc37187a21a2623c4b5114d30f625b886c986f12fc25c8908985721c425f890c980f3cfc18e4bdf86a2101a53bc357007e11ba235c0fb004a0d1c23541918326064430540b597be02d453b8c7e91c317ec2fb88e097fb175c8a0884697db11bc7e3856e97bb33c448584bd10d12f6e2458958919343ec46448c7897e231a5d9c9db097626f2515c4b7097628aa5d1c1dd11f12e4644c8e4881df1324077860a971f22f425b88a893eb12e44fa4b898156446a14fc80b053e0a9a5a6c5d70992381c5aa4b49a4da2d0677d86069633169477b85ad07952a962ef89ee951f3e6c8144a8581da0a82538c86511a604844754a5383260a9a525c3af0c12096c153462b81ee03e431549c5869e27124f0c9ef096e3e3c50749dd898631c20b9c5d90bae2d240708103015606440b949d9849a3caa4e2c50106c21fca4e1c4b9097e27da121cfc9048505ce283820502e507262ec81c90a6526e6126909492fb441c556877c846b0be411a447f9d2211fa4b7c3471591251e0118f4492030034044454d8bf6153247fc741084e226244dc6d50112402a3cdc79b0b21226622d8b4091270b540b8441d84fa0b8488f841c90ef09f4170841d9c4e3e5c7c0841c9003116c2ee47f782422c623f9c89116290bbe17b80b085db0bb417780b08fb309f410b82468a7314e423447cd9016292a20fc41f0e211f1648187e88ebb) (ReplayFast.packedGroup 6 0x9661699106802f096400c85e5002e09b4155891304c60774682401787ae0d540478259002e447c2f6871f0cee3e3c14143d784b244cc1eb42a3869e0d847f38ac105450a0e937828285472dfc423880085072b746a792091211096600b80190bca08d414183551efe119c39982ab0bb60964151820500361f12141c0171afe17941eb87e107de03042658283046a183c10d8361069e2b24560801f0a0e075c6358ea1027207fc0d6878d0fd10fbe152853487af00642f2858c85073f9c22d8b551e22132414184ad05ee10a415d428396aa3c4453782f71e7907067568eaf09e5062e13e87170591005e00b818b22660d547c78d7f002e062c14180190382221446489c31d6e2f72141c5f90bee426c8a641c18bfe3a7434d85e10bbe369445b8a17100e245a0c5c0171afe00642f282350f92183c6d8818b06aa3dfc23380e701f61ccc15585db1e5a003c744418b83163b2474e85e11549062e0c585e90b8e17842ef8da3116e256c3fb8a2283171c8446385d51a7d005e6bf80190bda005c0c5830b0381062e00b85ed1afe00642f2818b038307041f7418b84fa062c40041c18e4a187438f86f9083607041eb8355119244547c241c18e4e1b7c3908d150baa28b44d182831181005e6bf82350f92183c9378add1b82005c43c81c11efd183e13e82f10c12292c3e680148b1b15ac1558d9888370f5c76381b7089a23244d58add086a29621f7d16d0bda2b741f7871e87af17dc1eb8adc8317215c405818a826304c467843ef915a22920c5c2ab03150cae2c68fef0c1d0c863528aed15b50c3e10082a6854b175c658846c8317175c61a4153a0521efc75484d280330b9c00c83551dba39140a98ebf17fa18220a9c01906aa119c2eb85370c02176c7bf8edd1c8a0c747568a4a80330064173815322660c3c1e14153803244cc72280190f9233542cf82a51dfe1fac03e818b097e49bc2ff8fdd0ca210c427b819701ea054a187ce3d18da494a185cb911c923e3c1958898854b3f2c6ea8ebf09e213dc594830f062e0a948fd84690a723882122c3ef08cd062e16882e11c4e0c740d4818b011711a429c90528033391400c808b05aa0b9c66a8251231e09bc7e58eb9223e140429280cb063218ac0f989c51f1d07ce16a830b062e402c0b880f7083503a648086c0816b06bc16a889a8117022c28080191c8a03a4910862b05ce33541748fcb04de02644e291570a9617b438f8677002a0a9c2ed82771051022e00c8e4505ce3354128918e8033391400c808b03e6447c16a8501048a1d2429283210c5606ac05a911f0e851d260458e45003207cc88f80b507dd09167228019011607cc88f82d50a0202d41f785250c5609140d5874397da03e4420424585aa140418e828f05ca0a5412243ef8a022714292862a83e70b542808045035e3fb41e1828f05c20b9414a81f3048b36a48a592250da90066045850105ce3354814801907de41f42a582a5197e3aba00cc0190116140472280e9043618ac3df82e70bca02d44e2904b16ce18046f040b59fce1ebc3ff40198116140472280e9043618ac66a82e7046a00543a18361138a006407d80b5048a11a205ac08b05ce33542808235002a1d0c60780b48e87455c2a591e1054d02d62808e450f9203a410d862b0f7e335480d834f06c22714918910f003202543a480fb089e02d429483ea816b391407487c9026e33542cf851520fa180c2a583130e86402405a874c96cf3b447c2462b84fe2d9a292caad043e379c0c080af0e3903a613e82e11f2e389c55680e9054d022e2f2808b05aa391488f82e719aa0ebc301821b0142096c2b5862b069e0d8456085248c5714d42eb862b08d914961b085251b51022e72285e50ad60b9c66a83af0136095c04580be9bc3378418e4c4ba3e63abc15246c1835e312c3604e459afe31342f2808f06aa140c1a7925b06c239143f985a721a53bfe249848b11291fae24987ea9dfb0b9c18c4ef984261692774c3a309e13b9e1aa8edc9dc7165c6f54edd8abe455a76bc61d1dad2da65b4867a9da3102c44c4d158e42175438f85f724c2345435b4ec99146121c2194d3f912e121c45848c78e421c7c2ea926113aa121c50848ada2da34fc35b43d787ae231a00bc5e70e423d642198017115a22ac85b88a2802f12fc2ea8017117e16844604ec784e2154c56e47ab8a063b1c3d54db58b8636d26bfcc4d011e17946bf4ec5876a3b121f3c4bf07cd3b1e2a48df10f513b162cf87a89d6f099c3724eb59f92459229ac56b0a6938b6892830b058d35b692e8e2c8da71b4c061803b1ad93a561318fba973301dc74a476580e62e623a1c7430ec93a5603980be9b533a542ee4221806636a20bcc179044134466888f469d5302ac17c83ae9d43005405882f714953a560eb88909d23169c2d24e8da4b63962744c25904093a0617c82ee975b2eb41534e7d884610843064e7b9226246424289269ccb21cc03e890e95db1a94576820716110dbe284836e9c2b14242d38aa71c2a156a116c22d23823a4a369c6d322a139662d785ad0161242648491b285d30ba49204e57876a3bda729ce53118612dc4574e53897e12e44fd4bdb89222f6a46cc5e111b139165ca856c9c67157c5ca4e13920613da1a9c353011d27de7c189f69c0f31340478d7f86aa15aa489c4910916244a6a4cd491a56))))) (q (q (q (ReplayFast.packedGroup 6 0x166493241a78ac2107c2ed85d7034e06b427881eb0402301a20fc45d0bb6107c70b842b09e2416a021cd9b0bde2a64021835d067a07bc22d85d7032e15844bb8a6b002a27445528a85122609945b94aa592ee244c3ca49d1921211324ddc26311dd25fe56a8d090712343a4bbc27112ee25fc4dd89d1165612dc75e497783ca147437686e10d362cac4bb85d512f507be6cd80a1013e002c00d8b630be617bc6fa846f153207bc550c07701512a7e40b82351e1202c254ecf691bde13c254cc0cf1bf12a3e12d909505222d823b8c2390ee12a362918c84950f43540d18a8583ba49a201ece4908d211bc22f803c843f447c10f440380e601e42014a838b363572145c1e504f213f408f9225056e0a2c3424a7593fe3a62537ce9914db076431f473f9d320062352c73f0d4a29b41038aed08ea2a7a536cadb08ea2a72352c6a5041a082c61d4a6b830e06243054a63822a42240878bcc94bf2f645e48a5f159a2a6252fcbc915062a1a52ccd41040e347a516ca2d18b2316c5b6843d18ad28b60868a2c922b0cd45a4473f922a11d461f873f154128ce1d584f108564622516cccf171a332c21e8ccc8dfb1bf43ee4a2398162c040838c529227122450a89131433098c13288e8942b04541c8810f17ad27f65808d5b07063562116c261045927ce6ed891507022c1a4eec0af1d751ec603380930f61035675980d4938b41341e540d380ce034c3d849c3a0b63db24b7c24f0c1125861c28b0c922b2bb46844913951a0424842490998ee0302480c10914d523fe1bc8377013a2faa46cc7d906ed0c961738c4b2051005e00b835b0649235e53c8016919311941d548c79a8e218245bc07717a62182456c55d0be118a64058ead23e90dfe7028606827b18a453a837f027a322409e8b8117cd229e90892010c1122967e49211058d226e54285dc871b23fc1c64899866244b472f83fe912717e42629116910b13fc63846f18bce1c9430e81fa894b129426945758de215d243fc2d51df91ffe22d87fe908f298c7c548418bc2177c50b482986b633da3ffd0c922151fde30e9174859314841524243838a090a10bc27d042e0b221a6c34d06be2b023f0c5a70f010a867968e611b7e0a8405581028fbf176c13f82810a7211a435480fa8fb3102c602401f803e09fc5e347598e661d62289c0150a26040a3e6c40b16bd1f263df84d320511f1607c8b8708d91ebe51f84bb140d0e2e0f2838a8f13175c2ed924c8e9b4764564835d01f211ba3a4c1e51cd91d0e21a8af68e6b10c485842539bae094a271c4e31a49143625e84b5090622c2129c50d053e27ca111c22304a6155a318d0490c621cae06984068e2f0bc46c146b385c2360a354c96f10810ef6249808682c30d447c8816107791a562cc845b136a0f1c82b86a9162119468ec8ac88b8f418409c4441899a1b0209fc4cf0e5504ae7f681af05aa369c8218789088204fa074c5c7025502d605a80e9027118ae1d184668c1f07ac06c45c784322b5a1f2c5a71b590f5e6d784bd21b90c562cc8f60860700641eb90f51152183c4fe80d9131a067c86589ed09060c547a9830287af006487a80d90c1e432c1f285c70bc217a4392861d1d3a17e4315865107ae28a2328c01921ea183c86590cf0a6918ae69888c48b8f006487a80d90c1e432c1f288b50b8e28540cf8ea312290f964468995134e17842418a550bce17e438f8727133e1a7436f873508b627741f243d7833e0f5a307d0f50032183c07789f48c1f006487a860f01ea14d2307c8b50bc23a742fc85fb117a36ec43f42ef846a3964303860909960bba2e3c6930d2a36d435b41df83be08c21ebc48307ad03be5a680ef100117162e290f30a69171635985c50b863f622c6c45b1ee115367c2895e8a6b3dac2e185cf160914366eb88a4857f074c15f43378a1a18aa14fc4b5114d06962eb8336814f17e4053413585ce2a3a06cc019026a036429a8cd481b3069466a825105ce04d481482d504de3f2c75c80cb0632036414f86c11c3d0a7e17382d504fa389c75a829e81b30b9c00c813505aa06947e58cd504a209bc06880cb01b206ac3df8bfd2052179492a8f11112605b4079812d01e203e44dc830104ee153473d8ffd14da23622a6c5e50ace0ec48998d48834b006409a8cd5034a14d62d38524834b006409a82e71bfa335406e81a50bca159c5cc8e590a4b16746f5441b96c2062a09ad0f5003204d48658cd50b3e0b1420d892511be24342fd86e8883700642cf90cb0836170c275441b80321794865841b0ace169c2a68e9c88370064865900508350b168148cd505a23e5c1628e26826b006409a8cd520521f242cf84c310ee149446f8871122a247422c881e8a4b27d451984ea8a0f077431f441b80321f7c20d88de826b006409a850711be30ac2fd8e9d0bc22452283c13500320b9c66a8f110b3e25844fa84eb84c63f6a20dc1dd14be3a7209ac2e3149204d21f7c1e111ad0f5e2f687270dbe13b214ec491143109762758c631d3909162e4870b0cee4442072c25d0639006600b8ee70a0200642f2826d07ae0aac1f785250c56106c3f089c5048a176c22e845f249a2f1c237829d20622b8c072441b802e3b9c28083d70bca006415583ef0a4a09b46a943ef84fa0bc43ec924c87af3b9c626925b011e169c4e28b9521a50a0e7f3845b1629) (q (ReplayFast.packedGroup 6 0x7ac1558cc9005a2c0c087811518aa3ab4606402d86fa0e9c04983a1005900be31280b304da0aac0898117021a3034581873718a900b66828d631ace3594017802d01220c8c5d386a71dc200c2313c0b304da0aac6b54625816609b41558d688c2709b40f58e9506be0aac68245918b9e444226ec927135a2904061896c84df09bc17591e6899324ac46f8a1b125112c66a28dc70a7a36da1e8c49707a1127621780b081cf03ec073846685cb125c82c42b197e23fcc336427584ea138426e8bb684eb308c26f8e6684e73b045bd41f9936a447a0ddca6b037504460ee82610e161c3438a86770cbe1a6c08841a78d261c2c8e1416b9d1a16d202ac1a7119e01544b9816b097a12e451f8dbb147105ae49781a7119e05ac4d882610fea1a4c33b91110b9e1ada0d3c05512e6069c51c812f05a60ac20d3c1a7147e07e4503843700aa25cc88f827302d626c413285f91f1509ce0d38a3f00aa25cc3d784b5136a28e20d3c27304ea28e42fc805512e60b4c5128459034e4424851811f098645ba13ac2d900aa25cc42285db1edd09ce0b589b1034e09d451c8fb100aa25cc2fb8273148d0ac602a910912e509d60d385f902d63ec44d841a780aa25cc0fc81a7140d07e602a8c4512e5069e25b86531471067616c860b0c12130c2cf8e4105fa16f202ac16b136201543128a4280ab0ac40b589b104ca015450387af096e28e4264845b095e047c3b082d91e2101560b582ad0b3607e40b589b104ca0d6c42e82a51d320764745867b0cde18741198dd100f610c402a416b82d6069c4b9819d1d1e19ec3758e370bf609d449782e50f5e1852172c2d5048e3a0c5218f65148d09d60b582e5148609d452384fd0d1a24ba13ac16b05ca290c0ce81af05aa3a0c6f581eb03ca24bc2b38cbd04c6300468980f91e1609d431487a685cb06747718a47033a069c4b98e8f1c1a184a0b5c19d05aa069c4b985fb01e605ac51f90cf14722894242828b898a12d439890070d9a065c8d7416b81e612c40b58e49147105ae0ce82d5035e05ac08f8a25034e25cc22c90a7093a12dc50386271d060b9452386370516290a258c1a712e609e431686c8856318e431f419d834e25cc13c819d1bfe233c2fd8418833b069c4b982790d66290c34288cf03ca3a2c33a8681033a084c36e8ed50562047c09082d914720f1c58884b10bb6118c7cd419d8d0a16640d389730e0628e43328855033a0f1c08f8f3b0bb2164438282d91c491c0e0d38973119e12e431f44a18426395c25046b3834e1a1449788cf12e621740ee92090cea1a0435982131f923b54778811f024228e40bd83c716220d34258846305b23e6a359c92f241219d436385031dee06741da8a390972048487184a08d4b07748a24685834e25cc5238123125d18e60ee892e834f3e5c1708fc9034d18de16a8e83148e44344b982790c261a14316ce37222224ba309c279042a0adc158811f05b2184a313c3c304be06bc16a817100f63a0c523911f12e6085442d82b68c270f0c0d782d502d603cc0b680cb00f61b5412f80891dbe290c0f28b690519136e6a18d7704162cea215c54b04b636fa20fc6a50fb910360ee890e876312a442643879bca11141d8436f801e3c521b2cd3d1bf50d8e10c911e862b07ac18a80d886bf0774841421985a23e5c10c827d2432229417081a7834e1aca187ceb91e5d0ae60ee892c848f0b5476f424586be023c04142378bfe42fc74e421f9f9a3a3a0fac1d919ed04a6154887e820304a44bc82e7020207d44a081a70a8107d647c812912f233542cf81efa4121fdc33d41a785a2075a0a2c0f5033638e2061c261018504a647c8129034e272c08089c904ca168413884eb0b761c2c38a827d05e219ac34d83af028a07bc8e741298252069e47c81f50426069c1388ba309d6458c38587150cd619dc34d8e8b028a250412c889483eb069c5d18dcd0ce61c548b141a7834e271c2cb859f0b4a084c132860905b20bfc34986030d060ae4778894083df0b4c44a41d784fa3ad40c541a78a2a021a080c101010d050652782cc820304042cf814111f215744e681859a5e09148ba41418a0204042d885a7028209f417887112296155c556824704b21e6485141418202169c094c9cb128223e4091c2630185040605c89cd020243d44e341018202165c2d2821306de23e40fa81dd04c64514905865f0cd9041e0f091450cda38dc37091110ba233d2080c8f9020233544bc410184ce272c06191d51281030e0ee8bf11db2482205ccd9b010d02ce13289ba80931e5468e8391070a2b6a021cd9b03de116c2f78561083e010c0db8703025237dc528846f00923b3c7018ac706ba06140c388910bb60c3a024c46f08be367c27880871d5e1e640248a150166041c637838718e902ce26d8c1a8093069c0248b3b1552042454a4049809202cc061806d03ae2dcc5558a971662037c0bb8141081a048c0808365017218b42db823b168a181459140b9805601b43138613045602e40df8795104a2ce2091c177009218dc31c8641046e048c1158a23055a38a43ca41d7870a2c5c54941a78002240454040c3957a0e1455c404388de09b42f78561083e366c0f7845d008622441b181eb018624244e140c38bde366c22e845f08b6176c2eb81a720b6075c2a581cd1f4a447c20b80c283af393c0eb8257043e) (ReplayFast.packedGroup 6 0x1d56745800686133d04184461b84c2016c0d182110c363a8a3a1c16718e51a9e1ad89f70d4e3bb239ad1d90b360d6c237907902ce3b7a110ccdb06a23a0c237844504423442263c1e5098d0f3687c83cc8617116c725830a81cf039c237472b86821d0a391ce370e424094143468585a6428c17890c50e3a1e6434243f1825e0fc2364c041081603ec86b852123ed1986244836704da45dc6ba4217818213345b184cb0fbe085c2d4c09b05ee0bbc52543878ac6400c3918ecd070d143e281923287e30fc47c7405980b2143a1c3ce55070d0fa625f83e8868709ac1a140598b5201620e0c0e1038117ae03b876486230c4471645d18f562a9a2a0c21910ed107610c841c842f0aec70941298286085c472819d0ede04a210bc11b11fa04040ce8271010e150447d8a2b0ffe085c25d8a7511ed085e10b88d50202046c47e84851fa2390a2a0c4851859046e10b88d504e2046c747867f0bfe021c10b88d502363a3c33d861d033a050c13588fb0ede12dc47b82470c6e0d6c2cd88e50aba189c8b182ef1021046e08d8087033a085c3b780f308d211bc06084f701e248bc1ad878c82370674135808711f6085c46a8197035e239408d8b2b1e9a1a4c0798fd1096e150423745a38b2e415210bc2f1042d15c61698edf010d085e0a1819d05a6085c05c81d68a9b499c6fe80668a830d6c47b419d833a15c447e88670a9a150446a8279097a09c420c454d833a0aa40a1419d90ce15c4472819d010e1534776419d91fa12f413888f7086e2fbc35b870b033915c60a185f302860aa4472886704d623ec25c827101ea066471c88d505e21b222a6c86703b215340a182a911ca03d40cc828d0cee1a4c08d83068a9b17cc0a141f58b4a084c6e64143828624140fa81d90032021a0fac90504e208dc0a188f7097612dc47d826b11f9050e2a68905010e050c47e81f5048e219a0fac271097a295408041438a9a021c2cd8f6111aa091c0a1886711f612e431f835b03e9153648288e518c217ac08045358eaa2612293c2d3058d147e30a81dd1eb9145e27f8fea87bb39642d243798bd21c7c392866b0c3a0cfe6e681c322c5079e2d38ce10a4d076e3ff873e83430bc413e91191e7244220c5c5030b2e00441b08b19011e38a45f180af079505ce16882e30c12169c2a0827d023b459c0c5411b84ca239207fd04900ce48c439540d99d2e3a2a05bc26303ba3a5c888400786f2001c4b680b701e6460c7c889671c9223744af8d4f0bf22a8a05bc00712da211405b8951000e25b41bc918312ce23740f082670d1a41a414685cb0e1619ec55185c10dd60f7428e40b7800e25b41bc80b72306259a05bc00712da2114003896d06f21e9472688dd12be078413385f90ae2466c5a5870b24be25a42dd874d0ac2167c02740078bca036449d851f0a9a001c4ac85e10bd21c7c33b828d03b22094023ce99055605ca003c51f000e259c00c8bdb21ed001e28f902703ce076c4a892350a9a14d46b68d4f08b603dc07c837906fa1e7c3d187a512b22f6c2f085eb1ffa1c7c39287270e52174413b827b0dce187430f869b0a2e142c0d0833f07ba25a400380470b72170408d811d0b4603fc05b454d8a6a25642f085e9160a1c7c2e886e70cee0a340ec854d1a9e00647c28f5112cd153653c88248a3f147c079882517b625642f085e90e3e19ac390854d11b9147e07a887c81b3198443e80f5104a0de41aa89590bc217a438f87250cee187414681d91dce18a439f80d912d2005c4b5851f17b607ea330c8dd12b22f6c2f5871f0e421b9c335866101e615344b38cf503c22aca2a6c3790f4a0d54152854d0e7e076439a466186f225642f5871f0cee23743d28f1d12ce0d541528b0b0e7d0de63fb837912da19840ec87af9dda0062330c37912da251446e87af109a25a413185df0bce1c9433091b6909b0de44b687af0bda1c7c33b837912da1ebc2f6871f0cd61c841bc896d0fee140439f81d911ba1ebc14382771002257c39ac5d512a2166c1ad82630e6a308a1bcc379108b391c49d43798fee1ebc6cd894511ba016c4ac826705f625a41b383791aea23fc587437993ba499c1bc8b308f5f1ebc4a24825a1ea259a3fbc967128a0794527865d237223723fac1e104ce08443b3865c8f5f12244ac43f188b612cc1f88cf08f4f26fc091893e8f2b078449147818cee1a4c75189228e2f086415587168e0b0d54382476188de411c073471da18a0bc413e816501da2eb2382c55f1aa917362ff85cd1f151c0e31382ee8dab408422d8f850c4a2c42364c6090b3e45c2359c3551efe1a9e01f80e685db428c178827d15f2292c2658609231e202c04d825705d90a862ed845f054114ce8c285328aeb270449f87eb0bc23eba29fc4ff0aea14fa282c5050a6d1a167e490c08ccb39747558c688cbf015448c836712090bb617690c08ca70d7c68b4639836206a41748817016118de919835b100a0a92316c16d0daa3e8a293c5a705d2149c67f46299cf20062313c4491ca1189601c80e302b603ea309c24713ee3a6401f90668a4f14042cb8e910f022b9436e8ffb1c52386c38e43238bae149c236426f9d7e09ba08ad2310c6a023a089c2f1031502ce0ee84eb03863772048cf950dda19fc14385cf233500be1cc8e5e805b00b487a8612805b09b405986250c4e159c2b6853b005e))) (q (q (ReplayFast.packedGroup 6 0x6b401e80511cc62de453d8fef0b061e5c233403d89ee06b4278846f0c0201a4038806b00de45ac7e38fa1174218048b59183007a0d5c1a382c301d21672018c31102c20adc72a844b088600c4277833908de0e7677485ee867301b4035806f00a2398c5bc8a7b073a160c35a4031889613cc811803102b614fc1f384a907620ce47f780e3218a0c9a1f3c07100d62efc5c9811714f900c622590230c0205c40188f89001a13cc0c7810314bd0c460b082b71caa180c18883e709e60fc40ae818f24e6297c29fc3a90bdd0fc627982d31caa0e740b380311f1200347578a5e873b0ad4036806b00de2de453d86dd00062ddc5c2853d16fa0e745c143e780d213bc06043118c060b4c15a806d00d601bc27b84f11f7206b458d815916f229ec16086dd170a2ddc29e833116f9058615b81610b32336a0b0c2b702c2400a15bc3110c06052c15b860300d601bc1f38edf0b2e366c1f882b50a7e1ef44068f631efa44f229fc06f096e1f8c40c883b06ce178c2d0853e87cf0f9c3e788210af20f4c25b8a57106915e6034806d00e201ac03788091d063d8c1f88669106a1b1c5e284a287cf14543458c4514ae0f9c3f7880c87cf01ac0378db90cda1b8425b87e323a21dda15bc2b70f1e209c339866f0e2a1a5c5ae431185a60adc188879d09121e4a188c2d3056e1e3c1888d9b04ca09b43b181eb03ba343a188c2d30f261e74036806b056a36741b38bbd02be32a215bc06d00d601bc27a8ed50d0e07743378f630ed1077e72383110ebe1a2442f81df10b21b3c036807100d601bc7b087b3056e1a1c33786b90dee0f9c1188d790af1077e344885f1e9e1c0433981df0f151b3e344885f06221d7c300814b097e204c76f868b10b1077e035806f03bd1a26188875f00d601bc344860305a21ecc27a86870cde1ae46dc885907ce354404746898296166425f881286230c44344885f0f1601ac03781dd0d9e19a411846cf80da1a0415b82e30f651a2e035806f1e9e3df46dc46898f163b8c42c806f020d0c4634483c304be01ac03783110f66216c27a43118d1208fc1e182d504b209f40898219039a0c42344c8230d12391c41e80710d16373c416468b8d12208c723883d096a052c367868b09ea3d843d947cb897a12ec3a5468980da01ac4118e470f961ecc27a86870d1219bc35c864f108a1d7c25e815101e63e141f3c33d00e201ac0378db910b20f9c1ad8812908b1f2c3d984f50d0e19bc035806f108a36e442c484585aa091c30188130976052a3e5c2d105c6129c3e5875f025e476c16586090b122e923e5c4bd0f9521062a592009047391c42747cb8296180a3e3c7c704d61f2a408c5e500590a163e2828489cb16e48df84e48ff7002c71d47eb8652435a1b2c04906ca081c10487dd12c20c823ecc1e11a4d06e689a81b88ec3163c73585928ebb009489a80fa8343068430447358bfe19e433f8279051a0774471449d8312127238dc3a114fd138e26c84e28d8b43540cd86108d4f11bc01980e68c5f18bc779408b8f32022a1c3c3870b3603fa317ce551df505b6769873d00be48940b645c5a0320d6c2cd85d70ec11436918903108dd122e0a787dc890f121c91888ff0689121e1f58e5f1659120e8f69174877b2bcc575838f071234ea1b6c26306d90c2e3ec8e16853b1c6c3174131853a17dc1858131077a14345c743bd877a121c66d829d0bee0c2c098848306063a742f08dcb10461d72243c29d0bee04c4286429d86160a740988487091617e4286c7af0907076411b430b8262171214ec5e506163e3c1aa829d04d62e3a14ecf8f1c92120c67880e3067a03cc14e902b0dda19fc1358b27025e3a3c5ed429d84d60a72245c48b143d120e2f28e4d061709ac2734131826209ac87a830a877b124c2458100861704c4185848323be1cd41de4483890612dc3f58483096e04c4185850d0f5e0d547bf81d901e60a3433f87290bd217842ef87fb0eba2782286c483096e122c4f64483a1ea120a243c48b1421120e098830b0906121c2458a0c890f368c2f487250c3a1c7c33b866b0f5e07642438df31efd121e3f587af03b21434233852f1bd6121a286c7eb0f5e076424392531c7a06bc1b18deb01e2188c8fa4487929e45dc1f08dd089070c2c09891df0e6a021c2438a0c8617122c1858131090612fc25c89e90926336c0804483890648d443544838616120c28688b1116a12dc35388a28a1b12fc25c89e90d4e2832241c30b0262121c2f08483060610cc4fa81d91efe03cc7ad85e889071a9c66d8086861709ac098c6c506161234241850d02620402185c6c50616094c45985e1090e3b2c7c880f30bd21c7c33b828d03b21ebc0f28c6486171b142f284e702633e3c22d8e491fce39341a3830b060604c45e846c58d8a39247c780f3067a44cc14e83551a162e3a362c5e509ce12442458a0b096e27ac7c880f3223e001c87a8279171e2c147d488408b0f3a3c00344958f9a021206bc09301ae297a1b5c267111908762c385b4814b1f74190841f092a1b1473a836b0149053e0a78a631022042410e414f829e2a2c106820b17f5209647387a308ed20465318d7c8fef152477986068f5709444b747a584c604a23d1c26511cd109653584248f3f28b46688c5d020a304a3c6ca2d19a1127e567849f18711dbe1038ad88ecb32f4662820719a5) (ReplayFast.packedGroup 6 0x6560c68965134a09948ad82b107ee28ea0c6c1d9031a25944d28e8b04ca19ec158866f0c3a0cfc51d418d83b2063449c818f06f217844ab418f92720994937823704ea0efc63085e8831b07648bb81619d1619ec30e866f0c7e0ac4119807b0b8210c41f08161134626242cb8f5e82c33a2c33b86930cfe1ca459584e102c1041e0a689d7010e25ec4a18265020e076431f82b113aa0de413a83be820f05344eb808704ca04bc2098896810b053408389d7010e056c4a1818f031a076400c8e990b360d6c53c87cd0a0602120c6c279112e0a1c31f867f097a06320c7c279010e091c4db801903b20a1c31f867f097606363948161877e17a2083c10702b633542cf815f02c2061446d4161a0520b9c3df81610f9238045c4809f03263ae418e80dd0c02403c75485030c5238a47a48e5d0cb6090c09a8b1902ca0d3423641619b4617a438f86771d16076400c8629020a40cc5dd415f924633542cf815b03de25920adc3630589041e0ad8923146a041c1098f9712ca09e4091908f1476486402a415ba1ea247466c818482af140c34241518c16007c4538c4a829b05440a681571c8e25ea0abc151029a055c0ce8151029a09c404381570b8a26dc21986d10c3a099c3fe85cd139d055e0a8814d010e055c4db910d128609e4094927105b2056608889e482af05440a6826505f609c43f28abf025209b44e781dd01821734266850d16c644ac7518e670d2619ac1f0414d9c8e45dc7238e55230607ac136814d02ae2684542899f1696343c52780f30cba482c844821082af460c72a8e47029a46d40ab8a3103ba05047b281070a3a33d42cf8a3704260cf427c86070b2a06942334157a36a460c72a8e47029a09b40f58cc3106e077452e8d0f090a28a42e68221042e27d20a8c101230639545068e47141e13ec4c886ad1221053648e891f098e23aa0a5c439027f068c733412f803209144ff873e80e3067c038405d86fa0172096ca3b11a225d40a68a26820b2a0c00c40e985d204fc05840c985a2086413e91cf12f9031e1358a3c817710dc047833d07c63b147ee408984ee149a038d259235101a624f810d022e2ac2018c1b514c9003e007803100d201c4349871f0bd2177c15a808905fe0b64524408984ca00c2034c0690e3e01c641c803080df09f412c82cf0f32182a036c501015e16cc1018c3d0ab6157c388406b8bee1ada018c00f00da01ac01892190bd2177c15a406d80d61c7c036871f0d0613d4392861d00de33542cf91750ec501be10c8cd50b3e45d43c2406d8df2336437f406b80d601bc036871f0cd60224118406d801e17a42f087c080d3003c018c1310bd9003e00780f50062077c007806d00d601c403486710c9e054425c87c680e3003c036806b097a0544326866f00d3077c018876900d601bc131822e8063003c0cc8265220601ac0378ce6801f00c40ef800f0e8a01a4036807100d601bc7b186690d8e02ec3a880c10e9e130c25140bb84d600c60ef800f0e8a1d4c018875108b602ec0a5860305ae01c4035806f1ec61f5c33885f70d761d6c627874b078e2c4415e8a608177003c018875103be1d143a9806b00de1f2c72687471ec619cc38a912e8063077c00787450ea612d4063400f801e02ec3348031107a1a0427a87b303be1f6c06384b7188a204a063c5f90fad02ee00781df104e1f6a018c00f00da01bc6ec87b31daa07743c5400f83be00c400780bb188a032441886cb018d03260078c45019212d406340c9900612dc063c14b20a902ee007812f223e1a4416980690c0634dc22d8285100102260ee8768801f003c87c80890176182c303924701920be406340c98b12086a063c069016201b40378c43192a29cc0638297156902ee044800f00da01bc0748c430176041464080c91db61022082c06f00da325c036806f04da324c17e82630ed102ee036806f0112003c0748c43020a02ec64e8605193e065487c806909a604b442b80810162093c2db8c92825b0694036806f0bba0a3c64a4105801e02240748605034a01bc0368c9f032a43e403484d3079204142c785dd0c021f14560410580da01bc2848511056a0cc464c853d2422323a074d0f9043616243048195094a3632044c00f0112086c2c486070c1219146c6408981d2003c044806b00de180c0ae815900022e2c1dd860b020a2e7c14b8b6a81d3003c04483bb21f201a4035806f0c16181c923818d0afa12ac2e3812d173e0a3c82683cd20ae142c2da4089a1f2057c0ad860307ea1afc2be83bb0c0d003e038806f01d20584007815f02b6055c0c692250eb236346288c09020a331a007c16101d201b4038806f1936086c1348d8d04aa003c0c786070f361664044845b1c3d063e038806d00de326c0b08269038e322c0ea86dd1922086c07486051bd232b458d86bd190e328c1038cab09b21dea0b0c0e900da01c4037860902c2326c65386dd04361fc46f487571922071c58d86bd1916321c651820705fa1da20b0c6090c1603a4038806f02be056c0ab818f0c0637a46048cc70eb2041462840e980e201ac0378ba114f6086c074860b0c1203c46f4875716e903a6035807100de2e8410d8a7b04d236340e98645178233fc5d88915052e2ee41368b6f08f22eac131877480a30a3c304403d84d644fa018c1df00da01ac03782b702c20c4401884f709e2)) (q (ReplayFast.packedGroup 6 0x20e280827d0bba08bc178806d10a601ba014c50103b61c7c33b873f03b2020c143828d04ee03cc4008105005227da082c1db0e3e19dc0ec8e8b042d020e04180298052140439f85970b5638243f0408383b61c7c33b85010e7e07642f281051be6166c3ff8deb01050416098802903b61c7c33b85010e7e07642f2810504020bec62f828d0b92099431a826d055647e4384410590020a8c082420183b61c7c33b85010e7e07647458721040237cc7a486d284030b5449a85d5127104162ed8277202e11b2014c50103b61c7c33b85e51f52041412a82590052176c13f87b903d100a680786010a0200a47d488012296117c36982ab01f2080212cc10503b23a2c14382771002085e43c821684ab00a4882827d04320b84168811c84033d2472e8fe303d22b041008134849f18d49188536845f169c2cb850104fa0bc4195914a83b717b409885e503b608bc90c802d048b292440b850904d63a441188edf08f63a62118c5a70f52174414d89c4845f17b409890f50bd2372c02387ae83b717a42f685df0bc2076c2488a1683b743d42f68b8f0bda04c43829132801f1a3c007418f83d60c0a041cfe306b627dc155808315a106162cd9212808f17942cb8503008e3aac0c285330ad6169c301847b0c11011e0ec87230e1a16942cf85b90862458c2dd8161042e011c0c787ff06b62e720c7c5030b2e3a44121925b0bca14c42b5837d1f1e39747a48761031e101c25c803b158204d48b0870310c90616755803f1efd05860c287230b3e19b40b040478bca011c92d8231091a10e411b85ed22e6099439287270c3a1b7c2dc859f19aa076c2fd85fd11a60bc427241db887212342f687250c3a16e42cf8cd5046e09948b9878315ba219425d84b50f461a548bb4047808e123421c82370bda45cc13287250c3a16e42cf8cd511e617dc2d08add11e212d428081db22ed011e11780190b36011c1318129020a3a1c2eb85d908d2021417390291d62292a023c22f003204c42f687250c3a29e42dd859f19aa011a11bc48d230108c6281873f045f076410b84b50ffe000a10bc2370b86173c742420385320e52007c00f0c65046e3d3811a81db1a7c003404f83ba046a014cee70abe00a4101804f06aa14042ab853113b218042f88d6b1fc63bf474a404f8a02157c014855718660d541d640298e0a0d542af85f50406013c7d490a11b2200a46ca855106e214048ab8d8707660f5401a881515824932014c5510abe3ea41be8515073e0e5c2fa8b2122ae361c3118bb500520f6c69c88151d72012a027c2030abe3ea428085550de6013c10b80ed072e455c4ec8623155a404210bc3710a02157c7d4859724b61ea42998b1517aa37c2076c55f1b2a0dc428085551f52428410b839b01d9085e2af8d911f52361c55683d517a622b450440ed8a02157c2fa83b306b222dc58a834901da47dc12542038abe3664382813082c305842d241fd9942352c1578d6083eb361c63f8d8e83df38d410241eda25607b20efceef000d075625c86810d8e04842508f5683a72a8c0f09148834b12ec21b8fd30da202ec2cf866f03b207d20cec1dd06d904f62f1838a822b066c0cc899c80cf019c09e81071c8e20dc73889dd053a045427b413d820e391c033899f123a099c0018a0d06fa122402d8b0f14a24124818806517d2003445e817102d20b4c1a1411580962b9a033cd9b1c8e000c1be80671342247c507826700b612241368b0f03ba18d4687406780060df46c28e4700ce19844884067800617cc1be8d851c8e016c033899104ce04f413681dd01b2255c0ce811505d906765898b0f07022b542968b06827b391c001813d04da2c2209ec37d08e2499c1c38d73086a27a2033c00300b60df4244836716622944824847100ce40c431a923100ca026c047800d075e04f414a877c827b000c1a1813d02d22304091887a832b0aa41738150828f099452787d4820f17cc08380030a2a0aa4488848904da07940f591771a1d041e001851506fa078402d87f5020e17bc3d88e47132212240f58ae0820f000c02d87f50a2a0df40a3899d020e123c8518a910986436c8bb8d8a828f2bd4154902905ce33542b4854b1895041e3fa81e1127245dc06c4085808e29e2001c14d010a041c0c7883f13ae26940ca8003028e44a40d2819d1f52182416c82f505e63ec448187e91ca5067651d80550b42074c10981d4828f051c2af85a51f921c5a0a3c3551aa9000e4d282650b3e067400182cd0cee051c35b85cf2222248a0a3c6770cd6456c1468233028e096446141d580aa44a451d81a509fe0b3437c86b70ae60ed45dd82591ca5074e89e87010ce64572001c59f04ca084c0e9800305b211da0e9c5cf22b6071e0fe8dcc8007167c1328003145e18f48a940038006167c5dd81c70b2e45c482a8e52838f095c2da8e7d099613c20cec9a5107e3ea42d385b10b6644a40d2819d05b20bd43028fb112062f2c72941a5a25228bc88f8071118506762d38a3b13f616cc41f860b099a1b5c0ce8197035a2cac46192610d25067641f8e12832b0534016418f810a041c0a6818f028606340c2418f805a45dc0ca801903b2063c2e18da3077e08dc13a898a832b3ea420a818f96b606362cf91d482c3084c3524107829a041c016818d032a006431491771f5206740ee8161031d067649086e5123d) (ReplayFast.packedGroup 6 0x40628d911f0226135a077c55301de10ca069ce47009f013c0b08171010e013c0b0814301a608d413581db025e000c080813100521c7c39081d90baa43c433b828701e609dc191801514960bc409b857481a7013c0b0814304d6076c2198003026200a438f87250b360d6c069889d0c3a07ec44f414382c2021c0b9804f03b61c7c39086770312154c4fb80f302860a320c4d11f031620141ad8189054a074c74c8f1b000d062e00c8f1b09ad0626402835b054a3a640ec8e8b1f1e250a0b9c04f02c205c6138820082c3021c02781db0e4a187438f866b1c8a07640948133a2ea070c8a2408983ba0582027c1330a6a050c02788a10266261413881710bfe18fc7d88ddd0cfe253416c821301120a1a0b8c171138212ec25b8188828707740a14171809e22840b88571129905c602788a10266261404381730252030c0b8824513cd05ce02788a1010e04de2b58636809f013c13c827103161062027c94d027604cc4c2827100e2277c02782f1214608d40d0404f8c0204dc099898504e2021c03889df04ca013c8258b4f06b6270209bc1d904e204cc4c2807113be0994080826b2146275c26184b901a6116423986932072029a099c087026e140c0c78173129a29bc0b9894d026622844e0812924123b640ce413782e6253409b89e6831f04cc0c588a082e704cc4508173031712e425e818993ae09ac4ef417384e21b443378f9704261a9409440bb94da02ea0b8c9df0ff2048c28389e7096a12ec4eb8695138104ce0998ee3010d04de09181428267279c1b1894d0227048c09440e98016204206ecef1000d033e21c84e4809b013483940bf84ca0fe2026c2e315a60b44026826b035e06c47188609184a1272026c031223e0b8c16881b5006201342538609075e09f420d404d85c62d9201fcb97025100c690c8030806f113461384e71b2500c60188e47006e00fc00581eb0ca500fe72380310acd00de72380310ace335401881eb0b5e16b47239029031229cc018831700162e641af8e591736033c0d58e65009a3f2405f40319c8e00c401b844d0a06165c0058055184e15ac62685310486397c25885ad0a06165c2998c4d0cca07a46f5836f1c9100de66a80370356027404c85030b2e00fc171860507ee39747a48be3079604cc3a0403f8a06165c01f85630c1607247fc8afe807f00c401b90291c3e1ffc7034037a4b600dc2d7849d205100de018803705ce18343e884d1210100de3d485a5194a10247188d6f07ed00c692d81b105dd002e01b800b0062091c01f80dd0b362d6439f88d706b6125206ec03f001600c41238f490cb627da01fc00b0062179492d81e719aa16bc1a98f491b7e04d42ed834d007e11b2069c5f9105500c6005802905ce1efc0ad8019006e00c41d7807383161992018ccd520520b9c050825b1cba3d247cd85db218e2b0200dc40b20bd002e00582d5006e1efc173902919aa00c47f681af0786032400d860f05aa3ae41378a6701023a94193403199aa0b9c00580371bd600c41b18de916ca335417382d51fca037475c8b1f019607ca018c00b05ce0b5401b8b650635002e039800b031e034c0ed871f0cee1c84018803706fa000c0e980e481a74864110407381a601cc01b815281cb43543aa40d38016336c307407385ce00dc005837d000617e43058073099a076c38f86e70d6e0f5c8778f6518c901ce304860b05d200dc005860f00e61b5c0698e131c3d034e30485b10c1600dc31c8e0080e71fec7c84031801600dc18a8ba50c1e00c43588f9080630c545d282e305a20c3a00dc25101c9002e66f85e52052002c00d80730062139c0f58cef0d8a34aa039c60f0f9a021c66f80730f7e0dd406992310689034e0438cdf0f7e01cc1ba83ea8037002c01b809f0f91002e66f80d30036002c0f88fcb1731034e039823519aa40a466f80870c1e121c06984ef158e16bc098851307f901ce01b85412432086c66f80e9001601cc7e58fd5017d03a608986390c1e03a427b411399be021c01b82fb05ce40a466a92190986044c0b981370446365c15382bf092605c2111c03719be05cc089902924320b9c17482fb010e124c2618137044605c66d08c79195e47fc6af80df000e090422a82dc822740a43df80371c3903a640b82e908922b1c2668aee806f00dc089822f2052130c13581db0e3e19dc72480f30b0e1154308828c806f05c401b82e71bf900de0b8822f1f1e07ac7f3902904b2134426781130bca02c4074803716ae096c2b3804d21ea13220b8cfe704520964089922105aa3f9c814822f0c1e3e3c0f584cf19aa09bc5fe80cb066e05c4020865084b33c3c117860e84ab0d44200411385c61e1c25382d10632182413e81d716c2044a117c7af219239247c7852f1bd63c5a10bc2f914a6182a100c13115b9075622c81d4834f293c0d3919c828f080450e8217028e265a100c201042e265c48b8261045e285c8a986970c3a44bc8c18100845f245c0ee8217132e09848c1810100b60364108895b0cba198c3358715067e0bb210bce4700aa080487a8a1c8403080402a4017802e0b2439f420183b61c7c33b87210bca080414680f31efe392450785d513de15ac1ef420183ba245a0e9c5f91e0d041667a8ff703a501be1a78504807f00fc885406d88ba0cea014c0290a0209f42ee873f05e201b40378a4910a5)))) (q (q (q (ReplayFast.packedGroup 6 0x166c6e24039810a00e404b40cb810a00e47698185012f3354016408581860d447c88e4b08ba02140198ed3037a427420040859c96117401c835107660eac2b08b408073030c1a880391c96176c8c582551da6395448a83aa80730d442378039012e030c66d835102a63ea42a18549083a379c0f5833723b20eac9318f7680733e4406c8039055600b40428fa90542442a04bc0cb01860d4407783ad1c46025c01640ef9da603660c2802c8197030c66d80cb01b2017c3e440d986a20eca065c35108da2d7c2ed845f2316095476983ad24da154409a40c38b322f7c76980cb06a216641ff83c51f22392c2eb88c901863e92065cf911c9616645ef803906a20ffc2c58589245a0f141e08ed3112237140e68e4f24561e22061c053076502e607a88b8816f173c2fb89b314d20a2205ac2790dde2d4452240899c662c72033d0c71839001603386c080070014723800280ff09e405b4067819602d2001c0c3009e000c03f899d091e019c00188eb0186013c02d89a113220d9c2868b3116860ddc017833280ff000c47580c3009e016c03389a10a1a264424483671b3a2cc2033c003000a019c6cd899e80d70d3c1b08ac080cf041c002402b83c2046a007c48f009d000e0028107001e099400180670296246a007c26500060bec00781dd0056019c0ee82650c36016c10880d90cba198c003866b0e2a0cfc88f406780ce0012015c26d000607ac687848914190016089802d0112044c05c800322ee003c00281db0e3e19dc74580ef0e4a187409d85c1046e10d421d86770cd608cc035828d005601fa077c0050226076c394869b0e3e19ac00789a312c6448c6e682d304fa3e7205cc0050172003a044c113005a00140ed87250c3a1c7c335808901de00640ec833e81df001408980ef0113044c0168005011223aa077c02d03b61c9430e871f0cd60cfc0ec80ee81870df400140b983b204ba002c0c3146a1e5407f89fb018628d400183411c22030c51a80ff13f6003c87380b900060d040f284350e56001412f89a5035e41ca05cc0b90005030e08a8d3501fe27ec0af89a5018628ec08c81a5145d04660618a3b022a25940af89a504ca09e407f89fb000610d441f82ef013a046402a86671ba24654385870d05b219dc361860b1426130c24483670bc611fa08cc2311491030e08a896502be26940618922822b003c2d1911f001d03fe07f8115023228bc4b28003107e003c1ad859b048e0a9429b89a503b244bc3518e8a8233259441f800f022a0d6c2cd8247054a14dc31389a503b2099415882ef147504564b2827900060df451a8b51233e015451d856d07c903fe622800e819f10d402740bf86b64064776846f08be0dbc592400f800602fc00780ff146a033c08e89a5033203d442540ff819e02fc08e800f134a066407a80ff03b21e0414640ff823a02fc00780cf134a066407a80ff1ca6192c4fd40ff86fa20a2007c0cf01ea003c26a83bf092643d407f819921261f4c38485e7247648e411d871f0e4e09ec324861f023208ac0be81490c8e049a07fc00f09aa0efc08e899f212607641818b590e7e0d6c2cd89a10a061bc44d140cf90da003c06784d5017e230c1df84930bce1c7c01481011179033e05f837d023a22fc46c88b106ce15ac1558d8e817f019c007c0cf001e047405f8939023a000c3108888817f033c05f80cf000621b4133814a817f000c21c80bf08721204488819f097a201c13386970d32187436f85bf22fa13a2067c11d133a003c00388bb1666246a007c2f1023a033c00788bb0c12167c08a8642801f003c067800306fa0bc408e812921c2094c083919118ca06dc3e6859b06b6099470b81a304da03fc56141298252050c0cf800308720bc408e860b098613a4371869b22ee0c1a0a1c6771186041c03588bd118221b41328591016504a6001843905e21c2c30482650b3e16f2067c00305e204744ce90db0c1210e42cf88eb019e1c2c8bb85be819f19dc2c89146801f0bc41568129023a000c0ed87270dbe1c9430e800f133a1234067400f8006076c394869b0e4a187400741298006076c394869b0e4a187408e90db001f37448b18b2b224644bc208843b049205d416f882f001d047672381138016057a080c1e10ecd03be01483528173259413c8923016f016c05b40878ad648ca029c42d1dd5013e02985f3009d014e02782a90252040402980ef01721fb44c0808704d6034c4e989491666227413681230a0e278c25b850305de26f41278449010206b406d410180a602e40278101032a260205cc0b9009d040602780871b360404094826722a61a4c02981131292040413892590d6e22745d981f91805046e133876715461a4c3858cb30b81044e08981dd0251044e0948e8b0cee1a4c5748101809e014c05c89da81a70bc4176815102ae075a029c05304e2021c069812902021e9405984eb0b42260a088cf1907bd014e29d804f032a021c027812901de180c08081111266428c1698883097a12e4029814c822303bc0919209130619ec281866f0c3a1a946809174820304a4080811103ba021c8ba87b70b3e182416c920f045a3be44a5410182520bc40ac40ef81a6021c2cb80ef1306040408989328203021c2cb860121be09f4178811c81df09c41329101009e021c2cd859701de04041358003096e17bc2ae82ed0235) (ReplayFast.packedGroup 6 0x18242f985ef003a3cdc01d8e4709ee360437e8a5f08ca2a3a024c03d0c1217cc2f7801d1e6e00ec723804914be119454782a704fe09f40bc84f71a5a360405440499c8e00f430491910bde007411a80491b36034c294860305ae06b40b580a100d616a2024c03d0c1217bc30584ef032e391c2cf801d1e6e00ec028804f0092190c54240518be617bc421859f003a3cdc01d8e47022600e40cb859f067a01443f481ad04ae3f1c05440518c8623bc43280f50d4100f62f985ef003a3cdc11a803b1c8e09ac00185f905b20a5c17b82f1007a181c26580510ac60e8c136807309ee065c53980a9042601dc10d87e9018630dc70c8a8511a629c476a40738be617bc00e80511c8e09b414b82951e6e00ec1be826b0bca135401c8a9d0149014601e860705e217cc147829505ee17bc00e829705b200ec723804f1e6e08d4135826d00a201cc244805b143233ec1c8919480e73cdc027804909962dcc2f587e900e629cc11580c480e701cc52f405184da013c1968f371a5a37bc7018a5f03da01cc2328a192082177424486010a4217ac3d090d6807b391c2f982950bde007414b82d91e6e00ec2cf8605007a13c42188d8100a2107c02d826323de3a4a028c60509e2108c2f78e470be60a3c17b801d052e08d40608d9b02d6148402840c18846167c2b481130a863a04028cc6b01ad00f6302839d003b17cc2f7801d007a01446c2403d803a39548f08914803b0074723826d046a033401d85ef0bca135408280c1009e158c72a84450896110c06580ff16ae16bc289803d014903fe0278443089608d426a8ec3166a0292028c8170a92014438840cb914e07fc81a40c18be617bc1be80cb04060a5414881010ad2023c525401d819a007408284f1066618ba00ec0c10bde111422480ff250a361400e8a9e81ff033472380c1089209cc222804f061200ec2f780ff0ad2041c54f40ff818200ec77640c1819a00ec72380c11b36460c047804f1b0a09b4176821b01fe0c22060c5f30182167c30482970c0e033401d8e4704d609b41478115020a380c0f6856504ca2a1208ac3350c5d0306233846f08ba0704066803b1c8e09ac0018113018218bc0828431121215940f285f911de243425b8fd282271dac0a0877e820f01dc07fc0ff020e044c1128d190712346a089cd57071227f2083c0ff071e0e0c4fe82251a3d03fe08380ff044a2c041c08afc820f2b641128afa81ff2b6c1c08ae0819b033439e846e819b17bc27b83a9248611ba01dc5ef03d614b401d8107020a3b3427b403b8bde39fc72381eb04da460c027852d1cba366c7918309007614ac7a48fe304d6030426684cb1c06286408180cd0796113c04d80ff1d3612244fe8227103503fe2f781eb0a4614ac6cd80d317c50336135844920f203fc1ee403b8bde07ac29691831b3600ec8248d85020a3e240668edf0e8611ba083cd9b23063612082c23d0756013a080c20f0c1103fe0588a9b2241032e1de87dd064227cc6ed83810edd02fe6e484f681770cb486b40738ff61b2456384f680b7016c4ca807311d20784080865d143207ac136821100ae013c6878391071e25fc68683731a0d01ce08380bb132601cc25b80d880e7016c4ca80bb132603fc03940bb8976016c4ca80bb0b96041447440bb80b62654039caa311d1016e039898700b6266406587c32306013c21a80bb1326366c0a385a104d6030400184c30a2e221437d84570ba638dc82284688177032c2fb84bb1fba16846cd814680e7016c4cc88e900e627dc065859b06b61cb40a385a101e623a40ee848280e7166c4cc9055024624da02dc07300b61f0c05f40738b2e415403981dd11d101ce49b8e8b0cf619bc30e813311d1016e089805b110e261c2cb9055126e17ec0398993097602ea039c5970a062f8c87c826b00e5016e065808f189a158c474804f1e6e016c1368a1920ed044e08980cb189a158c02788e9011e04ec3648f3701ea016c0ee8a888227044c32e80cb1b3604ec4c3808d00fa032c0ec88e91cba09b450c8b4904222ebc5d485630a5a35c402741138cee165c08a888720aa044a08ac115132603fc6ef8986822b1a7433b89870b2e12ec21b8fd10d6e24dc2e7828703b241540478887067a0fa2089c937241223a2065c0cb1335041e01c89868197041c0ed871f0cee032c3e18029002e0764745893705a61f0c0148017220e1c640238aac820f43d44ca40ff8bf20362065c0cb110e265407f810700720c0c0ec825c820f013c249883281ff12f425c899301b309ac00140cb910e032c2f687250c3a20cc25f84b9130e000c2cd835b02f6266401481fb028d032e24987af0d66013a042c4b50cee161a01cce4d010a032c0168e5501b200e4725845f0bb63e441b787fb088e10fc4538e8117590216065808481b3032c06c8085a3060aac04240d98072032c222843f088e0d447c880d91c9503be65d8c7d093232d206cc0f9037a115c0018c45037603643008167245a101474083b52362182c261819303d609b42b281ed21aa2a1c50c84850935036630191e307f60fb48fa40cb8072111421f844706a2391c06584671f223934077836305aa05b417380d881df1a9c3fd82eb01b307ac3e4902900162d940c9835f0ac9032e7768a7703d23d2413f81c5026902167d4835108ce0a8477640399c9a032c1a880391f52)) (q (ReplayFast.packedGroup 6 0x3cc23784f709e601847538a5e806300c407984690bae11bc1ab818d036206a400a81bd04950636234845f08de13cc27b83a51d5e2b12018c0f308d2117c237803109e613dc75783a514bd00c601c80f31efe0c4c30180310b39062e18686088157182c8c883af01563ca20c4c347069611320c1c6c513f23ecc4d5417d81e6042e009846880d301a424f8c7b02162d120bdc4211e5105e625a84b7019902060098080809f0e4c0274175870a013a0b9c389009d05c61c7804e82db10e4027416b8702013a0b0c489009d057e1b3804e82b3125c1e74139892e04e2001c4af0005055e259800282a70f24001415189a2000a0a7c461000505362318002829715843fb413d832e138a093c6010c59046612b821c822b0074212406d869e01b2088c5f9051502961c6804e80ff0a0444d401b8222049c03f8005022a029400d800b1852031a08ac13d022901fe3e681270072013c08c814b000612e4063807f0149052e28486d506ba0a0a09ec4b901b1049e00d815b005904660888055022a17f408c826b000612e405280290bc6116413c801b0e92002a08cc01b001600e40278055022a09ac00184b90052063409e4111822a09ac093401b80360d6c01c8cf70ad6044200dcb59022a201400d87ff153e205c12284491ba5045608a811908b6052c80c800a8297053402a811903ca052c7ca414d822a04640a7814d0015053e3ff8b58829b045408c847d000a13f40f2851902971bb433f90cf0519052686a8a8517de18420a2c871124a051446f4147842a02820a1c7e7000d00be6f680d28017002c01740b9801602e201bc00b006d05060058734826b002c26e41318016197a02ac00b00a904be005835e825b002c206412b8016231a094c00b1cc9049e0058e528243002c613411d8016130208dc00b1d29046600590e0822b002c868410780162052080c00b10a103fe005895c81d3002c49e40d7801627c2069c00b131d03360058a028197002c40740c7801621ca062c00b115d030e00588ca8183002c49340b78016255205ac00b0f69029600588808143002c47140878016243a024c00b1231011e00588f48053002c45c40058016011c4ba8029136600141624047801609e40028047148200a44d988d101ea0a2433e86df2052130c2c28a26808f002c00288d104d6000c02380f5051a19d4363804912ea04b471c84c31c5501260058029019226ca023c00b22b100a60058029008e2902014c00b04d6000c014800511a212e417886090b3e44a48b8404780160014468819f05f6011c07a80b6808f002c002807111a100a600580291482002c1358003144e1164005800511a209ac00184b912ea048413c84c10e5e207c34082b28053002c4ba82790982001446884bd083100160058005005226cc043800b008d00a60058005148200a450484bb008f447c02489748053002c0028a41223e25d4123802f03ca3a2c31f867b096a1bac001858d0a3900160058047005226cc123826b223e02841e19253099a0012050c00b00520b9c4d940478016447c4ba802f03ca3a2c71b826b008e26cc6f5859d0256060c22040478016447c26080470c2900a6014800b12ea011c024c5071261011e0058861008e021c1358003096e282401c8049026d021e0058a410976282401c9197009d011e00584c1005e011c0d38a40808f002c4ba886104d6000c25b8a09009202d402a4029801637640018029096e3114504402980163764894800305a6442408f82f10e5e1b1c005860b1fc2289a00bc00b00ea103c3da401388b6000a005c01700261794005802d008e35fa00cc039010d005e00b80290bca183c0164017807200a400985e50ada0162009c0e90142005c00c81d90ffe04c401481db0e3e19dc85e80030e4a1bd414680f31efe013c05284b71146280400988aa814b000c2fc8f58803317940528302802f0304097801916b23f9c00b40c18016179401482ab054202fe863910a8143002c05040a58b3600e41ad8cf2814300e42cd85e506b6412c318804f005222642b582ab03e901ce1698072812b3e140014081895a000a03bc7410005012640b8f09046a09ac54f82bb158e0122039c603220e0bc438c857f155901466728dbc805f00bc01640498102105c820402f805e012446682d5012901265108049018e000c22c815b12e2048407a87e71ea61e42024c02f02b625c42fd84bd0e6200e4366804f0872288440e848100061ce422d84c31eea1d04522811f185d00be02488cd05f60144017897100ee01cc51e404981ea281425f815b009101ce4d78deb00e613540634073935e0b5403980959d0629148a78971024624b2039c003140a167425b821900e625c203bca05097601ce15c863e80a314944d740499f7e25c201dc0f31f7d00be0178dd9000500be5a38a05096e17e410c89af0ee628845a38a05096e17e4169872f0d8e182c2618be5023e442200ec01d0bde00ec017803d86520e643fb403b846a2d8c0288073007a182430585f30bde007479b803b1c8e13bc42180bf0092152c7e480a8809317cc723823500e606cc04a803d0c1217bc421860b09de012400e8f3700760a9c1b287df009d01ce024803d0c12182c2f985ef003a3cdc11a803b00a213bc42181ad00e60a9c3ee8365009e053c7318aa10fbd01ce30491910a96032a028c049007a) (ReplayFast.packedGroup 6 0xe40108136803700a40058015002e034c2cd802d0056002c014801701a600544fb80f3005a17e400d851f008d00b6014800b002a005c01680d2802f0f4c00b40298052005a017c07500f100a60148015005b004c80c402b8056005401c850f048a15aa015c0150072143c044835b011e002c08d856b04da18c43f085a7014a3ffc229817a8053005c014802b0c3a00541ad802d03b22d6404780550f6e0012015cc4500363a7a014c0150052006c25a84b7005602d400380b70072166c1ad8627153e04da016c265002a19bc30e82331ba201ec21881848057006c00a801719060764745867b0cde187400a8265067e2fc40024029802e00a42fc8279002a19e465c863e805317e407f80170e5e1adc7d886c70e160b6401483b522aa43a2014c015248a38ba00cce0901010056016800b8032005c01480050056002c00a911f174a38c400d8e0f0f323dc2015c5010c25005601480170436001401c81eb025e15b46818147005600540148005002e04bc00580391fd21b9c38586ed0cfe0394173877902da461a015c029000a04bc00590b51fd100a600b8039003201640f3856c804b004c73b4019804a005c2cd801900720d6c2eb80bf209500962b38017007204bc0f5802500aa002c27d812f03d604c40228d2101e6311a012c055001613ec00b85190dda19fc01c868d1d1603cc5af83771a42057c0ad80fe803f022c0ab814d0049005e01785fb003e005c06b84bb0c2a38dc9048048802f00a400b801f090a00ac0798893021500ae017802900363efa00bc01b005e005c7df40298076007c01582d5090a00c40148111021500a6017801f09aa03cc7df81790026119c19e8355005100c6017803b003e1354083802b090a17ec0908037009e004c085817d0a72119c07b8e8f067a19ec357803100aa2abc173806b0522153404380670ada486a01dc03b003e12ec01582d5090a00bc2fd8fbf01e6013419e84bb086e13b48e4901e80771b64030801e805700ec00f802b097600bc7e8869300c612144494063a356016a01dc01f005612ec017803b0215018601785fb109100ae031802a809f13540bc90368057007c01584d5024204fc069403182be013a015c02f01a6007c2fd8031001600ac043404d82220252018c01f005e00c4002802f055a033a018c0d307ee018c0ec91a11d1500a60058f13010d00862cb8e330fc1007e00f802f055a008409a80d9000a00a401780d9055a12dc0674029805e08542fd87ad1fa23d9c7e285ff0cde1bdc34982d90cfe1de46f185770196034c1dc82db1ec62cac0f186188043007c002802f0042048c0604021800a00bc10a801501b20ab4747821f0cf60b6437b86090b3e378c067401f805e007c13c802100162d4490c80548043007c01481010a06165c0188deb0042004c0264031803e00a4018802e805300bc06c80151d1e19ec33a867d0cde1874363864f24320184771801b19aa40a42cf84c300da1c4c063802904c607748c390e907b208ca036c0c503aa035a00fc01f005a01b4017806f006305e4018406f811e165c281806f02020d840098b1480db165c2818101019a00bc15681d917c618fc25b801302a6013636d8b14803f0364017801f01a612dc2838046803f00b4281802f0bf6013431f812d003e45c2026c26d04ca03640178279055a12dc0968087038e483c155821305b208d40fe807f027100c628380c0805f00c4036812d010e00bc2e585cf0bee4444002867b0dd619bc30e8cf50266002a017c0b900da021c096804d0036056c016802f0122377416c8055042609f4305914b0f324302036c15b017201b4178804d005a09b40ee80470092031c094807d00e23624060821301b2182c86084590986047c053407d8bee2934046800480db013403e826d14ba006c368861d0cde0bc413e802d1bba2d3c1198213018e01ec163806d01921804068407d805a013404190ab00aa01b403e80c680db006c03e80910bf2173c06c8287012e030a026c25f009a046a018c0b70142098c0ee806d0062015408e809183ba098c048800b01660564275411d8bf2173c06c8287000e025e76b867a806301b405081dd04c600c42d380970b4a079c10980e9038e173c6ee403180da028408e8031014201b408e82630da21874064814101e63dfa036c4b70976036400340218026140c36d8023004248a40a9806d08d6022205cc0b9223d062e8c88f2882c305cc66e40038006055a0acc5a10009003e00790d4829f2cdc24c8b3c828b33ac6718499191104ae0db89f90cae051203ec07d04da046c5268b4e803f336406c83d30b3e0ab40958005076e181c10d801f04da046c10a8d4c82570f4c2cf82ad0f52169430486071fde363205cc5a3017103467438054819f021c09180b68007457c00140c9819e170205cc363005901e603c8156816310a43b6408b829e054c0ab406381a6099c0434061802a002c02a84fb008b479400540319546002a00fc42702b1005600a9028802f03d4062401580c203cc00a9227008a39a411f401589961334030803101e603241738cd51c8e0c94185801f04b6081442092190a9e156400a80170c7202c418f80d1158901860188e4701e601840d881af061a0c4c0d4818b01720584814842f058211bc234808b0596018c2eb85db002a288c153825b016240d490c812a80c3))) (q (q (ReplayFast.packedGroup 6 0x2d4c288832f09f214e4178873301e6002c2cf857b0c06058c00a8ac9004e1bf405a401580e200e403a825f00e200e4005829f001217e400e8007002a104c018401d80160a7c21b801d12a6018c20988a880eb002c14f8057003a02da02fc04900ae00d4005809f03220be410b860902ca1f7c2d3807508cd015e024803500160a548c886091082096c2a5842b039e0ebc02b807908ca004c047802500e2026402f88c90072114203cc049006a0a543048841039e182c03f807301e2152c12d83af03a207348c8800b021611bc03c80250c0229ac2c9816907e60b9203fc049006a0a54304884106de11bc79b800b00ba0a6452f407780920a5c0c8802480b31eac72d405780920a549258608804b002c012404582be2962015c60708460dfa012c18b0c15008e01280450fb9004606e81df0d061a4c00881dd00ad004605f8304801300440048023006a00ac23280590b3e3f7c13b85b920f61c2a02cc04900220024011800b006a00ac2328547182a0104048807723b2025402c855b00fe017204ac5451dca028c3f940598092004400490310046002c048802b00ee47642328c1500820cf402c855b0a1202f403fc0f7179e0284300840280ef02ec3f585d90522156a015c02b0069008e004801100ee40c4011407780220124004800b006a01d602a856880b32b2c0b08ce880ab00d423280410a5214841a786030bba419c0ae827f15820a3c55b815724b602aa012c4db06420774012402ba06200aa01dc52d1c1500ae08284671b0a117404b402582e62b7a011cd850209002601180110072002439e873b00be3b4c27b809d005600ec009846508ba3ca43b6802500aa043466e8cd708ea1aac48340559b5636cc5e18dc31b7a11e41ed89068077002473b8034805700440048ed30e6e3c2c0288c5b16e208ac0f58c40804b00241d08034801300e40048011004a01dc55440258012008c008803b167600940868aca804b2bc400580fd1676012402e8163005601ec09d80f900ea2aec35480df02ee1f7c04181bf054e2c340c3823903ee195432c86410c7604940bf8f291679008e004801100aa008c005803900ee2aa40128059159501de02480e105261ccc4058eaf015a2aec03b814f209a1db202cc10d1675009657880510092058c04a807b01061f7c59f8b0d00b2081c8c48adf1192382a011c05103d60154008873724c61cec04e873d09ee00cc02f8f0b0072014403f86a9004600d438c80251cee0e849128f290eda051404d80b321fd01fe27b80e700fe0e9c3b2407f81ce01fc1d387d88137029c0ee8d0c80ab0124008803b0e76027404d805f0e7a13dc14a8047212a004c794860a807700240138b3f00b201241488009161a2cec14c8aa9007602bc8c48b2f08ea029a01dc011040a42540118054806300ec01840bf8076458205ec03b030502e601d8148816f00ec09540b58076044a059c03b150d029e01d8a18814b00ec76d40058c5e0012050c03b0eb9025e0a58004812b00ec0dc40919b360012046c03b022a0012045c03b1049022601d836a8087001401d8042810f00ec4e1408380760352040c03b19f901fe01d89f880fb00ec935407b8076416a03cc03b23e101d601d913480e340bc002406f80760b5a036c03b1115019e01d888e80c700ec4c640618076219202ec03b036d016e2ae800480b315840024057807623b201ec5630009006e01d88748013006c0048d7b004f00ec136401b800a002400880490ac2009c01e829900b200ec02b89dd049a26e410284650046006a02ccd77021e316a01ec03b04da34ca013c009004e08240028563007609b40f58d0c804f002401390690e161702013c03b000a158c004802711de09b44238e671aee065c26f84f721a9009e00280090b821c2c33b870d0072158402b8f870512009c19e827708ce28cc00984b7096a242a013c5c10e1619dc8768f8a801300f40088009004e348c02c810f1d5a3102013c20b017a009c02e877080b3348c08b8cb6801300148c18057002238fc7eb8947190a072c5e8800911920ecc2b08b48807b00f4002918303d500f601e820d19f201246918299021e310201ec011007a00d202acb49119100f6002856100ae016401e8467020a11745a4403d807601041a38465212a015404d80f71b3e00f202ccd43022e043c6608ead189101560e781ee807b00ec9358e21036e33a40878c30806b17bc0024011800a17bc008846f074e2a54234845f183e00d45fb810f1e3e2f5a01ac01108de0e9c54a8117183d00466108c1f002200d460c81731e6e2a5201ac0111cbe308401e8011983e305c0b88a9500ca00446088c1f182e05c454a9049000200d41158bfe802300ec60b8c21183e05c454a816b18321c1c00889dd1c2d01468c18004809f00ec02d402b807600aa026cc3119d204240868bf6809317cc00240199dea0062023ce55000901160ba83208077391c0024037a24e1132018c8ed134e05bc4d4402d807221a2015c155036d00a60028e47036e00a40028a5b1c8e0994131916110ca12f45f0861711ce00e40b6402984c649aa010c485098a33b2007c00f0ac900762fc8fd880370dec082401781de04f40288d290932323200ac86f15462312005c01d000b002c014801701a6006c62280e9002a00140918046802b002c0148015002e034c00d8637188a) (ReplayFast.packedGroup 5 0x2c02e800314be00d40498ed31e6e001400780f5000200240098199000d0056024800d052e002c02e800314be1c6c01a400781ea002400080070336004e5fc8bf3087a2fd2003c007006202047df400f8092003414b800b00ba000c52f8059006a024c7698f37051e001402b89150f3e003c13c801300da0184033804f090a423c044803d0c6a0112009c035001601740018a5f0126099c03e886f009a10dc016816c801f218c133801a801b0034007860b0006015c7578368801f015c1408e6f054d003600180570bb20a9c03b810a800b015c01a827d05e21c748c88609054e175c7ef811901d5000e02b803500160054006807301f203dc00185db08ba11940098217000a04e43038053001e011c2d88065020a0f440438127006d003e1bf802b0039000e0068073002a00d423381811e6e00ec0018077001e180c0b380270151003e00a8017001e00e42ce4017801e000c01a84670076003407b80f9001615a400b8c1506961d3463380a0802f012401a8f3701e6015c005844d001200fc05d87eb051e008c75c8024801f0124233800b01220152001c03508ce3cdc00680f701f201cc07980570016005c01780030c12182c5d6859f02a209fc3ef8ac10e9a2adc2b4818902ae1b5c0048f350c4a036c076825f1d1e1c3c33d4003809200bc00b803508ce00ec79b800d01ee03e4039801501e6002c16c828f052e0cb42858071007218ac0018009023e3cd40a185650fce10dc1f78952801b002c02e8057006a003c00c800d23ee038454680e71e6e009c37e4019801e1fec205800b00ba015c01a80fb0cb6010401985390bb6004c10b8077000a1bf4303804b00a60412007c0490816002c02e801500ae00d400c80fb0cb6010401985390bb6004c10b8bad00ee00143038053020a3c9401581ed00b6011c00780288033002c02e801500ae00d4006828123ee038454680e7054e148479b82d905e2159447080b8802b015c01a805f0e66005400984670a7200bc00b8019068e1f7c58a82a70602144417880f701c6007c2c0806f0c0500662b480190f75005e01a801308ce00bc290806b18d5005602f873301e6002c01282d905e200542eb845d08ca489400286070b3e005c21885f9001616e47ee80850e15005e01a860700a6002c082850d1da6023402c86a700a200e48fa80b103d6164c10980170166435401080a70f19005e00b81de800b3ca40bd8005003b027439d8104802b012402f8025051e1ccc0798057006a002c2ee84671c2a148479b80710c56002400a86071e523afc03d81ed0b6e01a200ac049006a017c012828f00ae385423385dd0a4201c43158f37067a)) (q (ReplayFast.packedGroup 2 0x29cc001804308d1000600080050006015c01a800b000e065c04680a500f6020c5358a73021611bc234845d08be00342b781031e52175c300860706fe39cc2cf848b001200e453c80708013002c16c85f9000a1db42c9808b042612dc3748010800f000c01a810b08de01dc79b8a5e8003012400a800d052e) (ReplayFast.packedGroup 0 0x714d6002c03d80011e12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26961 : (runProg 6 (evenMask 217) (s26961,get4 s26961 0) p26961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h52 h56 h64 h76 h84 h86 h90 h91 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26961 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4526,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z958 91),Z5734,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1972 u110 110),(R Z7093 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨Z288,Z4977,Z288,Z288⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6727 u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2247,Z7295,Z2247,Z2247⟩,Z3589⟩,⟨⟨(R Z519 u27 27),(R Z5133 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6825 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7508 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3809⟩,⟨⟨(R u7 Z725 7),Z5593,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z6927,Z1820,Z1820⟩,⟨Z2751,(R (R Z7739 u28 28) u52 52),Z2751,Z2751⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4599 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),(R Z5805 u107 107),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2012 71),(R Z7165 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),Z5000,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6753,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2320,(R Z7343 u28 28),Z2320,Z2320⟩,Z3633⟩,⟨⟨Z609,(R Z5168 u84 84),Z609,Z609⟩,⟨(R Z1658 u128 128),(R (R Z6846 u28 28) u52 52),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2589,(R Z7550 u52 52),Z2589,Z2589⟩,Z3860⟩,⟨⟨(R u12 Z775 12),Z5627,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1854,Z6976,Z1854,Z1854⟩,⟨(R u56 Z2826 56),(R (R Z7792 u52 52) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4394⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4650,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5848,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z7210,Z2058,Z2058⟩,Z3443⟩,⟨⟨(R u7 Z342 7),Z5032,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,Z6780,Z1485,Z1485⟩,⟨(R Z2370 u42 42),Z7418,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3716⟩,⟨⟨Z657,(R Z5523 u107 107),Z657,Z657⟩,⟨Z1724,(R Z6878 u108 108),Z1724,Z1724⟩,⟨(R Z2635 u52 52),(R Z7614 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3955⟩,⟨⟨(R u1 Z814 1),Z5661,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,Z7024,Z1900,Z1900⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7838 u52 52) u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4716,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1193 22),Z6471,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u121 Z2126 121),Z7247,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3512⟩,⟨⟨(R u65 Z415 65),(R Z5111 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1580 91),(R Z6802 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2469,(R Z7472 u52 52),Z2469,Z2469⟩,Z3763⟩,⟨⟨Z689,Z5560,Z689,Z689⟩,⟨(R u106 Z1758 106),(R Z6897 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,(R Z7688 u28 28),Z2700,Z2700⟩,(R Z4134 u84 84)⟩,⟨⟨(R u26 Z879 26),Z5696,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1939,Z7056,Z1939,Z1939⟩,(R u57 Z3021 57),(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,Z5748,Z973,Z973⟩,⟨Z1977,Z7112,Z1977,Z1977⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z296 u86 86),Z4983,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6734,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z7302,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3595⟩,⟨⟨(R u12 Z550 12),(R Z5140 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1633,Z6832,Z1633,Z1633⟩,⟨(R u121 Z2544 121),Z7515,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3826⟩,⟨⟨(R u71 Z740 71),Z5600,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z6933,Z1827,Z1827⟩,⟨Z2761,(R Z7749 u28 28),Z2761,Z2761⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4607 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1082 22),Z5817,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u71 Z2019 71),Z7176,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380⟩,⟨⟨(R u71 Z329 71),Z5006,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1427 91),Z6759,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,(R Z7379 u108 108),Z2336,Z2336⟩,Z3647⟩,⟨⟨Z628,(R Z5178 u84 84),Z628,Z628⟩,⟨(R u65 Z1689 65),(R Z6859 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z7561 u108 108),Z2598,Z2598⟩,Z3864⟩,⟨⟨Z794,Z5633,Z794,Z794⟩,⟨Z1863,Z6985,Z1863,Z1863⟩,⟨Z2863,(R Z7801 u52 52),Z2863,Z2863⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6015 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z7222,Z2071,Z2071⟩,Z3452⟩,⟨⟨(R u71 Z362 71),Z5038,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1496 u125 125),Z6786,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2430 127),(R Z7434 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3737⟩,⟨⟨(R Z673 u30 30),Z5527,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1741,Z6885,Z1741,Z1741⟩,⟨Z2645,(R (R Z7628 u52 52) u108 108),Z2645,Z2645⟩,Z4076⟩,⟨⟨(R u65 Z845 65),(R Z5675 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z7038,Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R (R Z7849 u52 52) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4442⟩⟩,⟨⟨⟨Z194,(R Z4910 u84 84),Z194,Z194⟩,⟨(R u56 Z1202 56),Z6713,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7265,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R u65 Z424 65),(R (R Z5118 u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1588 127),(R Z6808 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2478 u64 64),(R Z7479 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3778⟩,⟨⟨(R Z700 u110 110),Z5567,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1779,Z6903,Z1779,Z1779⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7693 u28 28) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4139 u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5717 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1950 u54 54),Z7068,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5792 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z7123,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318⟩,⟨⟨(R u7 Z306 7),Z4987,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),Z6740,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2261 12),Z7326,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3613⟩,⟨⟨(R u12 Z557 12),(R (R Z5157 u84 84) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1643,Z6836,Z1643,Z1643⟩,⟨(R u121 Z2551 121),Z7519,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R Z5617 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z6939,Z1836,Z1836⟩,⟨(R Z2769 u125 125),(R (R Z7757 u28 28) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4623,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),Z5823,(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨Z2030,Z7197,Z2030,Z2030⟩,Z3386⟩,⟨⟨(R u71 Z333 71),(R Z5021 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1469 u30 30),Z6763,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7398,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3666⟩,⟨⟨Z644,(R Z5188 u84 84),Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z6865 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),Z7582,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3874⟩,⟨⟨Z804,Z5645,Z804,Z804⟩,⟨(R Z1869 u108 108),(R Z6995 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2868 127),(R (R Z7813 u52 52) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4414⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6247,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z7232,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3458⟩,⟨⟨(R u71 Z366 71),Z5052,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1530 126),Z6793,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2443 127),(R Z7440 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3749⟩,⟨⟨(R Z677 u30 30),Z5535,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u106 Z1749 106),Z6889,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,(R Z7641 u52 52),Z2658,Z2658⟩,Z4091⟩,⟨⟨(R u65 Z853 65),Z5681,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R Z7043 u28 28),Z1923,Z1923⟩,(R u57 Z2946 57),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u86 86) u120 120),Z6717,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2194,(R Z7276 u52 52),Z2194,Z2194⟩,Z3533⟩,⟨⟨(R u65 Z431 65),(R Z5122 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6813,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7485 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3786⟩,⟨⟨(R Z704 u110 110),Z5575,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1794,Z6912,Z1794,Z1794⟩,⟨Z2735,(R Z7708 u108 108),Z2735,Z2735⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5723 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1956,(R Z7072 u28 28),Z1956,Z1956⟩,(R (R (R Z3119 u122 122) u123 123) u128 128),Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4591 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,(R Z5798 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z7153,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u71 Z320 71),Z4995,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1375 91),Z6745,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2310,Z7336,Z2310,Z2310⟩,Z3618⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5163 u84 84) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1654 u128 128),(R Z6841 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7539,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u12 Z770 12),(R Z5621 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1847,(R Z6955 u108 108),Z1847,Z1847⟩,⟨(R u126 Z2806 126),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4631,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5830,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z7201,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3425⟩,⟨⟨(R u7 Z338 7),(R Z5027 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1475,Z6772,Z1475,Z1475⟩,⟨(R u62 Z2358 62),(R Z7407 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3675⟩,⟨⟨Z651,Z5513,Z651,Z651⟩,⟨(R u65 Z1704 65),(R Z6870 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u122 122),(R (R Z7595 u28 28) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3878⟩,⟨⟨Z808,Z5656,Z808,Z808⟩,⟨Z1885,Z7016,Z1885,Z1885⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7827 u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4424⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4687,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1172 71),Z6331,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z7241,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503⟩,⟨⟨(R u71 Z370 71),(R (R Z5106 u84 84) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,Z6798,Z1553,Z1553⟩,⟨Z2461,(R Z7464 u108 108),Z2461,Z2461⟩,Z3759⟩,⟨⟨Z681,(R Z5552 u107 107),Z681,Z681⟩,⟨Z1754,Z6893,Z1754,Z1754⟩,⟨(R Z2664 u123 123),(R Z7663 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z4103⟩,⟨⟨Z864,Z5687,Z864,Z864⟩,⟨Z1928,(R Z7049 u108 108),Z1928,Z1928⟩,(R u121 Z2962 121),Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4968,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6723,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2207,(R (R Z7288 u52 52) u108 108),Z2207,Z2207⟩,Z3566⟩,⟨⟨(R u106 Z484 106),(R (R Z5129 u84 84) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z6818,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2507,Z7496,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R Z5589 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),Z6920,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2744 u54 54),Z7724,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4162 u84 84)⟩,⟨⟨Z940,Z5728,Z940,Z940⟩,⟨Z1963,(R Z7078 u108 108),Z1963,Z1963⟩,(R u62 (R u57 Z3130 57) 62),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4527,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z961 91),Z5736,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1974 u110 110),Z7096,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z291,Z4979,Z291,Z291⟩,⟨(R u121 Z1279 121),Z6731,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z7299,Z2248,Z2248⟩,Z3591⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5134 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6829 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z7510 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3822⟩,⟨⟨(R u71 Z733 71),Z5594,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R Z6930 u52 52),Z1822,Z1822⟩,⟨Z2755,(R Z7741 u28 28),Z2755,Z2755⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4600 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1075,(R Z5807 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z7167 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u71 Z326 71),(R Z5003 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6754 u28 28),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2321,Z7347,Z2321,Z2321⟩,Z3641⟩,⟨⟨Z620,(R Z5170 u84 84),Z620,Z620⟩,⟨(R u1 Z1663 1),(R Z6852 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,(R Z7557 u108 108),Z2590,Z2590⟩,Z3861⟩,⟨⟨(R u12 Z777 12),Z5628,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1856,(R Z6978 u108 108),Z1856,Z1856⟩,⟨(R u56 Z2831 56),Z7798,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z7211 u108 108),Z2061,Z2061⟩,Z3445⟩,⟨⟨(R u7 Z343 7),Z5034,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6782,Z1487,Z1487⟩,⟨Z2401,(R Z7419 u108 108),Z2401,Z2401⟩,Z3719⟩,⟨⟨Z663,Z5524,Z663,Z663⟩,⟨(R Z1734 u42 42),(R (R Z6879 u52 52) u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2640,(R Z7623 u108 108),Z2640,Z2640⟩,(R Z4052 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5672 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z7027 u108 108),Z1902,Z1902⟩,⟨(R u57 Z2938 57),(R Z7843 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4907 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 (R u22 Z1195 22) 56),Z6515,(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R u121 Z2128 121),(R Z7250 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3515⟩,⟨⟨(R u65 Z418 65),(R Z5113 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1583 127),Z6803,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2472,Z7474,Z2472,Z2472⟩,Z3764⟩,⟨⟨Z690,Z5562,Z690,Z690⟩,⟨Z1761,Z6898,Z1761,Z1761⟩,⟨Z2706,(R Z7689 u28 28),Z2706,Z2706⟩,(R Z4135 u84 84)⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z5698,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R Z1945 u54 54),Z7060,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z3032 57),Z4483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4535,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5789 u107 107),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z7114 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z297 u86 86),Z4984,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6735,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2252 12),Z7314,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3596⟩,⟨⟨(R u12 Z551 12),(R Z5141 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1637,Z6833,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z7516,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3827⟩,⟨⟨(R u71 Z742 71),Z5601,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z6934,Z1829,Z1829⟩,⟨Z2764,(R (R Z7750 u28 28) u108 108),Z2764,Z2764⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1088 22),Z5818,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u71 Z2021 71),Z7188,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨(R u71 Z330 71),Z5007,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6760 u108 108),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R Z7384 u108 108),Z2339,Z2339⟩,Z3649⟩,⟨⟨Z631,(R Z5179 u84 84),Z631,Z631⟩,⟨(R u65 Z1692 65),Z6860,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R (R Z7562 u52 52) u108 108),Z2599,Z2599⟩,Z3866⟩,⟨⟨Z798,Z5634,Z798,Z798⟩,⟨(R Z1866 u108 108),Z6986,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2864,(R Z7808 u108 108),Z2864,Z2864⟩,Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4659,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z6039,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z7223 u108 108),Z2074,Z2074⟩,Z3454⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1497 u125 125),Z6788,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),Z7436,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3738⟩,⟨⟨Z674,Z5528,Z674,Z674⟩,⟨(R u106 Z1743 106),Z6886,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2646,(R Z7633 u28 28),Z2646,Z2646⟩,Z4079⟩,⟨⟨(R u65 Z847 65),(R Z5676 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z7039,Z1919,Z1919⟩,(R u57 Z2942 57),Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u86 86),Z6714,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7268 u108 108),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3528⟩,⟨⟨(R u65 Z427 65),(R Z5119 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1589 127),Z6810,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2479 u64 64),Z7480,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3780⟩,⟨⟨(R Z701 u110 110),Z5568,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1787,Z6905,Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7695 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4140 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5718 u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1951,Z7069,Z1951,Z1951⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5794 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z7124 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),Z4991,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1370 91),Z6741,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u12 Z2262 12),Z7332,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3615⟩,⟨⟨(R u12 Z559 12),(R (R Z5158 u84 84) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1644,(R Z6837 u52 52),Z1644,Z1644⟩,⟨Z2556,(R Z7520 u52 52),Z2556,Z2556⟩,Z3831⟩,⟨⟨(R u71 Z749 71),(R Z5618 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),Z6940,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2770 u125 125),(R (R Z7759 u28 28) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4624,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),Z5824,(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨(R u56 Z2038 56),(R Z7198 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3388⟩,⟨⟨Z334,(R Z5022 u107 107),Z334,Z334⟩,⟨(R Z1470 u30 30),Z6764,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7400,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z646,Z5509,Z646,Z646⟩,⟨(R u65 Z1700 65),Z6866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),Z7583,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3875⟩,⟨⟨(R Z805 u76 76),Z5648,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1870 u108 108),(R (R Z6997 u28 28) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2869 127),(R Z7823 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z7234 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3498⟩,⟨⟨(R u71 Z367 71),(R Z5102 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1536 126),Z6794,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),(R Z7442 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3754⟩,⟨⟨(R Z678 u30 30),Z5536,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1750,Z6890,Z1750,Z1750⟩,⟨(R Z2660 u123 123),(R (R Z7648 u28 28) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z4095⟩,⟨⟨(R u65 Z854 65),Z5682,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z7046,Z1924,Z1924⟩,(R u57 Z2947 57),Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6718,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R Z7279 u108 108),Z2196,Z2196⟩,Z3534⟩,⟨⟨Z440,(R Z5123 u84 84),Z440,Z440⟩,⟨(R u127 Z1594 127),(R Z6814 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7491 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3787⟩,⟨⟨(R u7 Z707 7),Z5579,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u107 107),(R Z6913 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2740 u54 54),Z7713,(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5725,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1957,Z7074,Z1957,Z1957⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4592 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z5800 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1997 7),(R Z7154 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3333⟩,⟨⟨(R u71 Z321 71),Z4996,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1378 91),Z6749,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2316,Z7337,Z2316,Z2316⟩,Z3619⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5165 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1655 u128 128),(R Z6843 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7542 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u12 Z771 12),(R Z5623 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1848,(R Z6957 u52 52),Z1848,Z1848⟩,⟨(R u126 Z2815 126),(R (R Z7768 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5833,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2049 56),Z7202,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3427⟩,⟨⟨(R u7 Z339 7),Z5029,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1476,Z6774,Z1476,Z1476⟩,⟨(R u62 Z2362 62),Z7408,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3677⟩,⟨⟨Z652,Z5514,Z652,Z652⟩,⟨Z1706,(R Z6874 u108 108),Z1706,Z1706⟩,⟨Z2613,Z7605,Z2613,Z2613⟩,Z3879⟩,⟨⟨(R Z809 u76 76),Z5657,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1893,Z7017,Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7828 u52 52) u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4426⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4695,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1174 71),(R Z6335 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7243,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3505⟩,⟨⟨Z386,(R Z5107 u84 84),Z386,Z386⟩,⟨Z1555,Z6799,Z1555,Z1555⟩,⟨Z2463,Z7465,Z2463,Z2463⟩,Z3760⟩,⟨⟨Z683,(R Z5554 u107 107),Z683,Z683⟩,⟨(R u106 Z1755 106),Z6894,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2665 u123 123),(R Z7669 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4107⟩,⟨⟨(R u26 Z873 26),Z5688,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1931,Z7052,Z1931,Z1931⟩,(R u121 Z2963 121),Z4463⟩⟩,⟨⟨⟨Z247,Z4971,Z247,Z247⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6724,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2209,(R Z7289 u108 108),Z2209,Z2209⟩,Z3568⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5130 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,Z6821,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z7497 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R u7 Z720 7),Z5590,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),Z6924,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2746,(R Z7725 u52 52),Z2746,Z2746⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z942 u27 27),Z5730,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1966,Z7082,Z1966,Z1966⟩,(R u62 (R u57 Z3131 57) 62),(R Z4520 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5741,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u110 110),Z7102,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z294 u86 86),Z4980,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u121 Z1280 121),Z6732,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z7300,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3593⟩,⟨⟨(R u12 Z547 12),(R Z5136 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6830,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7512 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨(R u71 Z736 71),Z5596,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,Z6931,Z1823,Z1823⟩,⟨Z2757,(R (R Z7744 u28 28) u108 108),Z2757,Z2757⟩,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4602 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1077 22),(R Z5809 u107 107),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u71 Z2016 71),(R (R Z7168 u52 52) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372⟩,⟨⟨(R u71 Z327 71),Z5004,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6756,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2332,(R (R Z7360 u28 28) u52 52),Z2332,Z2332⟩,Z3642⟩,⟨⟨Z621,(R Z5172 u84 84),Z621,Z621⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,Z7558,Z2592,Z2592⟩,Z3862⟩,⟨⟨Z787,Z5630,Z787,Z787⟩,⟨Z1857,(R Z6980 u52 52),Z1857,Z1857⟩,⟨(R Z2851 u63 63),(R Z7799 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4396⟩⟩,⟨⟨⟨Z88,Z4654,Z88,Z88⟩,⟨(R u7 Z1146 7),Z5858,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R Z7213 u52 52),Z2067,Z2067⟩,Z3446⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,(R Z6783 u28 28),Z1490,Z1490⟩,⟨Z2402,(R Z7421 u52 52),Z2402,Z2402⟩,Z3725⟩,⟨⟨Z667,Z5525,Z667,Z667⟩,⟨Z1735,(R Z6880 u108 108),Z1735,Z1735⟩,⟨Z2642,(R Z7625 u52 52),Z2642,Z2642⟩,Z4071⟩,⟨⟨(R u65 Z840 65),(R Z5673 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,(R (R Z7032 u52 52) u108 108),Z1903,Z1903⟩,⟨(R u57 Z2939 57),(R (R Z7844 u52 52) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4438⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4908 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z6527 u52 52),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R u106 Z2171 106),(R (R Z7253 u28 28) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R Z5115 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1585 91),(R Z6804 u52 52),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2475 u64 64),(R Z7475 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3775⟩,⟨⟨Z692,Z5564,Z692,Z692⟩,⟨Z1767,(R Z6899 u52 52),Z1767,Z1767⟩,⟨(R Z2713 u120 120),(R Z7690 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z5700,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R Z1948 u54 54),Z7061,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3071,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5790 u107 107),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z7118 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R Z298 u86 86),Z4985,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6737,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z7316 u108 108),Z2259,Z2259⟩,Z3610⟩,⟨⟨(R u12 Z553 12),(R Z5142 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1638,Z6834,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z7517,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3828⟩,⟨⟨(R u71 Z745 71),Z5602,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z6935,Z1831,Z1831⟩,⟨(R Z2766 u125 125),(R Z7751 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4615 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5819,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7191,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨(R u71 Z331 71),Z5008,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,Z6761,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z7385,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z632,(R Z5181 u84 84),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z6861 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z7578 u28 28),Z2602,Z2602⟩,Z3868⟩,⟨⟨Z799,Z5636,Z799,Z799⟩,⟨Z1867,(R Z6988 u108 108),Z1867,Z1867⟩,⟨(R u127 Z2865 127),(R Z7810 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z6059,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),Z7224,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3455⟩,⟨⟨(R u71 Z364 71),Z5045,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1498 u125 125),(R Z6789 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),Z7437,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3739⟩,⟨⟨(R Z675 u30 30),Z5530,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1744,Z6887,Z1744,Z1744⟩,⟨Z2651,Z7637,Z2651,Z2651⟩,Z4080⟩,⟨⟨(R u65 Z849 65),(R Z5678 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,Z7040,Z1920,Z1920⟩,(R u57 Z2943 57),Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z6715,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7273,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3530⟩,⟨⟨(R u65 Z428 65),(R Z5120 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),Z6811,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2480 u64 64),(R Z7483 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3783⟩,⟨⟨(R Z702 u110 110),Z5570,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1788,Z6906,Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z7705,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5719 u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1953,Z7070,Z1953,Z1953⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1032 22),(R Z5796 u107 107),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u7 Z1993 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R Z4993 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1372 91),Z6743,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2263 u42 42),(R Z7333 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3616⟩,⟨⟨(R u12 Z561 12),(R (R Z5159 u84 84) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1646,Z6838,Z1646,Z1646⟩,⟨Z2560,(R (R Z7527 u28 28) u108 108),Z2560,Z2560⟩,Z3832⟩,⟨⟨(R u71 Z751 71),(R Z5619 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),Z6941,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2771 u125 125),(R (R Z7761 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4627,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5826,Z1129,Z1129⟩,⟨(R u56 Z2042 56),Z7199,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3390⟩,⟨⟨(R u7 Z335 7),(R Z5023 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1471 u30 30),Z6767,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),Z7405,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3671⟩,⟨⟨Z647,Z5510,Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z6867 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),(R Z7584 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3876⟩,⟨⟨(R Z806 u76 76),(R Z5654 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R (R Z6999 u28 28) u52 52),Z1871,Z1871⟩,⟨(R Z2874 u120 120),Z7824,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4679,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z6275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R Z7238 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3500⟩,⟨⟨(R u71 Z368 71),(R Z5103 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1542 126),Z6795,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z7461,Z2454,Z2454⟩,Z3756⟩,⟨⟨Z679,Z5540,Z679,Z679⟩,⟨(R u106 Z1752 106),(R Z6891 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2661 u123 123),(R (R Z7650 u28 28) u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z4098⟩,⟨⟨(R u65 Z856 65),Z5683,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z7047,Z1925,Z1925⟩,(R (R u57 Z2948 57) u58 58),Z4454⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4966,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z6719,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2198,(R Z7283 u108 108),Z2198,Z2198⟩,Z3563⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5125 u84 84),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u127 Z1595 127),Z6815,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7494,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3789⟩,⟨⟨(R u7 Z713 7),Z5582,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z6918,Z1814,Z1814⟩,⟨(R Z2741 u54 54),(R Z7714 u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨Z917,Z5726,Z917,Z917⟩,⟨Z1960,Z7075,Z1960,Z1960⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4594 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z5802 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2007 71),(R Z7159 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3335⟩,⟨⟨(R u71 Z322 71),Z4997,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1384 91),Z6750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2318,Z7338,Z2318,Z2318⟩,Z3620⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5166 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1656 u128 128),(R (R Z6844 u28 28) u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7547,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z773,Z5625,Z773,Z773⟩,⟨Z1850,(R Z6967 u108 108),Z1850,Z1850⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z7778 u108 108),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4643,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5841,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z7203,Z2052,Z2052⟩,Z3430⟩,⟨⟨(R u7 Z340 7),Z5030,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1481,(R Z6775 u108 108),Z1481,Z1481⟩,⟨(R u62 Z2364 62),(R Z7409 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3679⟩,⟨⟨Z653,Z5519,Z653,Z653⟩,⟨Z1712,Z6875,Z1712,Z1712⟩,⟨Z2632,(R Z7608 u108 108),Z2632,Z2632⟩,Z3881⟩,⟨⟨(R Z810 u76 76),Z5658,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,(R Z7018 u108 108),Z1897,Z1897⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7833 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4427⟩⟩,⟨⟨⟨Z164,Z4704,Z164,Z164⟩,⟨(R u71 Z1175 71),Z6359,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7244 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3509⟩,⟨⟨Z387,(R Z5108 u84 84),Z387,Z387⟩,⟨(R Z1574 u27 27),Z6800,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2465,Z7469,Z2465,Z2465⟩,Z3761⟩,⟨⟨Z684,(R Z5557 u107 107),Z684,Z684⟩,⟨(R u106 Z1756 106),Z6895,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2694,Z7673,Z2694,Z2694⟩,Z4114⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z5689,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1935,Z7054,Z1935,Z1935⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4472⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4972,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6725,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,Z7293,Z2212,Z2212⟩,Z3569⟩,⟨⟨Z493,(R Z5131 u84 84),Z493,Z493⟩,⟨Z1614,Z6822,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z7498,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R u7 Z722 7),Z5591,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6925,Z1818,Z1818⟩,⟨Z2748,(R Z7727 u108 108),Z2748,Z2748⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z943 u27 27),Z5732,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,Z7084,Z1969,Z1969⟩,(R u62 Z3182 62),Z4523⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5745,Z971,Z971⟩,⟨(R Z1976 u110 110),(R Z7103 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z295,(R Z4982 u107 107),Z295,Z295⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6733,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z7301,Z2250,Z2250⟩,Z3594⟩,⟨⟨(R u12 Z548 12),(R (R Z5139 u84 84) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6831,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z7514,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩,⟨⟨(R u71 Z739 71),(R Z5599 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z6932,Z1825,Z1825⟩,⟨Z2758,(R (R Z7746 u28 28) u52 52),Z2758,Z2758⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4603 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1079 22),(R Z5812 u107 107),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u71 Z2018 71),(R Z7169 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),Z5005,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6757,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2334,Z7364,Z2334,Z2334⟩,Z3644⟩,⟨⟨Z625,(R Z5176 u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z7559 u52 52),Z2596,Z2596⟩,Z3863⟩,⟨⟨Z788,Z5632,Z788,Z788⟩,⟨Z1860,(R Z6982 u28 28),Z1860,Z1860⟩,⟨(R u127 Z2862 127),Z7800,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4398⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4655,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5864,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z7216,Z2069,Z2069⟩,Z3447⟩,⟨⟨(R u71 Z361 71),Z5037,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1495 u125 125),Z6785,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2425 u63 63),Z7428,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3733⟩,⟨⟨Z670,Z5526,Z670,Z670⟩,⟨(R u106 Z1740 106),Z6884,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2643,(R Z7627 u108 108),Z2643,Z2643⟩,Z4075⟩,⟨⟨(R u65 Z843 65),(R Z5674 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R Z7033 u108 108),Z1905,Z1905⟩,⟨(R u57 Z2940 57),(R Z7848 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4439⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4909 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u56 Z1200 56),(R (R Z6695 u52 52) u108 108),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7254 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R u65 Z422 65),(R Z5116 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z6807,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R Z2477 u64 64),Z7476,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3776⟩,⟨⟨Z695,Z5566,Z695,Z695⟩,⟨Z1773,Z6900,Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7692 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u26 Z884 26),Z5703,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1949 u54 54),Z7063,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5791 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z7121,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z304 7),Z4986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1368 91),(R Z6738 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2260 12),Z7320,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3611⟩,⟨⟨(R u12 Z555 12),(R Z5146 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1640,(R Z6835 u108 108),Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R Z7518 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨(R u71 Z746 71),Z5606,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z6938,Z1833,Z1833⟩,⟨(R Z2767 u125 125),(R (R Z7752 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4621,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z5821,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z7192 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨(R u71 Z332 71),Z5010,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z6762 u52 52),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7393 u52 52) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3656⟩,⟨⟨Z635,(R Z5185 u84 84),Z635,Z635⟩,⟨(R u65 Z1695 65),Z6864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z7581,Z2605,Z2605⟩,Z3873⟩,⟨⟨Z800,Z5641,Z800,Z800⟩,⟨(R Z1868 u108 108),(R Z6990 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2866 127),(R Z7812 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z6079,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),Z7227,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3456⟩,⟨⟨(R u71 Z365 71),Z5049,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1499 u125 125),Z6792,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z7439,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3741⟩,⟨⟨(R Z676 u30 30),Z5534,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 Z1746 106),Z6888,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2652,(R Z7639 u108 108),Z2652,Z2652⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5680,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1921,Z7041,Z1921,Z1921⟩,(R u57 Z2944 57),Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z6716,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7274 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3531⟩,⟨⟨(R u65 Z430 65),(R Z5121 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),Z6812,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2489,(R (R Z7484 u52 52) u108 108),Z2489,Z2489⟩,Z3784⟩,⟨⟨(R Z703 u110 110),Z5573,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1790,Z6911,Z1790,Z1790⟩,⟨Z2719,Z7707,Z2719,Z2719⟩,(R Z4144 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5720 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,Z7071,Z1954,Z1954⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4590 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5797 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7147,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u71 Z319 71),Z4994,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1373 91),(R Z6744 u108 108),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,Z7334,Z2295,Z2295⟩,Z3617⟩,⟨⟨(R u12 Z564 12),(R (R Z5160 u84 84) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1649,(R Z6840 u28 28),Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7529 u28 28) u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨Z758,(R Z5620 u107 107),Z758,Z758⟩,⟨Z1845,(R Z6942 u108 108),Z1845,Z1845⟩,⟨(R u126 Z2803 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4628,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5828,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z7200 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3424⟩,⟨⟨(R u7 Z336 7),(R Z5024 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u30 30),Z6768,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z7406,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3672⟩,⟨⟨Z649,(R Z5512 u107 107),Z649,Z649⟩,⟨(R u65 Z1703 65),Z6869,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),(R Z7586 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3877⟩,⟨⟨(R Z807 u76 76),Z5655,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1879,(R Z7012 u108 108),Z1879,Z1879⟩,⟨(R u56 Z2888 56),(R Z7825 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4422⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨(R u71 Z1171 71),Z6307,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z7240,Z2083,Z2083⟩,Z3501⟩,⟨⟨(R u71 Z369 71),(R Z5104 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6796 u28 28),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2459,Z7463,Z2459,Z2459⟩,Z3758⟩,⟨⟨Z680,(R Z5551 u107 107),Z680,Z680⟩,⟨(R u106 Z1753 106),Z6892,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2663 u123 123),Z7660,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z4099⟩,⟨⟨Z859,Z5685,Z859,Z859⟩,⟨Z1926,Z7048,Z1926,Z1926⟩,(R u121 Z2961 121),Z4455⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4967,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z6720,Z1235,Z1235⟩,⟨Z2204,(R Z7287 u108 108),Z2204,Z2204⟩,Z3564⟩,⟨⟨(R u106 Z473 106),(R Z5127 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6816 u52 52),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7495,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),Z5587,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),Z6919,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2743 u54 54),(R Z7723 u108 108),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R Z4159 u84 84)⟩,⟨⟨(R Z938 u27 27),Z5727,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1962,Z7077,Z1962,Z1962⟩,(R u62 (R u57 Z3129 57) 62),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4598 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u86 86),(R Z5803 u107 107),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u71 Z2010 71),(R Z7163 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3337⟩,⟨⟨(R u71 Z324 71),Z4998,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6751,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2319,Z7342,Z2319,Z2319⟩,Z3632⟩,⟨⟨Z599,(R Z5167 u84 84),Z599,Z599⟩,⟨(R Z1657 u128 128),(R Z6845 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2587,(R Z7548 u108 108),Z2587,Z2587⟩,Z3859⟩,⟨⟨Z774,Z5626,Z774,Z774⟩,⟨Z1851,(R Z6972 u28 28),Z1851,Z1851⟩,⟨Z2825,(R Z7787 u108 108),Z2825,Z2825⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z5845,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z7204,Z2057,Z2057⟩,Z3437⟩,⟨⟨(R u7 Z341 7),Z5031,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,Z6779,Z1484,Z1484⟩,⟨(R u62 Z2368 62),Z7412,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3690⟩,⟨⟨Z654,Z5521,Z654,Z654⟩,⟨Z1718,(R Z6876 u52 52),Z1718,Z1718⟩,⟨(R Z2634 u52 52),Z7613,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3939 u107 107)⟩,⟨⟨Z811,Z5659,Z811,Z811⟩,⟨Z1898,(R Z7023 u108 108),Z1898,Z1898⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7837 u108 108),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4715,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z6395 u52 52),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7245,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3510⟩,⟨⟨(R u1 Z398 1),(R Z5109 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6801,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2467,(R Z7470 u108 108),Z2467,Z2467⟩,Z3762⟩,⟨⟨Z686,Z5559,Z686,Z686⟩,⟨Z1757,Z6896,Z1757,Z1757⟩,⟨Z2695,(R (R Z7683 u52 52) u108 108),Z2695,Z2695⟩,Z4115⟩,⟨⟨(R u22 Z877 22),Z5691,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1937,Z7055,Z1937,Z1937⟩,(R u57 Z3020 57),(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z269,Z4973,Z269,Z269⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6726,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2214,Z7294,Z2214,Z2214⟩,Z3570⟩,⟨⟨(R u12 Z500 12),(R Z5132 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6824,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7499 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808⟩,⟨⟨(R u7 Z723 7),Z5592,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z6926,Z1819,Z1819⟩,⟨Z2749,(R (R Z7728 u52 52) u108 108),Z2749,Z2749⟩,(R Z4168 u84 84)⟩,⟨⟨(R u91 Z954 91),Z5733,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1971 u110 110),Z7090,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z4524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26961 ok26961)
