import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s21946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372063002007264231514) (lf 155653) (lf 155653)) (node (lf 106114751783085) (lf 7453178241490100633620) (lf 106114751783085) (lf 106114751783085)) (lf 193520556703776) (lf 3342667)) (node (node (lf 1812111379) (lf 1130500273828397082) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 7674755344256643710998) (lf 140200686117039) (lf 140200686117039)) (lf 1941613) (lf 119857237147676)) (node (node (lf 103914386137229) (lf 1130534361910591562) (lf 103914386137229) (lf 103914386137229)) (node (lf 6107553867) (lf 936849888703545382) (lf 6107553867) (lf 6107553867)) (lf 2056371) (lf 1736788)) (node (node (lf 1035927981531652258) (lf 118760543928328) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 121510599237829) (lf 3227907) (lf 8486529194683838267446))) (node (node (node (lf 2483134469) (lf 134703328296968) (lf 2483134469) (lf 2483134469)) (node (lf 20669825044) (lf 7453250299084138692628) (lf 20669825044) (lf 20669825044)) (lf 15772442787) (lf 3318163)) (node (node (lf 5704491029) (lf 138002265882656) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 882806692369694746) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324303) (lf 119857237147676)) (node (node (lf 1302683) (lf 81366008102920) (lf 1302683) (lf 1302683)) (node (lf 5033730061) (lf 118759605272624) (lf 5033730061) (lf 5033730061)) (lf 7986798647) (lf 136353669906516)) (node (node (lf 24741897609229) (lf 7453151215494289850380) (lf 24741897609229) (lf 24741897609229)) (lf 16644833497) (lf 3326223) (lf 123159932829786))) (node (node (node (lf 95118293082253) (lf 1130511268005314572) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841239) (lf 7674755343157132083220) (lf 105015642841239) (lf 105015642841239)) (lf 61029808136231) (lf 3482023)) (node (node (lf 100615985488019) (lf 138003206160422) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161600707) (lf 104465953177632) (lf 14161600707) (lf 14161600707)) (lf 9372022478413690945710) (lf 8634031075386093895708)) (node (node (lf 6644129827) (lf 936833390257324040) (lf 6644129827) (lf 6644129827)) (node (lf 14027448519) (lf 1071965575314260038) (lf 14027448519) (lf 14027448519)) (lf 16711884985) (lf 139653412798566)) (node (node (lf 8707709976289488486564) (lf 101164465258508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241869909) (lf 3309863) (lf 139653412798566))) (node (node (node (lf 1695919) (lf 1130494776001740822) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 6494019608349008805910) (lf 136352328261814) (lf 136352328261814)) (lf 16711999717) (lf 3416479)) (node (node (lf 1270064574955216914) (lf 138002266783818) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 125358554259588) (lf 972870989006585892) (lf 125358554259588) (lf 125358554259588)) (lf 1007667) (lf 116559775957036)) (node (node (lf 125905692565667) (lf 101166881308680) (lf 125905692565667) (lf 125905692565667)) (lf 6107603027) (lf 2007229) (lf 8634058105779951190060)) (node (node (lf 11879702699) (lf 855785093665898508) (lf 11879702699) (lf 11879702699)) (lf 15101288655) (lf 3424567) (lf 8412724220483030745172)))) (node (node (node (node (lf 1204357) (lf 9372063010803357253738) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 101165002129428) (lf 12953460909) (lf 12953460909)) (lf 15101272273) (lf 3490133)) (node (node (lf 10403094675) (lf 1130514567479771162) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 1071975468637208598) (lf 864796144030826654) (lf 864796144030826654)) (lf 893029) (lf 128653330300956)) (node (node (lf 990895282651873428) (lf 666609712007053320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 58829979639883) (lf 828759099868315690) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056518695862450) (lf 1884262)) (node (node (lf 1342130966160048171) (lf 118761215098888) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9003002018649834406036) (lf 3449251) (lf 119859653066816))) (node (node (node (lf 10000375941) (lf 138002668584968) (lf 10000375941) (lf 10000375941)) (node (lf 65425170161703) (lf 972874286467776532) (lf 65425170161703) (lf 65425170161703)) (lf 1603340847750594628) (lf 3514795)) (node (node (lf 117108525670547) (lf 1130494776941264932) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624304816) (lf 972886381498515482) (lf 106115624304816) (lf 106115624304816)) (lf 110621361574202983892762670) (lf 128653330300956)) (node (node (lf 2214846493) (lf 118757188075528) (lf 2214846493) (lf 2214846493)) (node (lf 7315529741) (lf 882809992917844030) (lf 7315529741) (lf 7315529741)) (lf 16712130743) (lf 136354072559706)) (node (node (lf 103915728511147) (lf 6051207673089068548108) (lf 103915728511147) (lf 103915728511147)) (lf 50033349713947) (lf 3293467) (lf 139652607492186))) (node (node (node (lf 94567664820356) (lf 1130485979774369812) (lf 94567664820356) (lf 94567664820356)) (node (lf 135801968320663) (lf 7453178242589612261398) (lf 135801968320663) (lf 135801968320663)) (lf 15504007335) (lf 3252619)) (node (node (lf 12215107735) (lf 1130512369530224682) (lf 12215107735) (lf 12215107735)) (node (lf 1613893) (lf 114361557975072) (lf 1613893) (lf 1613893)) (lf 16040730801) (lf 8634058096983858167836)) (node (node (lf 15235063971) (lf 14495776776) (lf 15235063971) (lf 15235063971)) (node (lf 1695947) (lf 1071971072872398928) (lf 1695947) (lf 1695947)) (lf 1007723) (lf 105564659515436)) (node (node (lf 8707709976289488437388) (lf 936825693675978764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 794717) (lf 3260715) (lf 8634031095177303195712))) (node (node (node (lf 2214731789) (lf 138001058545686) (lf 2214731789) (lf 2214731789)) (node (lf 12684992669) (lf 855785094336987158) (lf 12684992669) (lf 12684992669)) (lf 1925227) (lf 3539325)) (node (node (lf 119857371906203) (lf 1130512370872401982) (lf 119857371906203) (lf 119857371906203)) (node (lf 843847) (lf 882806693040783396) (lf 843847) (lf 843847)) (lf 13651140118577370775602) (lf 126455380754476)) (node (node (lf 1026915284114751620) (lf 107764488110088) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14295916691) (lf 1126034063100707004) (lf 9150638997438796218412)) (node (node (lf 11745452199) (lf 936849886958714892) (lf 11745452199) (lf 11745452199)) (lf 17114603679) (lf 3277119) (lf 8486529211176512684116)))) (node (node (node (node (lf 1597587) (lf 137999044263944) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 936830091722489876) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 3424599)) (node (node (lf 12013723795) (lf 137999849668640) (lf 12013723795) (lf 12013723795)) (node (lf 1144019320927797406) (lf 909811792090497050) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15906726117) (lf 8043555121041219354652)) (node (node (lf 1302559) (lf 765688905285599240) (lf 1302559) (lf 1302559)) (node (lf 119860593516738) (lf 891813892698193962) (lf 119860593516738) (lf 119860593516738)) (lf 2023543) (lf 123158187999296)) (node (node (lf 129204227498147) (lf 666609712812425228) (lf 129204227498147) (lf 129204227498147)) (lf 188024407867462) (lf 3195149) (lf 136352327729216))) (node (node (node (lf 13221666949) (lf 1103463281961631756) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 909828289731313684) (lf 101717107957927) (lf 101717107957927)) (lf 15369789605) (lf 3506533)) (node (node (lf 116558702747794) (lf 1130514568150859812) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033730115) (lf 909818389160312864) (lf 5033730115) (lf 5033730115)) (lf 16040943791) (lf 8412580074508629049372)) (node (node (lf 6510092321) (lf 936831191234035720) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 891820490707484740) (lf 1695823) (lf 1695823)) (lf 1144050661371723958) (lf 136354475212896)) (node (node (lf 103915460059277) (lf 7453160222693544607756) (lf 103915460059277) (lf 103915460059277)) (lf 14832853195) (lf 3244321) (lf 136354475212896))) (node (node (node (lf 385055) (lf 1130496974890811412) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 118757322391574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781959) (lf 3449251)) (node (node (lf 2214780937) (lf 1130507971886301232) (lf 2214780937) (lf 2214780937)) (node (lf 6778691653) (lf 118760006991904) (lf 6778691653) (lf 6778691653)) (lf 1712305) (lf 8634085118581622439964)) (node (node (lf 12013887651) (lf 118758261948424) (lf 12013887651) (lf 12013887651)) (node (lf 1958095) (lf 972886384317087812) (lf 1958095) (lf 1958095)) (lf 2056411) (lf 126455380754476)) (node (node (lf 4228259887) (lf 972867688861040652) (lf 4228259887) (lf 4228259887)) (lf 761885) (lf 3260721) (lf 9150593972437638709312))) (node (node (node (lf 5435957257) (lf 909809596355919894) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956079) (lf 118759605059606) (lf 69823350956079) (lf 69823350956079)) (lf 131407411962027) (lf 3441023)) (node (node (lf 18143888236565) (lf 1103496271069052996) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436726471) (lf 972886382169604132) (lf 15436726471) (lf 15436726471)) (lf 2007251) (lf 1490998)) (node (node (lf 1324087980348203042) (lf 14497021960) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1531274456545771588) (lf 14093884496544902529086) (lf 119858981978166)) (node (node (lf 16040452263) (lf 828744804740546580) (lf 16040452263) (lf 16040452263)) (lf 123159933730974) (lf 3440961) (lf 9371981933915436531796)))) (node (node (node (node (lf 872488965) (lf 138000118136840) (lf 872488965) (lf 872488965)) (node (lf 100067571941522) (lf 972867689397911572) (lf 100067571941522) (lf 100067571941522)) (lf 15369789635) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 138001460477984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 7453232287984164061210) (lf 175926223028256) (lf 175926223028256)) (lf 15906676909) (lf 8486322014807327686684)) (node (node (lf 2080595991) (lf 936825693675814920) (lf 2080595991) (lf 2080595991)) (node (lf 5436432453) (lf 855785096081817648) (lf 5436432453) (lf 5436432453)) (lf 8121147447) (lf 123159530176596)) (node (node (lf 128654538793122) (lf 828743704692031500) (lf 128654538793122) (lf 128654538793122)) (lf 136354476007636) (lf 3211535) (lf 126458065109076))) (node (node (node (lf 1155085) (lf 137998104789004) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 972881983049285652) (lf 101717107859607) (lf 101717107859607)) (lf 130307497435301) (lf 3457387)) (node (node (lf 1237015) (lf 1130507971215212582) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 118758664650784) (lf 13624713411) (lf 13624713411)) (lf 140203773485287) (lf 8043735265026314502172)) (node (node (lf 2885984291) (lf 101165404733448) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 1071964475802632260) (lf 5302214727) (lf 5302214727)) (lf 25233924214) (lf 136354743648356)) (node (node (lf 130304007577741) (lf 7305604284502109274124) (lf 130304007577741) (lf 130304007577741)) (lf 14698504347) (lf 3227941) (lf 136354743648356))) (node (node (node (lf 1433745) (lf 1130534358286712852) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 7453223278585886048278) (lf 12886417590) (lf 12886417590)) (lf 135805726941383) (lf 3187075)) (node (node (lf 50029725442067) (lf 1130534360165761072) (lf 50029725442067) (lf 50029725442067)) (node (lf 116561454579844) (lf 1071967769371164704) (lf 116561454579844) (lf 116561454579844)) (lf 974931) (lf 9372062967922403770396)) (node (node (lf 3020202019) (lf 792726996127137800) (lf 3020202019) (lf 3020202019)) (lf 15101206673) (lf 2056413) (lf 8043735273822407524396)) (node (node (lf 7449468971) (lf 7674611223571009454092) (lf 7449468971) (lf 7449468971)) (lf 15101305045) (lf 3424565) (lf 8412697198885266473044))) (node (node (node (lf 14026940557) (lf 1130534358420930582) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070564040734) (lf 972881983183503382) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 9224444023324234498218) (lf 100066027552796)) (node (node (lf 10478164982626875768844) (lf 1130517868967493702) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5436399625) (lf 7453277330577507614758) (lf 5436399625) (lf 5436399625)) (lf 2023635) (lf 125356540198966)) (node (node (lf 100067236438178) (lf 118760006991880) (lf 100067236438178) (lf 100067236438178)) (lf 119311307530437) (lf 17114718399) (lf 128655075131446)) (node (node (lf 11215908654132681342992) (lf 972859992816402452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 139652608147614) (lf 3408201) (lf 9371954915616207143002))))) (node (node (node (node (node (lf 286725) (lf 9372063005305799114848) (lf 286725) (lf 286725)) (node (lf 11879702701) (lf 7674539170375017906196) (lf 11879702701) (lf 11879702701)) (lf 1585320401323032608) (lf 3391821)) (node (node (lf 1812127763) (lf 138001058578458) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117023) (lf 972888580253368342) (lf 140200686117023) (lf 140200686117023)) (lf 7315742821) (lf 123155772080156)) (node (node (lf 121506572181645) (lf 118761215451216) (lf 121506572181645) (lf 121506572181645)) (node (lf 7181295691) (lf 118759605190694) (lf 7181295691) (lf 7181295691)) (lf 1859795) (lf 1785946)) (node (node (lf 1400875) (lf 936859778536783880) (lf 1400875) (lf 1400875)) (lf 119311307415701) (lf 3252619) (lf 9150620988537844842550))) (node (node (node (lf 4630618117) (lf 138001863180296) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 972870987932844052) (lf 1499191) (lf 1499191)) (lf 8634112179769926238370) (lf 3408225)) (node (node (lf 172037) (lf 138002668584992) (lf 172037) (lf 172037)) (node (lf 106115557171377) (lf 891813891624452122) (lf 106115557171377) (lf 106115557171377)) (lf 69826438291535) (lf 123155772080156)) (node (node (lf 12819095703) (lf 101165002031112) (lf 12819095703) (lf 12819095703)) (node (lf 7315480589) (lf 7453340386469849055280) (lf 7315480589) (lf 7315480589)) (lf 974903) (lf 139652204838996)) (node (node (lf 59926403964941) (lf 7674512144379207122956) (lf 59926403964941) (lf 59926403964941)) (lf 136354476007636) (lf 3408153) (lf 125358956118106))) (node (node (node (lf 95118293049477) (lf 1130512367516958732) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 8781559987581718446100) (lf 100617327796375) (lf 100617327796375)) (lf 13208400242012121219142) (lf 3359091)) (node (node (lf 100066162565266) (lf 1130534359494672422) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235342531) (lf 107764488110112) (lf 15235342531) (lf 15235342531)) (lf 1958125) (lf 9150539909450900865052)) (node (node (lf 11208532131) (lf 118757590777864) (lf 11208532131) (lf 11208532131)) (node (lf 1712335) (lf 936859785516154954) (lf 1712335) (lf 1712335)) (lf 1121531563521802424) (lf 136355146301546)) (node (node (lf 8707655931444491223180) (lf 882782497342226444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761947) (lf 3326247) (lf 136355146301546))) (node (node (node (lf 113261375897744) (lf 1130496975025029142) (lf 113261375897744) (lf 113261375897744)) (node (lf 16644571321) (lf 7453250300183650320406) (lf 16644571321) (lf 16644571321)) (lf 2040039) (lf 3441021)) (node (node (lf 120407060603027) (lf 138002669437008) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 828759099465662500) (lf 1630279) (lf 1630279)) (lf 811091) (lf 119858310889516)) (node (node (lf 125905692565637) (lf 909823886718533640) (lf 125905692565637) (lf 125905692565637)) (lf 745555) (lf 1941725) (lf 8412724198492798189612)) (node (node (lf 11879702695) (lf 882806691430170636) (lf 11879702695) (lf 11879702695)) (lf 17114603739) (lf 3522871) (lf 8634085149367948017748)))) (node (node (node (node (lf 1335429) (lf 137998104625160) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 882786895388737556) (lf 11879686289) (lf 11879686289)) (lf 123709823844560) (lf 3539285)) (node (node (lf 12013707411) (lf 1130517866014703642) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 101165404782618) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7315693613) (lf 136349911810076)) (node (node (lf 990895282651873420) (lf 693631310173929480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12175328519692063694914) (lf 7453277332776530870314) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2040053) (lf 1917034)) (node (node (lf 1342130966160039970) (lf 130856380121096) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 9002984002601856041108) (lf 3514795) (lf 125357211287616))) (node (node (node (lf 11074117765) (lf 16443441160) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578646) (lf 855785094202769428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1603340847750594596) (lf 3391845)) (node (node (lf 117108525670533) (lf 101166076616740) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 101166075904032) (lf 106115624272048) (lf 106115624272048)) (lf 16040943847) (lf 136349911810076)) (node (node (lf 4362346525) (lf 693636807732150280) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285802479684) (lf 891817192172601406) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 17114783975) (lf 139652607492186)) (node (node (lf 97318390292621) (lf 6272568601973985820684) (lf 97318390292621) (lf 97318390292621)) (lf 12765696388745191374922) (lf 3391773) (lf 125359358771296))) (node (node (node (lf 94568470151309) (lf 1130488178797658132) (lf 94568470151309) (lf 94568470151309)) (node (lf 7010591510958326464662) (lf 972862191973908502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577847527) (lf 3375481)) (node (node (lf 100066162565266) (lf 1130514568553513002) (lf 100066162565266) (lf 100066162565266)) (node (lf 696389) (lf 14497021984) (lf 696389) (lf 696389)) (lf 1941713) (lf 9150566931048665137180)) (node (node (lf 11476983971) (lf 765702099425329160) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 130856380727406) (lf 16040714443) (lf 16040714443)) (lf 1007707) (lf 116559775957036)) (node (node (lf 1433647) (lf 118756651302924) (lf 1433647) (lf 1433647)) (lf 6510321693) (lf 3309867) (lf 9150566950839874437184))) (node (node (node (lf 3288473613) (lf 1130507970141470742) (lf 3288473613) (lf 3288473613)) (node (lf 105565801250972) (lf 882806692101259286) (lf 105565801250972) (lf 105565801250972)) (lf 61030076604459) (lf 3359103)) (node (node (lf 119857237680274) (lf 1130517868430622782) (lf 119857237680274) (lf 119857237680274)) (node (lf 13826056386) (lf 891813892295540772) (lf 13826056386) (lf 13826056386)) (lf 2023669) (lf 128654404042796)) (node (node (lf 125355399856260) (lf 108863999754248) (lf 125355399856260) (lf 125355399856260)) (lf 14698569923) (lf 2089087) (lf 9371999926323713490988)) (node (node (lf 12819226795) (lf 118759604977676) (lf 12819226795) (lf 12819226795)) (lf 17114554575) (lf 3309887) (lf 8634103163766457532500)))) (node (node (node (node (lf 1597603) (lf 16844587016) (lf 1597603) (lf 1597603)) (node (lf 450611) (lf 118757188173844) (lf 450611) (lf 450611)) (lf 7181492323) (lf 3473751)) (node (node (lf 14161207443) (lf 138000118136864) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 936833390257373210) (lf 1581121) (lf 1581121)) (lf 15906726061) (lf 100066027552796)) (node (node (lf 2214846491) (lf 792710503452475400) (lf 2214846491) (lf 2214846491)) (node (lf 128656686538946) (lf 909828291207708714) (lf 128656686538946) (lf 128656686538946)) (lf 8523817079) (lf 125357211287616)) (node (node (lf 95669055742114) (lf 6124985642184786214924) (lf 95669055742114) (lf 95669055742114)) (lf 188024407867414) (lf 3260685) (lf 119860995244116))) (node (node (node (lf 13221798021) (lf 1130484879725854732) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 936849887495585812) (lf 105015777091751) (lf 105015777091751)) (lf 15906676933) (lf 3359079)) (node (node (lf 116558232961156) (lf 1103496268921569316) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 118758396182560) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 8486367050803601473564)) (node (node (lf 87046201075363972919820304) (lf 118757322309640) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436465227) (lf 909834889216999492) (lf 5436465227) (lf 5436465227)) (lf 2039929) (lf 139653010145376)) (node (node (lf 103915728511141) (lf 972859992279531532) (lf 103915728511141) (lf 103915728511141)) (lf 14832853147) (lf 3277089) (lf 139653010145376))) (node (node (node (lf 647215) (lf 1130512368053829652) (lf 647215) (lf 647215)) (node (lf 9076653869361651826838) (lf 6272631657866327261206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781927) (lf 3473785)) (node (node (lf 2214764553) (lf 1130512369932877872) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182403) (lf 909835981346619424) (lf 125908377182403) (lf 125908377182403)) (lf 130857723101360) (lf 9150593952646429409308)) (node (node (lf 15235113123) (lf 765703198936973320) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 972891881875308612) (lf 1712209) (lf 1712209)) (lf 893021) (lf 128654404042796)) (node (node (lf 7449485359) (lf 7453232280287582666764) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3309873) (lf 9150639008433912496192))) (node (node (node (lf 3288604689) (lf 1130514567211335702) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956063) (lf 1071957876451164182) (lf 69823350956063) (lf 69823350956063)) (lf 131407411765419) (lf 3473791)) (node (node (lf 18143888236557) (lf 134704671522884) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457663250626) (lf 972891879727824932) (lf 126457663250626) (lf 126457663250626)) (lf 2007219) (lf 116560447045686)) (node (node (lf 1324114368627269666) (lf 130854232637448) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1531274456545771540) (lf 1720444884832141374) (lf 123157516910646)) (node (node (lf 16040583343) (lf 7305586274501646270484) (lf 16040583343) (lf 16040583343)) (lf 139653010899102) (lf 3506497) (lf 9150639019429028773972)))) (node (node (node (node (lf 1409359877) (lf 138000520839176) (lf 1409359877) (lf 1409359877)) (node (lf 20669939748) (lf 828753600833699860) (lf 20669939748) (lf 20669939748)) (lf 15369789603) (lf 3391835)) (node (node (lf 1220629) (lf 138001863180320) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 7453250302382673575962) (lf 175926222913568) (lf 175926222913568)) (lf 1957999) (lf 8633895967397272535068)) (node (node (lf 4228112411) (lf 118756651139080) (lf 4228112411) (lf 4228112411)) (node (lf 7315529803) (lf 882806693846089776) (lf 7315529803) (lf 7315529803)) (lf 8523800679) (lf 125358553464916)) (node (node (lf 1417261) (lf 7010429357724455305228) (lf 1417261) (lf 1417261)) (lf 15034163412) (lf 3244303) (lf 128657088397396))) (node (node (node (lf 3020136461) (lf 1103472078054785036) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 7453367392674450538516) (lf 135802102669479) (lf 135802102669479)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 188435) (lf 1130511269750145062) (lf 188435) (lf 188435)) (node (lf 14161584323) (lf 101166881308704) (lf 14161584323) (lf 14161584323)) (lf 140203773485263) (lf 8265096193911231774748)) (node (node (lf 2886000675) (lf 855768595756695560) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 909835988728627270) (lf 7449731147) (lf 7449731147)) (lf 3080313) (lf 139653278580836)) (node (node (lf 103915460010125) (lf 7453178237092054122508) (lf 103915460010125) (lf 103915460010125)) (lf 9224362949183415074970) (lf 3162407) (lf 139653278580836))) (node (node (node (lf 1695889) (lf 1130488178931875862) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 972867689532129302) (lf 136352328261814) (lf 136352328261814)) (lf 131407143297191) (lf 3219847)) (node (node (lf 1270031589472165906) (lf 138001461477438) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 125357547602052) (lf 118761215098912) (lf 125357547602052) (lf 125357547602052)) (lf 974899) (lf 100067101294636)) (node (node (lf 6778298403) (lf 101166478606344) (lf 6778298403) (lf 6778298403)) (lf 123159329751184) (lf 2056381) (lf 8412670155297269645356)) (node (node (lf 4228243495) (lf 972870987395973132) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 3473717) (lf 8634058127770183745620))) (node (node (node (lf 14027202705) (lf 137999044313114) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 7453367393773962166294) (lf 106115691372719) (lf 106115691372719)) (lf 9224444023324234301610) (lf 1277980)) (node (node (lf 86322065875085) (lf 134704671539270) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436383241) (lf 882806693175001126) (lf 5436383241) (lf 5436383241)) (lf 2023603) (lf 126456051843126)) (node (node (lf 126455515504802) (lf 909834881834975240) (lf 126455515504802) (lf 126455515504802)) (lf 119311307530389) (lf 1148555360443678910) (lf 136351656640566)) (node (node (lf 1369121227842879504) (lf 828747003763834900) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1843297) (lf 3424585) (lf 8634103167064992415834))))) (node (node (node (node (node (lf 286739) (lf 9371981942711529554020) (lf 286739) (lf 286739)) (node (lf 12953460911) (lf 972862191839690772) (lf 12953460911) (lf 12953460911)) (lf 15101305049) (lf 3457357)) (node (node (lf 5570256915) (lf 1130511268944838682) (lf 5570256915) (lf 5570256915)) (node (lf 140200551833775) (lf 8781559988681230073878) (lf 140200551833775) (lf 140200551833775)) (lf 893035) (lf 125354795368476)) (node (node (lf 846763051944411276) (lf 1130534362313244752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6107521091) (lf 7453340380972290916390) (lf 6107521091) (lf 6107521091)) (lf 1859763) (lf 1835104)) (node (node (lf 1342097980676988962) (lf 118760812396552) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 121510330671253) (lf 3293443) (lf 9371981917422762115126))) (node (node (node (lf 2483200005) (lf 138001997414408) (lf 2483200005) (lf 2483200005)) (node (lf 34638307680295) (lf 828759098391920660) (lf 34638307680295) (lf 34638307680295)) (lf 1876069) (lf 3440993)) (node (node (lf 696341) (lf 16846094368) (lf 696341) (lf 696341)) (node (lf 869299194305118384) (lf 909828290133966874) (lf 869299194305118384) (lf 869299194305118384)) (lf 69826438291503) (lf 125354795368476)) (node (node (lf 1302679) (lf 909808493555515400) (lf 1302679) (lf 1302679)) (node (lf 5436383245) (lf 972885283463266352) (lf 5436383245) (lf 5436383245)) (lf 17114800375) (lf 123159932829786)) (node (node (lf 26941055082509) (lf 972858892767887372) (lf 26941055082509) (lf 26941055082509)) (lf 1794139) (lf 3195163) (lf 128657491050586))) (node (node (node (lf 774704907479523460) (lf 1130514566540247052) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015642742935) (lf 972891878654083092) (lf 105015642742935) (lf 105015642742935)) (lf 16040911075) (lf 3391859)) (node (node (lf 10604437650) (lf 1130500274902138922) (lf 10604437650) (lf 10604437650)) (node (lf 14161633475) (lf 108863999754272) (lf 14161633475) (lf 14161633475)) (lf 1958097) (lf 9371900838335818137628)) (node (node (lf 11476967587) (lf 12348293128) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 118760813297738) (lf 16040730831) (lf 16040730831)) (lf 2056315) (lf 139654620758136)) (node (node (lf 8707709976289488486540) (lf 891789696731185164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241869853) (lf 3195179) (lf 139653681234026))) (node (node (node (lf 1187857) (lf 1130500273559961622) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 7453277321781414592534) (lf 12953559213) (lf 12953559213)) (lf 2040037) (lf 3473789)) (node (node (lf 86871888846994) (lf 16443441336) (lf 86871888846994) (lf 86871888846994)) (node (lf 6912794691) (lf 972874287541518372) (lf 6912794691) (lf 6912794691)) (lf 811059) (lf 123156845821996)) (node (node (lf 94569074278532) (lf 118759067353096) (lf 94569074278532) (lf 94569074278532)) (lf 14698586323) (lf 1941693) (lf 8634103141776224976940)) (node (node (lf 12819243183) (lf 891813890684928012) (lf 12819243183) (lf 12819243183)) (lf 15101288607) (lf 3211583) (lf 9150593983432754987092)))) (node (node (node (node (lf 1597573) (lf 137998641561608) (lf 1597573) (lf 1597573)) (node (lf 12953460881) (lf 891794094777696276) (lf 12953460881) (lf 12953460881)) (lf 1859683) (lf 3359063)) (node (node (lf 14161191059) (lf 1130534358689366042) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 882790193923620890) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 892973) (lf 139648446742556)) (node (node (lf 8117414155484147122316) (lf 76967961526280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 972874287944171562) (lf 129207314800843) (lf 129207314800843)) (lf 2007269) (lf 2031736)) (node (node (lf 96218878664867) (lf 5534689831825006821388) (lf 96218878664867) (lf 96218878664867)) (lf 9003002017000365523092) (lf 3547567) (lf 126456722931776))) (node (node (node (lf 13221601413) (lf 16846094344) (lf 13221601413) (lf 13221601413)) (node (lf 11437512780695877238806) (lf 882806691967041556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1603340847750348836) (lf 3424613)) (node (node (lf 85771907383428) (lf 1103489671851704356) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115490054320) (lf 118758261948448) (lf 106115490054320) (lf 106115490054320)) (lf 17114718443) (lf 139648446742556)) (node (node (lf 6509830173) (lf 101165136265224) (lf 6509830173) (lf 6509830173)) (node (lf 12249052440094292082700) (lf 936853188446388286) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 17114783927) (lf 125359358771296)) (node (node (lf 103915460059301) (lf 6493929530858903093260) (lf 103915460059301) (lf 103915460059301)) (lf 12765696388745191374874) (lf 3178785) (lf 126458870415456))) (node (node (node (lf 94568470126724) (lf 137998641659924) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925158) (lf 101165136347158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 3408249)) (node (node (lf 2214780949) (lf 1130517867088445482) (lf 2214780949) (lf 2214780949)) (node (lf 827461) (lf 130854232637472) (lf 827461) (lf 827461)) (lf 1941681) (lf 8412724189696705167388)) (node (node (lf 12013854883) (lf 792723697592205320) (lf 12013854883) (lf 12013854883)) (node (lf 1695943) (lf 972885284402790462) (lf 1695943) (lf 1695943)) (lf 2089211) (lf 119858310889516)) (node (node (lf 3288719403) (lf 828752500785184780) (lf 3288719403) (lf 3288719403)) (lf 761941) (lf 3178801) (lf 8412724209487914467392))) (node (node (node (lf 2214731785) (lf 1130512368188047382) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 909828289865531414) (lf 1564735) (lf 1564735)) (lf 109412288176133265261609034) (lf 3383707)) (node (node (lf 119857371898002) (lf 1130534361105285182) (lf 119857371898002) (lf 119857371898002)) (node (lf 126457663250626) (lf 936849888569327652) (lf 126457663250626) (lf 126457663250626)) (lf 2056437) (lf 136350985551916)) (node (node (lf 1026915284114751620) (lf 111063023042568) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698569875) (lf 69826975227967) (lf 105565330604086)) (node (node (lf 16040452267) (lf 7674701295563557027852) (lf 16040452267) (lf 16040452267)) (lf 17114554527) (lf 3350935) (lf 9150611997831264501844)))) (node (node (node (node (lf 106663500726404) (lf 137999715434504) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 6493992585651732906004) (lf 12282388643) (lf 12282388643)) (lf 15504023779) (lf 3490135)) (node (node (lf 12013756563) (lf 138000520839200) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 118757590827034) (lf 35738356162593) (lf 35738356162593)) (lf 1941733) (lf 7822239228152575868956)) (node (node (lf 2214846487) (lf 101164465094664) (lf 2214846487) (lf 2214846487)) (node (lf 128657491869899) (lf 118759605223466) (lf 128657491869899) (lf 128657491869899)) (lf 8121147495) (lf 136352327729216)) (node (node (lf 128654538801323) (lf 6272559594774731063308) (lf 128654538801323) (lf 128654538801323)) (lf 188024407769110) (lf 3293453) (lf 123159530176596))) (node (node (node (lf 882795696851353733) (lf 1130485979237498892) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 105015777091735) (lf 118759605043220) (lf 105015777091735) (lf 105015777091735)) (lf 15906676901) (lf 3457383)) (node (node (lf 954848892909928580) (lf 1130496976098770982) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644392003) (lf 101166478606368) (lf 6644392003) (lf 6644392003)) (lf 17114718415) (lf 8633941003393546321948)) (node (node (lf 1335331) (lf 84664543035400) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 936856486981271620) (lf 5436465223) (lf 5436465223)) (lf 25233924214) (lf 126459138850916)) (node (node (lf 97318390243469) (lf 828747003226963980) (lf 97318390243469) (lf 97318390243469)) (lf 14698569931) (lf 3293473) (lf 126459138850916))) (node (node (node (lf 1216014783430770704) (lf 1130514567077117972) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653868811560468630) (lf 6493992586751244533782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 3506553)) (node (node (lf 153933775552532) (lf 1130514568956166192) (lf 153933775552532) (lf 153933775552532)) (node (lf 125908377182341) (lf 118760543928352) (lf 125908377182341) (lf 125908377182341)) (lf 1007735) (lf 9150638988642703196188)) (node (node (lf 8338730055520019054755) (lf 101166210138120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 794705) (lf 972891882009526342) (lf 794705) (lf 794705)) (lf 208915397443676) (lf 136350985551916)) (node (node (lf 3154468903) (lf 7674593209172499939340) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3375413) (lf 9372062987713613070400))) (node (node (node (lf 5436088337) (lf 1130517865746268182) (lf 5436088337) (lf 5436088337)) (node (lf 11732417495893667069982) (lf 7305766419586253045782) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 129207851638955) (lf 3506559)) (node (node (lf 15944730714125) (lf 1130514570432561222) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436399685) (lf 7453250308979743342630) (lf 5436399685) (lf 5436399685)) (lf 2056439) (lf 119858981978166)) (node (node (lf 1324114369164197927) (lf 909831583300042760) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12544200348022960848916) (lf 17114783983) (lf 125356540198966)) (node (node (lf 8781505959783715651750) (lf 7453160227091591118868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1144037465285836958) (lf 3522881) (lf 9371999948313946046548)))) (node (node (node (node (lf 2483101701) (lf 16845832200) (lf 2483101701) (lf 2483101701)) (node (lf 20669939732) (lf 7453232284685629177876) (lf 20669939732) (lf 20669939732)) (lf 15772475619) (lf 3440987)) (node (node (lf 172051) (lf 138001997414432) (lf 172051) (lf 172051)) (node (lf 106115691421881) (lf 7453277323980437848090) (lf 106115691421881) (lf 106115691421881)) (lf 69826438324327) (lf 105563585773596)) (node (node (lf 10671579287) (lf 675621309442588680) (lf 10671579287) (lf 10671579287)) (node (lf 5436432397) (lf 891813893100847152) (lf 5436432397) (lf 5436432397)) (lf 1040503) (lf 126458065109076)) (node (node (lf 26941055131685) (lf 7231790286609372577804) (lf 26941055131685) (lf 26941055131685)) (lf 136354476007636) (lf 3260687) (lf 136353669906516))) (node (node (node (lf 9887652997286160605188) (lf 1130493675819008012) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669463) (lf 7674728321559367811092) (lf 135802102669463) (lf 135802102669463)) (lf 1892455) (lf 3309935)) (node (node (lf 253975) (lf 1130512369261789222) (lf 253975) (lf 253975)) (node (lf 15235326147) (lf 909823886718533664) (lf 15235326147) (lf 15235326147)) (lf 140203773485231) (lf 8412670146501176623132)) (node (node (lf 6644097059) (lf 891797393312530440) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 936857586492899398) (lf 7449731143) (lf 7449731143)) (lf 16712130777) (lf 128658296356966)) (node (node (lf 130303739076749) (lf 7674539165976971395084) (lf 130303739076749) (lf 130303739076749)) (lf 1810525) (lf 3211559) (lf 128658296356966))) (node (node (node (lf 1433759) (lf 137998775877654) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 828753600967917590) (lf 136352328261814) (lf 136352328261814)) (lf 9076870067985174806694) (lf 3375485)) (node (node (lf 10404368998033204142098) (lf 108864000188486) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1026937276495052932) (lf 130856380121120) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1007715) (lf 1409068)) (node (node (lf 6778363941) (lf 909820588183601160) (lf 6778363941) (lf 6778363941)) (lf 1728595) (lf 2007277) (lf 8486457131592242069548)) (node (node (lf 7449468967) (lf 828759097855049740) (lf 7449468967) (lf 7449468967)) (lf 14832803997) (lf 3522869) (lf 9150566961834990714964))) (node (node (node (lf 114361021636748) (lf 1130494776270176282) (lf 114361021636748) (lf 114361021636748)) (node (lf 106115691372703) (lf 972885281718435862) (lf 106115691372703) (lf 106115691372703)) (lf 9224435015574619766954) (lf 105563585773596)) (node (node (lf 103914386186389) (lf 1130534361642156102) (lf 103914386186389) (lf 103914386186389)) (node (lf 180325276237892) (lf 891813892429758502) (lf 180325276237892) (lf 180325276237892)) (lf 2056419) (lf 136351656640566)) (node (node (lf 126456052375714) (lf 118760409694216) (lf 126456052375714) (lf 126456052375714)) (lf 121510330785989) (lf 3187075) (lf 8412670160794827784246)) (node (node (lf 11215908654132681342992) (lf 7231817312605183361044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 193520556802128) (lf 3457353) (lf 9150639022727563657306))))) (node (node (node (node (node (lf 1161964990027153412) (lf 9372063008604333998182) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 106114751766673) (lf 765693303332274196) (lf 106114751766673) (lf 106114751766673)) (lf 15101305041) (lf 3391829)) (node (node (lf 10134659219) (lf 1130512368456482842) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 972891878788300822) (lf 140200551833759) (lf 140200551833759)) (lf 7315742765) (lf 126454307012636)) (node (node (lf 990878240020267148) (lf 138004682965102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7181393995) (lf 972886382303821862) (lf 7181393995) (lf 7181393995)) (lf 1728691) (lf 1867876)) (node (node (lf 10994736874783114616866) (lf 1071967769371164680) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9003002018649834406084) (lf 3318163) (lf 116561118134336))) (node (node (node (lf 4630683653) (lf 138002265882632) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 7453277320681902964756) (lf 34638307581975) (lf 34638307581975)) (lf 59930162274341) (lf 3490145)) (node (node (lf 5704491029) (lf 138004682096672) (lf 5704491029) (lf 5704491029)) (node (lf 106115624304824) (lf 118759605092378) (lf 106115624304824) (lf 106115624304824)) (lf 13503584176538449985582) (lf 126454307012636)) (node (node (lf 1564831) (lf 936830091722391560) (lf 1564831) (lf 1564831)) (node (lf 6241787917) (lf 972886382974910512) (lf 6241787917) (lf 6241787917)) (lf 16712130791) (lf 128657491050586)) (node (node (lf 97318390292645) (lf 8781316788803793485836) (lf 97318390292645) (lf 97318390292645)) (lf 51133398212635) (lf 3277083) (lf 136354072559706))) (node (node (node (lf 85771571798148) (lf 1130517865075179532) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802505322647) (lf 828747003898052630) (lf 135802505322647) (lf 135802505322647)) (lf 15504007367) (lf 3506547)) (node (node (lf 12215050386) (lf 1130507971483648042) (lf 12215050386) (lf 12215050386)) (node (lf 15235375299) (lf 111063023042592) (lf 15235375299) (lf 15235375299)) (lf 1958065) (lf 8265123215508996046876)) (node (node (lf 12013838499) (lf 111055640723464) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 118761215950928) (lf 13893198023) (lf 13893198023)) (lf 1040507) (lf 100067101294636)) (node (node (lf 8707709974640019669132) (lf 909804095509102604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321749) (lf 3244331) (lf 139654620758136))) (node (node (node (lf 1140957193) (lf 101165137092630) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 972874286601994262) (lf 12953559197) (lf 12953559197)) (lf 16644882660) (lf 3506557)) (node (node (lf 981871590655615122) (lf 138004682702958) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 647239) (lf 855785095276511268) (lf 647239) (lf 647239)) (lf 679987) (lf 125355869110316)) (node (node (lf 125355869642914) (lf 104465953177608) (lf 125355869642914) (lf 125355869642914)) (lf 14295916739) (lf 1810621) (lf 9371981911925203976236)) (node (node (lf 16040468655) (lf 909828289194442764) (lf 16040468655) (lf 16040468655)) (lf 17114603727) (lf 3244351) (lf 9371954912317672259668)))) (node (node (node (node (lf 1335443) (lf 137998775795720) (lf 1335443) (lf 1335443)) (node (lf 864788446912544912) (lf 909808493555613716) (lf 864788446912544912) (lf 864788446912544912)) (lf 6913040483) (lf 3408215)) (node (node (lf 10403111059) (lf 137999715434528) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 891797393312579610) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1941739) (lf 7822194192156302082076)) (node (node (lf 990895282651824268) (lf 738667307118723080) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 129207314768067) (lf 855785095679164458) (lf 129207314768067) (lf 129207314768067)) (lf 2007253) (lf 2080894)) (node (node (lf 129204361732267) (lf 5682263784414951669772) (lf 129204361732267) (lf 129204361732267)) (lf 9003002018649834291348) (lf 3178765) (lf 128655746220096))) (node (node (node (lf 11074183301) (lf 138004682096648) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091763) (lf 891813891221798932) (lf 105015777091763) (lf 105015777091763)) (lf 15369789637) (lf 3457381)) (node (node (lf 954848892909928580) (lf 1130512369127571492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 101166210138144) (lf 1597507) (lf 1597507)) (lf 16040943823) (lf 7822284264148849655836)) (node (node (lf 53330676293661) (lf 909809593067159560) (lf 53330676293661) (lf 53330676293661)) (node (lf 12249124504285802430476) (lf 118760007991358) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16577781943) (lf 128657893703776)) (node (node (lf 95119232770189) (lf 828744804203675660) (lf 95119232770189) (lf 95119232770189)) (lf 14832853203) (lf 3211553) (lf 128657893703776))) (node (node (node (lf 385041) (lf 1130494775867523092) (lf 385041) (lf 385041)) (node (lf 9076653869361651925142) (lf 909809593067241494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 3424633)) (node (node (lf 1543675913) (lf 1130534359763107882) (lf 1543675913) (lf 1543675913)) (node (lf 6778691653) (lf 909831583300042784) (lf 6778691653) (lf 6778691653)) (lf 15906513073) (lf 8486511165991677591580)) (node (node (lf 15235080355) (lf 101166075904008) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 972886383914434622) (lf 16040714439) (lf 16040714439)) (lf 2056427) (lf 123156845821996)) (node (node (lf 3288719399) (lf 7674584201973245181964) (lf 3288719399) (lf 3288719399)) (lf 6241820701) (lf 3211569) (lf 8634085138372831739968))) (node (node (node (lf 3288473609) (lf 1103492969447112726) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 936849887629803542) (lf 69823350956087) (lf 69823350956087)) (lf 109412288167125515646877738) (lf 3408255)) (node (node (lf 1286173) (lf 1103490773510832196) (lf 1286173) (lf 1286173)) (node (lf 15436669122) (lf 118759605174308) (lf 15436669122) (lf 15436669122)) (lf 2007267) (lf 139649520484396)) (node (node (lf 125355869642884) (lf 114361557975048) (lf 125355869642884) (lf 125355869642884)) (lf 981901281160872082) (lf 1720444884832141422) (lf 116560447045686)) (node (node (lf 12819226791) (lf 972886380558991372) (lf 12819226791) (lf 12819226791)) (lf 139653010899150) (lf 3375425) (lf 8634112170965712289876)))) (node (node (node (node (lf 1089541) (lf 137999849668616) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 828752501322055700) (lf 12282388627) (lf 12282388627)) (lf 15772459235) (lf 3539287)) (node (node (lf 14161240211) (lf 12349038624) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 828752501724708890) (lf 175926223028272) (lf 175926223028272)) (lf 1941677) (lf 8043600157037493141532)) (node (node (lf 4228128799) (lf 909804095508938760) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173398212802) (lf 972886382572257322) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 991351) (lf 119860995244116)) (node (node (lf 128654404575394) (lf 6493920523659648335884) (lf 128654404575394) (lf 128654404575394)) (lf 136904298930389) (lf 3162383) (lf 125358553464916))) (node (node (node (lf 139273) (lf 1130488178260787212) (lf 139273) (lf 139273)) (node (lf 135802505339063) (lf 7453340371076686266388) (lf 135802505339063) (lf 135802505339063)) (lf 15369543845) (lf 3391851)) (node (node (lf 116558702747780) (lf 1130500274633703462) (lf 116558702747780) (lf 116558702747780)) (node (lf 13356277955) (lf 909820588183601184) (lf 13356277955) (lf 13356277955)) (lf 17114718383) (lf 9150449837458353291292)) (node (node (lf 2617548835) (lf 747682203089190920) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 118760410644548) (lf 7449747535) (lf 7449747535)) (lf 25233924214) (lf 128658162139236)) (node (node (lf 103915728511117) (lf 7231817308207136849932) (lf 103915728511117) (lf 103915728511117)) (lf 14698569883) (lf 3195173) (lf 128658162139236))) (node (node (node (lf 1302673) (lf 118757188919316) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 828752501456273430) (lf 136902151184567) (lf 136902151184567)) (lf 131407143526599) (lf 3539321)) (node (node (lf 1269787) (lf 1130517867491098672) (lf 1269787) (lf 1269787)) (node (lf 125358554259650) (lf 936859778536783904) (lf 125358554259650) (lf 125358554259650)) (lf 974947) (lf 9371999917527620468764)) (node (node (lf 1351717) (lf 909818389160312840) (lf 1351717) (lf 1351717)) (lf 15101206735) (lf 2056429) (lf 139649520484396)) (node (node (lf 4228243499) (lf 828755799320117260) (lf 4228243499) (lf 4228243499)) (lf 14832853149) (lf 3391797) (lf 8265123246295321624660))) (node (node (node (lf 11879456909) (lf 138003206029334) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719620923834398) (lf 7453340372176197894166) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 9224444023324234498250) (lf 94568469331996)) (node (node (lf 18143888187405) (lf 1103496271203270726) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294601) (lf 972870989140803622) (lf 4765294601) (lf 4765294601)) (lf 2023651) (lf 123157516910646)) (node (node (lf 10847144912193109418018) (lf 936853181466918920) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1531274456545656852) (lf 17114783935) (lf 126456051843126)) (node (node (lf 1450033) (lf 7674521155976508391444) (lf 1450033) (lf 1450033)) (lf 139653010800798) (lf 3547567) (lf 9372062998708729348180)))) (node (node (node (node (lf 1409392645) (lf 138001460477960) (lf 1409392645) (lf 1409392645)) (node (lf 169328146415636) (lf 828755799856988180) (lf 169328146415636) (lf 169328146415636)) (lf 15772442819) (lf 3473755)) (node (node (lf 237589) (lf 134703730999328) (lf 237589) (lf 237589)) (node (lf 106115691421873) (lf 855785094605422618) (lf 106115691421873) (lf 106115691421873)) (lf 61030076833871) (lf 116558702215196)) (node (node (lf 12819095707) (lf 693635708220506120) (lf 12819095707) (lf 12819095707)) (node (lf 7315480645) (lf 909828291610361904) (lf 7315480645) (lf 7315480645)) (lf 974951) (lf 128657088397396)) (node (node (lf 26941055131661) (lf 7305577262904345001996) (lf 26941055131661) (lf 26941055131661)) (lf 16644776148) (lf 3293455) (lf 139652204838996))) (node (node (node (lf 86321394720901) (lf 1130494775330652172) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015642841255) (lf 972886381095862292) (lf 105015642841255) (lf 105015642841255)) (lf 56631493189671) (lf 3342703)) (node (node (lf 450583) (lf 1130514568285077542) (lf 450583) (lf 450583)) (node (lf 13624729795) (lf 118759067353120) (lf 13624729795) (lf 13624729795)) (lf 140203773452463) (lf 8486457122796149047324)) (node (node (lf 3422904355) (lf 909811792090447880) (lf 3422904355) (lf 3422904355)) (node (lf 14027448523) (lf 118760544862278) (lf 14027448523) (lf 14027448523)) (lf 16712130745) (lf 136354877866086)) (node (node (lf 6936768500368374268044) (lf 972862191302819852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510321755) (lf 3227943) (lf 136354877866086))) (node (node (node (lf 1695903) (lf 1130493676490096662) (lf 1695903) (lf 1695903)) (node (lf 16644513974) (lf 7453232285785140805654) (lf 16644513974) (lf 16644513974)) (lf 1892581) (lf 3391869)) (node (node (lf 1270064574955225115) (lf 138001998348358) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1026937276495052932) (lf 828755800930730020) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1007699) (lf 105564659515436)) (node (node (lf 10773348923200854310916) (lf 118758664650760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 696403) (lf 2007261) (lf 8634031084182186917932)) (node (node (lf 7449600047) (lf 972874285930905612) (lf 7449600047) (lf 7449600047)) (lf 1008927827197329564) (lf 3359031) (lf 9371927890719907987540))) (node (node (node (lf 1204243) (lf 1130496975293464602) (lf 1204243) (lf 1204243)) (node (lf 140200686117047) (lf 972886381230080022) (lf 140200686117047) (lf 140200686117047)) (lf 9224444022773874507946) (lf 116558702215196)) (node (node (lf 103914386186381) (lf 1130517869235929162) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 909828290939273254) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 1572928)) (node (node (lf 126456052433063) (lf 909835981346619400) (lf 126456052433063) (lf 126456052433063)) (lf 117112149942421) (lf 3195139) (lf 8486457137089800208438)) (node (node (lf 1369129474381430800) (lf 7305604288900155785236) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 193520556802080) (lf 3490121) (lf 9371999951612480929882))))))
set_option maxRecDepth 524288 in
private def p21946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ee1df8363075931e60f2828e98ef2f44044810e98d3153c6344c75898e21e2639c63b0b9131c622f816a98df15041314c6d8b9618842ca4c3d80ee06d461e45f18c9e17c2635c233055131a60a581e90331319e04f80a50d8131962e580070c421612631c53718bf155432686610cbd2f965f28132914b21dc45280d11059317604380c689db317c276885b10d3049406444ed98ba317c2ac84ed09fe318c1c48c6504be21a2632c5510a9a0e5c1f74c638a9e1e6c5e28c5f014a21222c5c58b0c1131865cf83fe98bf153c05f877898bb022462dc12117a13166289853698af154407680e90ab615640078009011205940da810e8c37198430d464f8ca2193a62ac59f00a931362a7870a91070d0c205486990d22f144414c218c2a18a433a46078cc2181a5bdc54f18422dea623c54f0f1d308613787788ae714742b94beb8a9e065c0ca800f00ba2f425e2c11d17d522262a8808901f603aa335c66d0cd62f1243fc87f08d622225f1c1cd039e22d243dc54d024608d4148484d81122fda425c05717c520de426884b106603c441b484b81ee03cc425484d909a21ec07a883897e3048c5f84c1198421302606cc4710b6044c42e48e780c20fe22bec1f70af922f602a88e70b8921f609383f88afb304442c887d189e31342be833b067a22f22bec85910fa313c6088c4d00e630342be8818989b01cc2a78c4d03d606540cc8c07002630342a8854f06620cdc19d831711fe01e46074c4d989a0cc419d8c2901a221ca465c5510a9e232c5c988c8989b01cc2be858381a2218a2bec1d300aa166c2c185bf0b2e15f42e68c4c982321f442c8c170aa2153c27e84f5188631544508b9308ba22742208c110e7931560e9833b00aa165c2cd857d0b0617342df8c55112630360f5854f032a06640cd8135181931560e98c4d8a9a31345f64c53827611040bb4c518c9216fa627c123189308d406448bd8aa2153c4138b93104921f642c81d3182e15346278c49024608d41458291052601840618beb10fa224408988bd0aa21534043884f01e201542cb857d07ea16b41fd8132989f01bc40b4c49982e21846248890989b088c1458c4b852607fa624c0d1102d22f62a8854f06760cf445f8b931179310e039806f10252f0e5e185368b23310c2c84c47822a046443d4c458b8a310e60f81fa988322fc22088f4987f196c2c84be797ce07ea5b7c4e90aaa2dbc3214c3d8056011261dc187187316f461bc65b0b89174e2e985be986b0d346134c33867e30a2618c33b067a23d2617c59b00a930b609a8198985704ec0b94c298aa2153c18a4c278aa215341fc4c25801e0662611c1eb033130861988be8983f196c2e745d38c92166a2c3c5870ba5307623588729837050c60cc02b02c9305e0f7855b0a9a049c147829104660ab260ac1ef046605e2609c63b0b4d2f662ad854d00ae2f62608c54d0e1e12743844c0f824e018a606c1cf0a9a01545f4859b0526160c14585bf044605c2605c65b0b493026093828e980f156c2ab854f180b07140e481eb1801300e0e48c01828a06625ffc34907f12ff62d288e78cb6166242cc85911cd2f9602a8be50b592fee02b820e90b32164453882f024e1534148823517f3034443c4bf7823e2f4242cc05d17ee229c41780d301a2216443c808701852fde11a8879114e03444174bf58a9e05ba5f9c5870b8118de330863697e308d40614bef8b8201542c3859e97d715445f5416f83d606520b3c167001605ba5f6c13b02e12fae04780ec97d307e45f3c0550b9a2f9632c859697c700a40224be191fa2e4c4804bdf8a9a2f7602b805905212f6e1c180b297b30ab41474b6596ca14d25ebc2b705dd2f560068bd38026059232ec65d0aa92f462a880ec96cf0d341fc428d8a262d9a145c28d00ba0a2a5e7c54f0a9a07cc2608bcd80be0a3a2f1c4b30af516362c685e2829b05340a7850897970dcc30485390b17162c32a4bb387922eca5e4c3cb025a0ffa5e3c5150a692f162898b86978719342ebc6610bad16263268538852f193c2c485f1052d2f0628f82e907212efe093828f177b01841fb4bbb8a52142c12b85429773051c00a45df8cda177a5dbc48f0ad12ed61fe86070cc2188a5c3c5470ae5176610e8555170e17625d9c35507f908ae05f822a97631534292857a975f0a8426985630a82102a2f0c5890bc208aa306c66d0c192eb62118508975719442ec4ba9841a081403144c3898615a2211c00f0022108a5d3c523017e0e4a5d2c2670ad12e8e0f58192974314d41fe8b9f8c9e19443124b9d86be0dc25cdc0091733004416c4b9780620b825cac145035a064a5bcc2bf16f12e4e1a382bf062d2e460fd8b8f8b7619642e64b8d80ae016c1f84b8b8a9a11461328568888f111c2288508971315543168b878ca2198a0a3c147029214225c2c34705d52e0e1a4831697030d440314b7f811a0dba5bec50b0a4a150a5bdc54d0a9e1f125bcc34706212dde203856896eb0ae45b943f3856e0bb21f7c3f300be0fba5b9c33f06212dc61e1854b060e121430cc3ab0aaa18645b7c66d0cb92db60f6819496d7052c0c94b698a6e10ac326862b8cc218aa5b3c5370ae22d963258b638cda19aa5b0c5170a71039e04b80e696bf146429c436786ce0da400a4b5d829607a40c04b5b877e152c1b183aa96b30d545abc2e905f9) (ReplayFast.packedGroup 6 0x17061a183f88b4b15b42d245bb986a1dc22d2c04f0aa215342d28b6711f9169602785510a9a0be44838905068610241fa45a18b4223d419984c511f1168619c8335098a23fa2c1c1d103b622da2b6c5510a9a013c250c35107f1116e22087bc860b07846454303807a0c1406cc0d9000d07fe474828f0542237a0a0c55709a502e60ce86dc80a701e40e4404f8242014c0378071009e22044458c3309922142027c05300da01c44518c33114207fc63488930b82229c23585510a9e013c18287a4809f014c0368067107201c44518c33114207fc63488930b82229c235806f112a013c092885d010602e44478143036a306205cc01d027231940c5405383fe048402f805d0aa2153c05c8053110e2e4c22d885080a7014c05c81ff0222017c02e85510a9a153c09381250b7617040a085e71726037c2d2865b0b32015442287a90f4a034425088a68283170402980b90aa215342a785830f521e942508303028111562d08054827f1f140c4818b0ada04fa029c0b903fe017c02e85510a9e049c09285bb00a6179c5c9845b108a034422a484590f20cec43945e7824a02e444e80d110d916ee2dd81d703b223a422d88ec8b7731a446388c908b616ea029c053024a02e40ff811100be01742a8854f00aa166432d85a50b8a21145c9845b0bce036c00280830316307443c484590da20de04180da80a7160c2e0805308ab327c453405383fe31a405c883700a60364077845500be03c40798849067630a442a884511ea30f442588b10336007409c81850b8e19242c08007055e0baa424c301028120de465833b119d160e09381ff18d217042c188358b7620da2c1c1250b8203bc05c84550222015c2a8854f00aa166432d85c50b06214c5c98835114e228423581890076066c0258838906b03bc092845503fe31a407880f301a2212441a8c3d10bd214e077889d01e203cc4298843187a212c44688ae8b0707fc6348583112505062a8854f17c102e605c8141024e2264068886a906f231c0ec88ec8173050405c812310c105060a085c10242017c2a8854f10a20c5c17b82b91109050641b886503fe31a40a081110b8216ec02a85990cb6169406d808305f2049443a484187060e8a2f3c1ff18d2179c449483790ca049441b884105f2228a420c0f101a2212241bc12503fe31a42e085bb0282044402a85990cb6171422a883710fe03bc02b884110be0344023883890bf218c41a885f1096223609c8ca890ff03cc449888f027206840c24841806200a417b8840906f03bc0ff812100ba050c61e817b106e00bc638486589a21152428c1ff18d20484626887f1119179e0ff8c69024a160a2ddc1d7194d05062e0833d024a2fe4453413f828204fc2468b6e88b715342a7845a88ab115444a812501a2219222ac1ff1946115445381ff08aa31a4626889308d6017c2a8854f11422e4c18b889d05720bdc44d445583fe31a4088805d0ab6155c2e08c1709a60aa42dd85e7033607040a18c3302f611543b88be9052a03444304771986223f419c89008bcf07fc63480d101a6218442885e7117206743b8485190a2218a45cc19f0bcd2186092886a90b7165c02a477183fe049406888351836217a2f3c2950e91170665181fe8b7723440e888c68b3f167c0ee81df1171167e46181db11d9127e5f7817283ff1dc40928861024e21ac42e850109ea09540ff8b7b197616ec0ed806d0222017c24f85c10c42167c02a8309185221ca24fc1db0a9a05c4137870e83ff1dc409288610b76049c43581db10ba01b4088805f00ba15442a6854f03fe05cc21e849f0982219443c844110da2e4c439833b00aa165c2cc86590cb6163c2e2885b10c611ac0c5449f8b76217403681110ab607dc1548c47171e21e424f8cbe8b7701742a781350276066443141ff8ee20494093886b10c221740368c2d03b616ec32c85cd0bce07fc64c45e7824a1dc442e806d10c2049c43581db02221704310859f00aa16fc32485e70b8e165442d8863027609dc0c584a118e9216e090812510b62174036805d0a9e0654645819b195620d2616c1db022232dc61647718222034465e87711962076c1138ca1196f32dc2df4c9f8aa2153c19d833d193d32fe0ee806f19352e3e0e7805f00ba15342a784c1087a05cc5c781fe9963034444c477181a21dc444cc12711311916330864509d11dc665e80d10172140427a826d044e09543b88b7b017222942a8854d197e227417c8cb1114532fe2a8854f17260c1c4504cbd81a2224265dc5510a9a1dc413787a8997315443c44cb78c92179c13a4cb584120aa2659c1d704e932c620483ee995f00a40234cab803232aa656c43d098132ae079803c9953066c0c248d183ae0734468445b88b61302653c1df119d329614a81fe9947017c02e854d0a9e113c2604c2d80ba153c5f68171185a218a650c05d0a9e2fb40b88c2d1125174e2e981748ee315443b84c9f91422e4c44e4c9d8c7617a264dc0550b2e19642e681fe993323441138864992f2dec3c74c958c42172a428cc9310a131fe0a28c7e9927021c648c1250189322608d8c88991f05140e24c8d810e2fc2645c54f03560652644c27501b617ac31085a8990f00ac0d78c85828a0592641c59900a92ff602a8bfd01b532062f8829a98ff153c0d38196982b050c60a40c38246030a63ec53304c5)) (q (ReplayFast.packedGroup 6 0x1c198843d055e0b941768ad2903b074409d818b0b8a196c2e78925141e01bc652481b92ae2ac40698c5d1439041e13281c0820b041c2b38104903301fc0438583103203cc07889a09033271c07a8a0e8f7b062c2e586210b2a160c000803c8b07046c2c180da8f13307c2e245d38ba625d434dca7701a22b3a300c19b0091174e30081db0ba6089c532892f14c601bc09d818b0b8a196c2e78ca5149d18064ab8a5f01a22ac22e9c1db0ba617ae09d85e98316171c32485bf17d9174e531858f12b9169e07085838b06062a2c7c0d1156d160e63985a689eb31140c544ed8c4217aa09ac5ed0c01035e2ce802503ca15341508c08804b160c47080250b06236a012c13501ae140427a8bc50b06093c27680250ab60a942c7402180d60694010803c8b07013c40f80250b0631a42ad82a9026a2f14027881b101e204c14a85d3019a20322e9c04f1032206c2ad85571112202c0e2819f0e91160e09a8bc50a0213d412a855b004a0aa412c4025907a160c0f18135009e209c263882f004a04842a24025809e31a440c833b03ae204c08b87bd00aa166432d857f009e15440908c3501da315c412807f01122054159880d02720094003459d809e20722c7c3070ba5160e09a8bc50a0213d412a80d709da013c2a78827098e20bc235881903c206641d3c00f18b504d622d804f103e013c09a88268613050c0b5413f80ae016c1fc4135826a156c154804f0aa2153c40d869b102504d641e878f098e04d408d8c69106a013c2a8854f105e206419d846b0f4a04fc32d859900aa13443de4305917a062a09ac45b026a20f2181c1ed098105d602e83f882830ea41d38b6e826b0c142ad850109ea0aa40a08135117e23544508295024a09543c48872826b050402e855b060a0aa42c7850109ea153c0928255026a06540ba889110ba089c37841758336140427a82550ba6160c08d8175052a01cc623830917d105d628084f504aa174c1d488b719321db45b88b7a826b140427a82550ab60aa42c1854f026a05d44488893114e0c0c42e41758ba6046c14a8073188e0c240ba80550b3a18ec2f4884308d61e2445a48438236230c1138274826b153c09a8c9682830c142c78140907f156c2ab854f1806065241cc34309a52046027881a8f1f013c413458f8b1e0c142ad850109ea0aa40928255009e205c40d8813101e0a543c4c2270ed91a6e14a878f060e1e2234bc59d00a90c16182845b809e2042182c04f103e013c413855b0ab2140427a845b04aa20e4182810b009e15442a78817101e204c405822701e61a6c18386969073140427a845b04aa131c41c445b824a116a41cc04f1072206241ec04f103d1a761b18b7088b7116c0f08305009e209c34e854580f6151234ec04f10520c7440546938d2609bc34e4839809e153c40b880f060620ba22dc779098e013c27e84f50a9e205c413882f08d630d422e845b10491ef6027881300ea20a23bcc04f1031163e2a8854d094105d63de8878826b2354462846b11b10366227817a809f04d42c7806101b2313402785510a9e0d0c0ba8349111623fc076846b001e0664466458f85f20184626804f0b1e30d41a4877908d623d23dec46b10c51de606c804f0aa2153c44388c9184a03b206cc0d90bcf154438145d3997632e20a0c5510a9a17040a0459f86a2134a171c59f05c621622e6c5d300a916ee0ea8bec8b4b01dc031459b8416018a2cbc03305b515161a1806281b315442a6804f01b20fe20ffc5510a9e0c5a06cc55706860d44269804f0a9a018406c834d03fe0d441a1855709a6013c2a6806101b20d0c17c88eb051e0a8447142e383a6077445b40d9809e036403682e3186a2272181c22708d61de2171c0d900da019c03788950a8a019402785510a9e0c0c2cb831505c5165e0f1806286070d2418142e385c613f427a854f098e117445088a7112211ac22d454591260c1441c430381b201c4033806f0a9e0d0c0ba88ff11ae211c18288cd08d61c2a09fc5c5027d03662a8854d009e2ffc02785510a9a036419883f881b303640eb811b009e15442a680550b32196c2e285450b2e04fc18145978a8a013c2a8854d07f2163e1a6835111f9151602785510a9a0fe406c81d7023601542cc865b0b8a163c09f83430b2d04fe0eb85450a9a153c1d483a708d604fa2cbc2f911fd163e17c804f0aa215341fc817586860d4448240d982ea03622b6c349062905d62a8854d009e2ffa06cc04f0ada16ec02785510a9a036463487bd18d2179a09ac04f184d03662d281df0236211406c813502e90c0e5b388f482eb046c0ef8055009e15442a688e7009e15442a6854f032a066c5b385970cb217340ef81fb11a504d60ef811b00aa166c32485bf009e0b8c09a88bf188205d41118227019221ca09ac055009e15442a682b30606239c2cc865b0afe153c0cc800b001e04d40a288a9003a001c04082f7109e23045ed88ba8607013c2a8854d0a9e11041fc8061033204d424f40d980aa013c2a781e118fe0c140ca8199033604d406c8c3511ea166432d857f0b2e19642c788af1086007418140d980aa166432d857f0b2e19642c7883d003a212445f883f05660362424c441093d20f62cc865b0afe165c32c858f116220f4159801901b3036401e4845809e15442a685e70f7b2d9c46445e7809e15442a682f9119a) (q (ReplayFast.packedGroup 6 0x7540c585c9193a020c113858302561dc2129c947124a2184066885104a521b64ab8ab101a6034450e8c9314bd0b0e16182c10a1121ae0eb8bfc860b075c182486586820bca431c1b90091094e4ba82531249218649280f1128d217e1b083aa90bb16bc42dcc0b01b5216600780ac90ab0a8c2b4485388ca098a428c92f109e25b20e1c48f0385213e09181e5054208d4144484b891e12b423d48478226046452748458236044c56744cf899e15a2421c20f107b01841ad482d824e0a2232dc0770056196a333c1e5024e151232dc1b5009117b6093865a8b7304e40c385b902bd008e25780628037008c00d8b1e8b8717b42e14247818a0044175401b8046006c5894241848e0904284465b83e62e02300c34d05e1070e20b847c8037008c55281c30046006c4b680d301a228c453681230bc90ade15b816d869a0baa011c01b0046180200cc01900ce196a011c16d0036199c0e7882d00462a6c4dd813b107a28046468a4901a224fa41ec07301ee007c41e40238046210c06980d1144232345314843839e04ec42280191085211606989a1191a03444d8402392ba21144238845002e033448b8925130a008c4bd884987062e640594847922e24bc00f8c8d1249211609d81cf122e210e03980f3107b067c32d482d9522070c55b416d803605b4300c9630c022af2411c43705b6004c0b5481d86820baa300c0d301a2289c6468a648b1f132c2b4416d803605b44ae8601144232342c78a62903704042b4460181a62ada0dec1bd037615a227ac0790206011a21cc46502cd05b60b68079103905b600d882302da24fc0698a01191a0344524416d903a208c333878f00361804032813b105a00a464680d110de2a0454184f514b2206c0cd865f0202040c0b682fb14f505b61c180b3001e05b421c8568906b10e40b6882f80260b6a416c05701a6034462489f4903b199c09d882300e620b449f80d3140200a440e482d9046199c00d8601105a00240148bf101a603444fa48298a1615a2411c1c3152118060e186670036208c300805900ae016c03c8983005201cc089813b039a20a462a8bf30b0e05c41118c4b051120a6646892f0106044c19b89870af20a4411185bb0b7a261460583f907ee0e941e983bb01ba02341bd80ef0169180600d86670386208c03980290c01208e49280cd189e24ba0e1c6670276251c03788230386271a411c94700de199c09d81cd003620a45078ac7191a20bc527805900ae016c03c811901062b5c41e82230b7616f45f98c0b186e31540c3882303360fe432f83a5106920f66468a4f0232073414882890526208c64d482f8036199c4a38829105e283a41ac0ef01b920be014882d80de1806300881a9053033c5278c4f158d209e0158046904b2b5c411c3370af22b6240fc14702d90fce1a783f2902f15e414741c3833e205a0dfc1c30aca06fa40ec601102d13d60e6819d09e9206e09d8817839a13d240ac0790f7b0d0c1ad461580f20d6a274c61509d119b609180c88cd301e402346679562006c4ab8aff01a6287464680d114bd199621b81668cc301e402442dd856e0b7232fc0290099196e01e8c6d030d196611a82588ca315542fa8298857b0af415d85088b8f177c2ea45b98b72171a324c0f504a517ae331862707f9179604380c48b230d84165837084eb164401e401b84ea006c11185e516462c2c0eb85ea8bcb17942f4c95d156e034c51080d11926298a2f2c275003604ec0e782230bd1094e04085828497092c27d825284eb006c1118a99160a2bd457c81d704ea274c0cf81890b9232743b88295156109d654c8b0502362bd40eb8af90036088c4ab8ab1052a09d406985e5143a30dc014818b031200140cd8c8901de0132320c1d70f79160e0eb85828c7f0744652428d8a8e0a3231ec02f02c918ee02c8bd888df1524237446d8a9211b21d5c54b075515be2a3856e875b152c1d645718a8e15c2308c6510c2117ee32885fa8c5b194431646298cc2197a301c6610c0516ae33085aa8b7319242dc45f78cb2216a2fac5f70be917762fb85dc8c4f18a431346158c521852304c6290c1117fe31485fe8c73190431c46358c8218d2302c6410c0917f632085fc8c5f190431745858cda1612319c66d0c6517b62f6863e8c43188431e45b38c7616ca2bfc65b0afd16de32d85b68aab19a42aa46638cce155232fc65f0aa9191e33285548c87198c2aa44e98c8e13a22c2c64309d1001e2c280068aff15fc0034771823632ca2d0c5a10ee1204e2a58c7a8ae7151c2b945e38a9a178a23cc54f08f115ee2a6857a8713143c1c4447d8a9e11f21ddc551077510ee286843a871f143c1c7438b8a1e0e2a1c3c50f070d0e36287838c88f7153c23d447f8a9e11fa23bc54f08ed150e2858542901f0afc5c2480d809e20ba405c04f1059174e02788288b97013c41245c5809e208a2dfc04f102d166602788148b03013c40942ed809e203a172c04f10190abe027880a8037174c00d8acf12ea034c62e8a368037174c00d8a9d15f22c2c08d81db0276062c2e586210b522af41578c5d144d0abe04080f101b5006e2e9801b12ba2adc0698c5d1441015620f80148037174c40d801b127e2a440698c5d1401006e00d8c5d1039006e0e8813b0316171432d85990b8e19242df8581023602042c180f1128e01bc00d80551856) (ReplayFast.packedGroup 6 0x1a1633b815d0d090b861ed82e094f7099c1534a7789ee13bc27e8503029a078c0bd45b78b6e16f2536c515081e10a429b48ff888223fa535c3c106c20dc2532cb650add240609b8900852f0a5c29d46638cc6100a531c237045e142252fc16508752966287850b0731293e1b78508937f03dc07889be949b13e42838254949316742b4457f827615fa521c503071928de09b8170946317741104a27924628bc17c8a3294430be45a34a1d91ee0bec4774a0f89a2102a335c66b18b128060d28be6817302e43bc44e389c6110a4fdcac905f22b124fac4db043927c62eb88c093af0ee42d449d38a6a161432549c78bae08824deca6b01a22b0a4ddc2f7166926e64dc8a8f01ea27124dcc0f701e226e24d8c4e709b60e42412c50d104924d6289856e92431934486c5d70435242e4858921121203cc48f490b9216243407a8934921703dc078890a885b0574245842c933b26144b5498784ca0824156498585f20bec598497b89322e2a4b1c4990ad12576462821a92af296c4a880d1155924b6066892c928f251c06880d313e1251e50480cf149924fe2eb821c922f034406989f6920f15a41ee82d8920b0f5c2b446138bfa184a480c1cf093d047608e80c491ff07740b948fd87ba0e1a47cc00d00260d9c1c548f5869e0bca41bc05b00b215e426045a985720c421dbc08101ea0372002c52d0af5000e1db80ec8003067c00180db0002001441b40038b52304c64a8593030a000c01e4837839a20da476c2c70a1123ae07d80b691d30b54017843a91cf03f405b48e384d2042c0368639811203b230fc6390c3d238604f80a50d7910a6326862b0851236e24488da91bf104421448bd89b2136c45e48db859a10a2428c4170386214423b4647882e063c23c4605891a00ec197c6470c0a0cba46cc02d0099235e59c897305ee2d0246ac95515f60bdc57e45e38a56178a469c1a513ad23461658816919f086428448cd8cc60ffa465c51718c5232650489fb01e62662463cbc30439231631785da9187084c04f821c9183084c10e48bf860e0eaa115c523045522f61b9860b843a17743054445888a1422458c6470c5e10a2338c8b1153d17862f08670917703dc07889bc902f205c1b848b98ace0ab245bc4ad09a522d607a89ca916327840798ac0915f07a40a5817a9153078c45048a7859a1c6a271c4d709c60e42451c15102a61422450c14302f5227e3308269008d227607f81b1009906ae03b81ab0091226e59b82fb168d226651982fb145922561a782f0912707840d38891828a064a335c66b0c95223e18e83191339223662f8b5e911709642a14837833e20da444c2fb14f9221e01780b2906f00f463681848233046441b488583ca0a22331c6270cc522060f5806290ff00cc00a47898a5e14220fcc1cd03f21e240c24879823a023c0654847868e211a43ac0770091199e1568667081521ce1af83728ceb189c33a487187b215a2437c3d9070d02de04480e4816302dc00480b090db0f84189486386ca0e1a428c1ed1729213e1cb8658908f0afc17948458aa215a2412c4950ad1206e28582e184d2125c2b442d785ae00341704819805a0ae416c48178c12198a34dc3bf07fd19661ea836507111926303862b0852138c1b8464186ca0e32310c4e70439186620b84768beb07ac14745f18836106400a45e989ee10ea2cdc2030b35169e25b80628b4b17c414c45838aaa135429c44f58c0a187a253c20909a511661368457895a15ea14dc34304ef0d640314253801205920d1c02d008d039e017816a80e3107423b406d87b6043a033c11d011e0392027c3b701cd006e00d85e8808b00b4024401b803621b4022806504a601b4038806715ae271c563813b034600a427a8863113e013c40d804683472a444378a0f0346213c56741a38102027c2c1404584a6011454880d301a228046498a48808b006c436825309a2011202ac42100a902161d283f081070d0c1fb40458106049c0228c93010607940ea8847010a315431081a301a229b4150828f0ad615e42538a848347075462a862103ca2b1c150828f0ad615e42538ad8810b079404280d114da21441508816810b07944128ac705420a3a041c045010a0494422813b03ee1a6c182808301a2131c42840df88ae11642844083827607540c585c9193a2b5c52783350106089c2d3877104f214741b18391053617d430b40858bca04ec0ea869b031617246098845060a0cc413b85a501a204ac540887110a2160c06f81e7010a018c03b89b10c82068c19386188b4b04ec0ea818b0b9232741988a4f0106089c2d38279074a15ac1fc427783aa04ec182818b066217246098c9d0ee209dc113856b149e2a0c1fc83f7074a101407080df077601fc07780f306ca02bc01489b0808b134409d81d5008a21d4437865910de21144398305024a0cc42d280d30c922b5c4e3833700ee2b640f380628b4b0cc44378a41066e290c64881e70b4a2062022c8750542011243aca3101a62b1a022c86f108a21cc092804490e728dc0698ace808b0a4c182818b0662172464e87710446032c004807f1032160c03b80ef00c60804022486f90de293c06989f490df033c0688a0e90a32a0419b8a8484a721b409d801b127e251c1298851127d21861ee856890a325b44288975054231bc4c2485190a2324c49748518276)))) (q (q (ReplayFast.packedGroup 6 0x338e06b856899c300b416c801304d207040cc805d07462e6c062826318e133461eb8cd095b3316453286550c4e2ecc56c4cdf890a1f1266ec35b09a52b6656c87ae99b71f0c24e87be998f12141aa832e920f14ec32a862717650c0e016830304d21254286854f082e186423c8cb9103206441ee83a117550c0e134849519b6331c24a850d03da0c0c0cc805f0696004c2fa8025120d336e13484950a1a153c4828cbc99b30d8c5e04cd787ba0d9c00a80a9071132f6134850d0926153c66885688fef24843fb47b3997a1eca668c3db07dd2aee165879c8fef0b2c3fb466f8cde1e743038cd0944b289455d80d312c1335610c82bc816700c40594cd384de1dea645c79d0f4e322c3d84cd194d61e9a667c3db1051022e045808d0a11333610b824c999703b40824cbd997a1e7a663c4c7038132ee65d849304d214342a78465098e15a40e283dd0206331a664c9211005331e1cc8263197d33162988508998704ec1824cbd86aa32f20e8c06300820742660c26318d932fe4b88acb01a628d265ec2cb16a532ee286849304d2153c65cc3db0ad132de02081c4984f0f3461342cf859e2fb2659c3c30c8532c620888da96d305745b44cab86ae0fe2436c86d07752aae131824a94af253c52b80d1155532a62a385490fe91f761e183cd0fb9329e1ee83889913026c1c44867817e219a610c0811911274e5d482ac92bb2574215439398420e4a3fcc51913a513d627a832a8c1f087430783928fcf1fe43f34ca387861c9264dcc9b07e12dee1098b7a8fbf05743774631878e0efc3ef44cd899a0ab22ffc5ff0c6119165c086449943152c2a487fa993f07b45d845a38bae168a64dc3511761187e1a483f088db187c23648138a4a222a3b2c4850ec918761b1861d1025326602f835a9897024c0634b5b98962d6a64bc13111992ed65da8b9c99170b2c1aa8bb514d52e9e1b18ba697a700cc5e982d88caf195c1dd4c81801e004c1b74bf9814a2fe263fc05b07ed31ee2a38549101131d61a4831298cb177446547d7879a1f5a62bc48d090a1d7a3ffc00b00260b623ebc3c907861f5a3c4cc6309b3136440b44158a1a10543c445dd8a921ffa2c1c5830bba319410d4a91890a315a1d6c361075918263048a9098e7152c2a487da8eff146428a877e98e329c44b880d1159531be28985190a2a1e12636c0c50495297e009800d0832297a634c3a1070d195e1a483f68b07195c2c14c6589c2136c6314c5f80c20fc262dc2b906251dae242848d0ed51da6242848d0ed1315e246876097030d742738b8098a7084410d4c4f98b2192c5b18c1897032e041c64c4d828e05923ffc5470a961ffa601c54b1805183e2eb860e8c3b18743088ba687230e44625c6110c392da662c890d96d21934272890c92bb136c4ae49c7938e14ea4e2c12b138931260ae86e4988f083c2694c4580ee134a620c15d0dd930f61ea8365070e196461ac2b9186700c416d4be1892a2f82618c3d107921b4a480c073120130ae1e48c2a985b0f443414c2b87a21b32614c3d506ca00cc017838c96bf12545af4c2787861f7a253c495062a2e0c19f834b094e2d7a612c497094d307e1e488e2983b057436f4c1b82f2117260cc49d0a3615ba601c361102d274e10989d28c930b443244bff8c420c523fcc3c1078e1fe25fec0a51179182e24486288b0b182c1bb4521842614842c24b0b882612745854bf98c162a925f0cb5f17c12fc6015804c9463084c10d48ed858a23b22aac15d0a8e28c42aa4be197c20c4a5afc013001a2d7a5f0c06100b62f825f6c4110a9222c23b2c489091a1d925f0c20f0c412d7e16382b914bd2c7e16c843a8d770f341e883c90d751abe1e886ae918b04bc328421f918a087a45ec8bd16bd188619f8b1e86eb18841ba4bdb890a318a15fc2bf068e0c4a5ecc4830c512f1e2a4841109062e242154bc3938e14e25d5c367070e0e2415c80a900292af600a80ad15792e7e09686b0973309944144b95801e00440cc8061062d2d9602e805f16c92e3e008800d01652e1600780ec821b221c076810c9703026c10e4b7b814a08725b8cc810a712dbe2cd84d296d718243184b678a5611725b2c19900260c5a5afc5390c9a2b5e2eb860715ad2486490853a93eb18a4321864d175627d429b4b398a822512598c8991245271e4e3864c8d93029c3644afb86be2bea44dc89b12e12c8e006816a963f0d2c2694b13973e14ea585c2e908852c161678b9c95f7029c57d4aff85d228fa57dc51717952be60b1843a95eb05140b54ad98f5a12743d94ad78c420dca471c5470a26318a331c12f0cc507461ed88e280030744000460587a21812435c11b10d50c1608d830484f3075c13c48518aca21420c2c1d7030918fe039863e83b3076462946478926191a08ec08f0239227e03c889e8c7701dc31d4ad38aa203ac008854f01d2017c18b811f004918662488618800704840014a77889229da027c121009d2b3e0f48b6a958f0c541898365157b0ae41c64ab786a22ac60f68062954b02944394a9f872e150a54ec27f00092a6e0f1817e9533003c004816a952b050c0be4a918caa2f1a547c07900952a161a881270af20fd24dfc02f016922d64df88b51529201e1ec8388812f147c28b851d100d000e04b800282e304dc0ed8170816f048405b4a658a262992540c44d11e9) (q (ReplayFast.packedGroup 6 0x153c14982a11022310c05c819b008207040eb81f3115e0e9c43d85bf181a0bbc0e785a117d103ee080850d092a099c01383dd0ad206bc08180fb0c760a3207dc1010a1a125413383dd0ad216041fd8c870ef2153c27f829301de0a8460a88110b7e2f8c621813b02ca03ec646825f181a088c13d857d026616c42d68c510bee05dc1988cac851b00ac4c38048835f0404286849504ce009c1ee85690aa2167408182a1102216040d7845b02262a142be41af89fe0f7407d8165886e0e32081c50d092a099c1ee85690aa2153c2538024804f0404133849501de1434013845f02ca15641de83d707b6040c0d782c9005a206416c8b9b0026106415d828f008208240e081d705521864136849b095e220413e82190a12144414682e50c0e0ac2146c28d0cde15c2147c49519d633dc022847d13f506be24a843b0836105c0eb81af073232fa0ebc209039b070461182a8835f0ef40cb81af05422a1440a41af8526097c11183a3035e07342ee8a1f0e1a177462c864d0c36144c0eb8c6318ae2a4445e8c21075907364bc8ad101a628e20d7c95f1572034c5114165892a117c133829301de14342b484fd0b3a166421d8819004a0a84408858118860594084845b022606bc1fd81330b6a161c05c819b008207040fe85ed115e0b8a05cc54f02de02e20d7c8411015059640c802517362fda013c10104ce0a4c24a850d0056321c0d783db197210dc2c0854f0b3a1de422f802701f6116c089825f110e003c0b2819b0412204415481cd188615f413d8c10835f10dc0808267092a14340d781030ad20e8c40541af88be0404133850d051e009c2ac83d7035e08244c382a90862298c12f42e58c9a14d43e342b18f3e16443d441f380c207cc1ad8c24835f00ac24a8165083606ba013cc870056099c14984950a1a15a42a785510b8a16743bc82e5004e0d7c0b2819b0412129c40880250f1e073460a82b10b7e04246218bf703fa01fc2bf85ce86bf099c1d38108851f117c0808267092a143427f85030ad20f5c0d78041092a117c28181af04120aa4542828e858b0b14188428f8f7a30920d7cc87005605940248661002601dc269884508fa339a080c35f035e0f7414784950a1a04041c687e70a0610ea080c10119c11f9e015850d035e0f74147838d09fe0d940de813f00911f761ee8c688f270d9c634435f8a1a0a3c0d7849506be0e841ee838709fe15a232ec36518d10d7e0d783dd051e04040ecc3a1071d06be0ec81af051e117c24a850d0fce10ec27e8419082e32e407f886d06be1e4a28dc51b0cb91e4e3e3876b184e31921afc86d0bba1e4c3b4835e8f2733a424688e3079a0f0c3c9435f8fba1e741af8abb102d21b628183db10d91f9e0ec81af005619841ed839f081507660d787e703b11fde0f984c08fcf00ac3f3804883b30a3c51281d90fee1254286843b0a060f5c2a88c7519da0eea512c1d9035e0a3c24a841708762034015804900ae0c341fb49fb80ee33ca0ecc45f13f6289456c81d8902b20542694a2593f606bc318c6310bba287e3b588cb0f8d27ee3fb81af051e125420b843b00562034422c04900b60c42406c417092a186423e814519dd1fde0d7828f092a297a2e5c97915a2034453c41d98fae322a0dac9fb128906be147845f092a14340cd82690fee21141ed8cb90a9e13f42a8843b170606bc0da8bcf0f1e00943bc84d3102220341458c17039a219423582230b7e172c09d8c3b03b12116422841708361fdc0218a1f07dd256e1eb895a908b1254147843b035e32ec0b087f70086117c4228a1f87ae00544adc36d01c6248663a83ba908b055c3eb8c8b0fae256c49047f784d212542868ce10a1a1254147845f083210ec0ab81af1976285c13488450fae1fdc64587d712b51fde3eb80390fed285e1eb83ee92b72b6426d85dd19be318a3fbc7f71242086c2ea851b96c6336c28d47f799921fdc4908cc6913b110439f487586aa1cc2147c45f051d21ae67285088607334c3c8428f8606066c0168875086e0c0c0cd8ceb092a03bc2868c7f09a6227442382b90c42011462d81ff00ca0a3c2398cb901fe04041318ae712b628940ce8aed15d62a5c50b8335010221aa4adc95b156a034c50f4b198e1e2c3e67186f095cf2c3c573819d163133de24a819719de186263fc303033601143f3c05718fd1cce3998b590e8118c631887e699eb024c284472b8e4629ac395428f80b2015c1474cf399ce134a678cb2115de067458a47558a7619543138bb30e650c0e016830310ea1d522dcc01d0b7133be23e84b103251d56181849519d6134c24d87550ddd33b607f85688e9f194c2fe875116b21d3a674cce914c9339610a8ce4979f2f3c2b4489d860633ac24a889d09a533ae016866099d31d4424e8752913b0c0c44e802d0092339e02c805b098122762178303092a14342a7861908fa131425784b111391d565328754913b064c009802d008a0b6402b83dd0ad222741ee83f708160fe41bc83ba860710dc1814cbb997611e2672c2170029338e13786fe99a307c40bd4bcf979e009228dc56f0a361efa663c80918f6331a181c269092a14341818cd110320ae41ee88451705338665c82630b39334666883dd04d2125428682631491100e1e4835508053346181802d04d2125428682d90026334467181c119c2066465c81eb0049) (ReplayFast.packedGroup 6 0x2aee13e82aa957318d43394ab587a2238a552c26519692a5e1e888ca8103020408980dc82a706540c9815308ed2a4620b8478950b12b423c45f98c0e17e2531c27f04bd297e1eb88288bc3034452d45738a3a17842b94a4988e60c4a521c3fd06a6309251cc3c90c5128d61ee8ba486ef0f3c1bb49df92aa11044b549db895a18624a3ca43087509e608d82788cbb123c32e492d8a9a209246fc48311bd1ea62a387a88eab151c3aa486387aa218a0a0c54b028119d61fe8675170d0806103820100c502be0188b9b015d23961cf88e4897f14ac25f857a91a70f34552484d9752274c2b284d28f8b00c416c45a58b4a14da3d6c09f118d169e25a85a68f270a0c14080628cdf04bc1e583fe8c7728d44b880cf14e1146e0e481c7040206620b2c479159e1172086c3c717690006035800080db099c03640278792232a00cc16504d2043424a850d04c600642ce8cb88033059401382690a3618ec0b0801902c60f743c9451b82ca09a400c802707ba0b4c24a850d086e07242b4851b0aa22e0c06b401988be0434131816504d21254286801914910c56087810b0112221a00cc10d04c60594134819b004e125407783d707b61f140b0866f0f5a069c45483150746131c00c431597060c54008888710991f1613484950f89213602f8cca80332c545a28b0313d625c45a581d5027611ac00c4843842e03b23f2c31500491f1665e83ad0f67106c0d747ad838a066402c806103da3372337c3d7197918ee24a81c7039210ec101841b082e06621d6c1c70392080c0cc435f89622114269416588be0592193c947128a24b449141658e1e1c340b287ac83e720441af82ae82cb1c3c31d81f3092a105c0b2810d004e0eb419382c9087620346148c85061a11e425884c7098a01f41f28062864f1c3431d8027021a05940f983ad092a105c193843b13f630a442643278c760b4c08680270dba144c29c82ef0ca617f4384848d064e238a2acc2f915d90c9e5ab82e9064e098c4f243ad892a105c0bb843b075a19bc2ac8619098a102c1c183f90242041231dc7b3157618ec165874a8f671c343d9863b944a18ea3d9cc590c9a181c3a587b1879a2e723aac5490f8907ce0f987550f8d1ea62a587a883e7117c0f947af8792328a32ec4ab08f107ce0f985470cba1da43d885eb86aa0f242f5465d83e6197467447ad8e16313c384465d8f661ebc62787ac83e71c340b281f30cba1c143d9c48d183d1d3e24686428cbb105c24a874f087619740bbc177112616c23a7c2c90e9e3162337c495075a0ac228dc54f104907ce33787c70cde07cc22f8c7b0ed2146c1e683c90fc906be24a81ae8b430b94269457f9612234c56f428d970a064a0f9c57f082e0434013849503e62f4c2ac87b3098a0e6413185a083e715fc20b866f021a12540f9828d0016156442184730732098c67886ec851b12541468b1e93a32d7c5c147478e8e2c344ef81a115c91d1e3a3819d034a276a3a3c9d1033e2b822ccc26f0e8d02e6408802501721662337c66f0ea928961e687008cdf27ec337849509a6287e40b8082942f1254310886c93f7126c53247b39086051423c4733805e043a337c10d0afe117c337853b0ca617f456c83990f660b24399495f83c2065243dc56918ee042a436cb5f06250b9603082e4909b321423c484583c2079c23c457f882e12542bf81f316be131c58f84790ef3002c318c1e1032505961ed816507ba0f5c1de845f0c6105961ee83d7021a1de42d881649087134c23c835b00b2064a420c261165d205e02b8c988c6318c456c87690f3a2aec60187a682cb15640b281f2902b2bbc4f581a516411f9e02e8bfa8ef315fc1d6466f80f6210a31dc48d11c50fd62638618875b105c24a843b098e186423c82b903c20c44172c05b041d043601384950a1a099c08683db1972042c08782e5109a32d2086c267004e1254286810d07ba15a42a78551075a082460381c5004a2d9431083f4875b12541ee82e4874f2d7c18b435f97ea1b740cf877885cb1434133856909fa0b941d3843a821b099c01384950a1a0d7c1d685690a9e15441d38209180e07140128b65172a04322e2c145032d0e9e133810b021e0e9c31e45b1901a05942acc495095e188430c43ad87ae15641af8267004e125428683ad041205844c381c5055207ac0cc841704be08dc117827d0a1216c425784c500fa22022d8cc250c320cfc16245a193d62d1c1928b368b2301640308cdc8aff224c2bec495082e131c23c411f823e03b21d6c35f04a6221c1af825307ae009c082812101d9094e007825286bf099c01384950a1a285c2b484fd08760b96085810f074e02244268031004a0b8e15c801485630ae43108310851f2e0c20c828d857210ea0f9c619092a105c67781af8016004c58f41018202284c49480d113f105de20b849508f211f4257816596be0c42081c20903910406080893301a62942080c0cd019e252207dc25f130d009e0808267092a143401383dd0ad2153c27e855101f610ec01684a7004a040c0b285990a9e0f7413382a1102202e40e081d703d60e9c43d8109181a0e0c2be84c50815040e080850d092a099c01383dd0ad215442a780fb094e0404286849504ce0f742b4802509fa10ec016810302cb261c31d804882070404286849504ce0f742b4802509fa10ec169859908be))) (q (ReplayFast.packedGroup 6 0x46c049809101b220cc418869706760cd4199899f1342037c423433b83be036410389090ba2268c2a28991194a265a103c90900ca01d403183451345077e48481df00ca01d403183431345077e4d381df040e0044177899f10d205e44c98441011e263c06c811b04461732103c33d067624ea0efc90903be14bc06441df934e023c4c7811b02f2264c049809101b201fc008800f106620c4284841d0332265409d81df031611ac4d082070d2e304c2e4c0e1074a2e0a103c01106620c4a0efc0d900fe172461b8c131906038419e833b074a267c5c989a082f323240bc41cb921203220bcc00f02f1036610381cb001e05e410380d9134e077c45940d9840e072c00780d8840f264c0e789971212072c4ba81db1336018c0ea899503ba269c0078ba3040e15e42fa4975932607741a889a692a72424062407580ea2642484c953121125b6451819892b301cc4c848b39166266a4a0c9411319254e4c880d1024a26324a6c3d90719252e26889a29287024467a494193220344484493b9342211c4cf487f857a21fa464c239133122ce1198998915b0be4484444588961112197c3c9091a0cba41cc0630b4e20e23c6c78d12fa0be45a9478d85ea0bdc4c447778a9224ea010c02111911d5e3c6826f0eed16663a485990ead0c0e18187c6907722cc4568325107524f649e81a1033a26b249ec9a9033e2952347c09f014a1a3a49dc54b0f4924de4de8968911f223c51e41af835e290419089a2835f0c9418c89a0829f004c0a781af05bd0c262868308926323dc497c2f7125d2396285850f0412098c472492f85ae23c2495c2dd073e23ca16ec02d05b91c4605286be876704841d980e88cfb1c44098812d0cf91c46388812b0d05025604a80e48e27307438948b587620462040c8b5010111b61ed86a287570c1c242846d0755244e0d0819f142923161e588c49223033c5154069937201a2487c9111256243c0ce89129257067c0d0894c924f0f4c1dd49119222252c0d28958924b004c00882188f43152424283d10c511a8e2a68568878b0f143d083cb0d410f161e283bf0d45247e1e48c2c923b126416a8af8838f071c48bc077008d24364578a7708f122fe244890c914b312439644e589ca086a3b8c48b0ee121ee20788b090c3120c5f642dd8a1a143c16e485d814a1b0a41ac041039120be287826910c11dc60ae890c847f142422e814d047d1976005882e847f07bc11f81788bef00a400a80a9009917861a8834900e1155e2ad8557038202e22dac5630aca042a2d9c51309162da22d7c50f0aa20f542b445ad8a2e2e821c9c51d07262e1a2cac5630ace07122c9c031070d03de1b188be80a3107432e402181ee008402844ed834a01ac5c844cf87ba0e321dbc4ab00e103de07b8050860307b40cc41fd86820bc2099c3cf0c51037606e80f501e2270a06ec9b701ee2a32034c069133d02064d28a0501e6284a034ca0d01e627fa028c9c101e226d2010c0f51515007e14983d907f6143c0348b09003e0e0c04088a509da037413385690b5a0c0426782a1076e00840d285930b2a16cc2c3813300a207f2267c01f070602041ec80dd114a143c133840b09da133c15445ad8062125c41a44ed92e2034453840dd803e0e0c0408b0907f603721dbc96501a2299a06ec03100d20a4c05680b700fe03744a143018bc2254208bc17f02f608ec0a640db899621ea066c08b015902ee0a380e68103324c00f404f84ce042a01ec8a30325007e1ec801f08162e14080401f809e01a4584801f07f60a4c06680bb08120adc06d811d10d232440078117022604cc2d785b50b5a302c61f84ed010200f41d2819b02320c044b7831d12d90c061118235047217dc4c1897706020eda2fbc31d12fe25d419a83b78ee217dc0e581db0326254a08bc93d1272250419a8235047224ec49b811703b62f9206dc29307f624c406d811312560edc18e892e876f0d244eb40db80d204cc2d78c0b063a24bc1a485a9074a0ee41db892a8177034c027cb09009e02ec15b80db0226045448f811d13e627da06dc2b700d20a4c1fd81330b5e302c48b811d1922247c03f80da81772c2402783fb10ba02ec48e485d856e01a4149811d1922247c03f80dd8226217409940bb9612013c1fd829300d2045409985af1816249c15b80bb063a24941a485a9074a0ee406e891e82330d242d4404f807201b4027829300d22c241fd8b65022604cc2d78c0b170a102408c89f8970b0f64204812507120da40624b6588122812027c40907b2013a586c8a31745013e027838896132c2407b80f301de0f642048b0d0712013c5024b0d81de02dc07780f31612102401880ad010e250a525c2db002202b24a1ca4b01a2250a267c2a3099d2c261ec840b070603dc15b80f301de247c090811d01d20ee4584891781a2245c4f9c2f913e52c26493831d12492b9e0048ae6923f27fc50182f9123d2bf62408c6295db00ec37441f9827206740fc4ae780220b6a572c0130022335210fc21f08591b3e57e822716551ace1348493199d07a636781310d65052e0a581e902f122a653b88a908752b8615c8c74952312445484107892e041a4aec1f102fd24fe052893e921b243426b895c921b243429b458b8b162d822b7c515093a15ba56fc50307760b1c63a4a5f8aa2297a56cc34906212b4631084af08ed) (q (ReplayFast.packedGroup 6 0x26ae26a84df179526a6244899a934f099c15649a584ca19a24d1c49308f126861ec86a28c1f02fc109860e933f0f4c18b464187aa19024cec3a50621266e2a58cb28b17162c1bb487b891221ea4ccc3830165149e2938542932f12e45b349958a2a146437d41ed88ee11f40f6803c89e707ac27949938a060e1a2e3c3dd071d03d62e3822c81e303c407a80f3142103c603280f1139100060798000833b06744e64991876a0d24162498f87b20e3a4c6c5510a120db41b58014931315ec1fc498386fe2dfa0eac35909a5061e1748068827704ec0ea818692ff124c210819108f1244648889668d5b0d2c52446938d261ab24becc9104a911fe20f830f08fd25de082810f07ae047a001c003016e0ecc1c441ff82420d245e8801103fd17e61858ac685fb2e742fc82fc92eb09a4355440f881e236a4b1c12101d12566313866e8c5b122431643ff8c4604c41ff495383862a444a5c34b062125060bd88af03c606fa05ac011001a02d249fc93f044107d654a81f4927f1ab4053879e827304e409b8af690bb027c42e49198a0a14ba453c095175a03923e7c5670aca10ec06c8ade8d3f027c052869e8a03229c3e7812b0da109d6079827483032d740c081f1152113ce27d84f30a02141c4b645b9891a1224242801b06460c6c4ec89ed123227544e781db0b7122b623883ba87230d8c1c880f68c93122432440f7878603da40ec48f15a1046e02e8c5e8003046c00044ef87b2207219cc4ef11590cde2a78336848b091419c41f3980e07ca359c54f0d65041e1048106927b123c54240978ad6025a49dc533012d040e24b8102876f123c1db490980f2068a0ebc49703ad146e132851a91a3123c67748c9892a2c7a1afc3dd17550d3e247835e8207099408142c388ee11f41a78ab085670ee41594249805e2ee2121c011018e090c12482c280d701ac500478d853e15a213ac06b04e908a63c6822916a122ce4ce8b3c915b13dc28284fd0665229e09681310d6921c65898bc88c5b190c631862d09ae236a424c4f5039117fe2ff8b58905f125c417483389662a72418cc6116c1207e24b820909ea040a258c2e9096110a6631853509ba10a240ec3970711024e1cb80c5010e024c403466787b6099c3338a7a8e230f6c2054649879a192234bc3cd11a119a628689628c7f15044c34633892e114230fc40f09122e2446d45d18a1e21c2114c22916a908e6614881e8293099411c40e7829210c40734377814e0dda2e6cacd14e603444b945c9860206fa2dec383172d06960d2893d1355168e12989be8b0f249416140d5817e03522a2c031109114be127825103de037a272caaf14ba03444aa40d989220362215c48b02ba18ac2eb84e5085513d60b3816b092e323a167c483059d138e227895c8963147c306863309c511c609080e4834b00e449e8a53034a29820cfc039033e15fa22ac2c305d5111e0f7882c888b0b2c4534345813e1c4219dc4ad15390ce609181ef05110cde2498b98831709940c54335805219a206ac09f01aa168c460433385860bba0b4c00f001205a218bc54f176d008e25880228617004400680ac860b159c15342b38242187a13cc4f90a0e093a126ccd108f108e610482a484531e3417d8980844b0f0c242830709ea03da103c2130f59079e24c843a83c30e841c441df809204120e5c213127e19345b0418b892e16ba0c2c12707ed05e628284f70499053652380f3135d050613382a8826b00b4171406580ca2502070c44d1129037e0a6817a81b3105c21d406580ca254a048c4930391023e1a483b906210196032894080eb15e409f4065802201d44d38091066a019403a89a703e2264c04781ed132a16ec11181ca811f019403a89a703e2264c047898f03da265409d81e7132e256409a806101b201fc00885bd18a230dc6058c2f0316038419c84690281024603a89a7012602444198831088901d609a809301220364419883101be265c0bc818500ea111c4cf4075867a320c03a894a830b05e42de806501be265c0f1899303c2265409d818511fe267a0c2c06500c200441794179811e263c03280df132e07844ca81e3132604ec09a806101b201fc0088c371816062c070846908d605061d283171341037e06f8993133208e40e540df8022037c19b833d134620744cf40df92b204d40328093012203640088c550b0e2fcc06f899b0c7e264206fc06103d6265409d88ff01be267a09ac08f03be263a06fc8331062037a032c093012200444198831026a01944cf80df888e0bca032c141134e242409a806300ca037c4cd81791326023c4c780d908820cf40c281df822626420c2c5cd044619b20a0c0df133615e44848291046a266209ac135069a267a09ac343115a268a06fc1df06a2077c0498091106620c4222890900c6037c60981df040e023c4c7811b02f2264c03f8011066604d44d083450b9104d600881df11ea267c103808f131e036408d817913260244049890900c60ccc22a813518aa325406f8c9d182601fc007883310620acc1858199098226542b58575027609e40c28509060a03841148225081a121c0a0430b921220cc418846906160e94297850908e20cea297c57507f10d1623484730677330c4ca433591ea267a199c90911ea267c19a89a306660ce44d0433386b231d425683f681bf077c103808f131e) (ReplayFast.packedGroup 6 0x272c48d80d11365262e56e898b01a22a2251dc11908ed282e15e8a4e8ae7008c23c405580aa15cc00a4447897214ac223857a920b00b448246b794161adc09886d2944b015450346b794161ada357c41702aa29722c5c69304de162c18146958d8a1a5435743f3908e0fcc23b42f3908e0bcc3cfc0130f3d2836063863a928b13542144905920a043a489c94512262b0a482c04900ae03b23e3ccdb0f8d1fb62a889048f3f107c468475b89121d6a0e3c1c703811dbe16682cb0fd91d6e246875a84df1e7c3c3826f0edd282e096812b0fa11a56137869493fb154452a491385ee2b12179c2f311ea211c030815291a3123c4688476922300441ea830f11591e8e2a587a28fc3125421d445b922229a2176c2cb0fc1045621b84668227044c08a845b178a0bb2447c383015d0376512874280cb01a448582f701ba019448980f313f906be0d7888f1475244e50582f71419033e06780d112252a1e33b86e50c8a1bb2444ca87111224ca575c495083610ea271c80f112a18620a5c14b09c62a4254dc3d908a1297606c82e30385288659f8a2112e11136407844d0c3125464a88af305f22bc22acc55915d52906140883893772c7458d82f712c122ce471872285eb22cc17a89bb12dd28961838728930b289459b4969817e1bca17ac98505ea25a2512c97105ee2cfa17ec2cb05f9285659c8948939315441eb86688d230f441e186908d430f441e186a092bb0f44352452186ca148415c83ba8fb70f343ed475f91a61d7a206c2c9081a10ea243c4871195251e2428a1491872d1c2688b20906b166c41a806289e713ec18084f30af51c9e2b38565128d1b1e1e486c68be315245ec452186ca2482099c1330e1510464cd872682671bc409985190a6a19342eb88c30cf504ce28c85350c9a175c0998b7b0e0104ce29081330a6609842f8845f0e12104c1ed85190a6a19342eb85491182104404d82d503be0c9a43cca9b12ba134a2f8c50d0b3a0b82290c521163e21e2055c0ab015217c2290c13307ba117c52085190a6a19342eb864b0a921c24209852114ba23024e1c3dd158d21e628c854917b504ce09987068c8b0f2c4654133826614642418549144a318a208c5d704261912099c133077a1042099c4830a92232a050c0a1079e26ac09947db93361f6a0efc0c910f2317402b81de930715344174753891a1d4a358c6b102562e7c3e642c185820e1a0a7c143029d14be1bf852e85770aec4c1495b8022256a276c1cf09d9075e13281d6840f1464103419f83ee067a0a7c00b029d0eae1e183aa91bf2fd458646cd98ba270a358c6b102621b32208c53b0c9a175c31585490822272446f4b53892e1742529c8cb135631ca524ca4914a60c4a5a8c7770fae232a59ac509057a0dfc3e24b338eaa232a368c3d10da12c7e1e683c90e312c4e0638c5d06d2201a587c66d054d1ae61e886b88d7f0f3435f4b0987a20f3436046b9879a1ae23e0c09b17851e0628c85150f011d5e3ab87c095f30f341e187d88d7f0f4435f40f78f6e03dc3d14af7892a14345d242a584be0a92362c3d1079a1b12357c3cd0d5d1b461e486d08d2b0f341e8869482470f340914ad187a21a1a413c827038116161e780a70b092b1e49680189563292432c4a8d80f207123c4c7891517137c1b84571961e15c2148c29105512a162a487529087047442182548eb30f341e18758950709a43344a7b80ee32ba53bca91038612ec1884a6f915e29ba4bec52d12f91cce1008265055100ae015873294e70a1425b800494c30f6c5d2452f811a02ca091c3d10cfd021e27b850509fa140c286852f010e031402e812314c129c602c81a294df05ec0f181c094c714543b3429d853a15a2126c8af0499280608e8a0094c3106c0bd8178904f209c0e244238846022a52ec35d191128e62448a3894ab0f4c2b4427984f2037a529c3491491054e0a9847a94930d941ea8a47915a02241dd46b987861ae240fc265103d290629983a0940f143c2a883650a1107ce06b81f2922701944898a06947b04945554a3587ee04841dd4a2b94de03444b740438012010c4bb4a158f42266c35c45938b260e2222ac7650c5108e61b2823886830d0422a4a1186a22a7211cc50f0aa208e2502c5490f6d2806043808093ff09f403149f784ca0c5a4f9c86914e127b6136866a8ae70c3c23b445d817e15ca038c45d00e1279e12b827f153a131c15545f98bf231d24ecc8a3032d08fe256848f047e115a4ebc52502cb115c0938497095a115c0b281eb0611014e029846693ab143c51a49cf85361c4211fc23f02c9035609680d4864b0d9c1c44319950e29f418c8a8286430c84192831d0632278a192cb33064a279a190c9e916860c8459a49cd8282298c15641d1850207424e4c2c917021fe2307c5230c1d0efe1df85ac938721e408449b587ce2ea234dc07700951926097869a8b132a3c622804a88bb203c22e441d8c9216221dbc199060207ac2bd430987ce0a6c5b7423f83d615340a989911619059642589b51279014e2f18127096614ac2a6848f083a0edc02885e116f22644188888116ce059411f800d04160c242b0805309a52706247841d076e17845bc83110026306a4dfc265055926f616a88e9071926e602688d9005603624dbc417127926d620f8ad8935f0e8432c4943928603124d6c3d9073d))))) (q (q (q (ReplayFast.packedGroup 6 0xacc03885170a6a19543138bb30ee501c60388533039609a44e18106869f1ecc0eb41e784d20f5c56341cb80e2079c09981cb04ce0d3a1b8c11b03290d3e29989c283cf036416482b308be146429b86530bfa079a195c53300310ace03885330306099c134813301b200641f18788820f01c429987b3039609a40c182b30266041c4e4811b03310ace13480d90032272407941cb8f66072c28680710a660a44099849504ce1fb43eb82b3090a1ddc44642b38f66072c28680710a660a44099849504ce1fb43eb8777111a1f5c28c8c57091a14dc3b0864d06c2181c3fc840d06e10a4606c80d700322c6c3c441cb892a01c4299818304ce04cc06c841711a215f400c83e30561060e24a850d08da006206bc4910a9e275413380d90922143400c87ed095a2dec61284ba80e3035c0e586f301ae072c33f80710566041c0c182650522117c06b81cb0efe14d432686370bae125428688c118ce152424286450e3a1c6420989fd08de0c1c38b42b38522117c06b81cb0efe19fc1e8853518ae193c159429188be035c0e5877f0a6a193403880d905220ddc09182c9082e180c24a88e30e4612b44db847705fe0cac1a9834f16190dde06b81cb00e203641488b908397072c22f82cb06ee193429a84db0a2a161434c43778c0e0ddc33c429184ca08240818107031e068c4848057116e0a42194c5350c9a181c46942b38c8615243cd426f8a1a03641c0831681af035c22f89950a6a19543138bb30e0908661648b5883cf1c245ac870481af0f64038850d0432099424c866913fa13fc2a784fd051e26f40f38025038e2f7c0f581a301ae20fa10cc45f04320f64268840b0a66097c4348601064e151417a425d87d226d210cc45f04320f64299825f0b3a20943938517013614d432689f10de10866299825f00e2167424a850d11b20b54217821904ba2c4c29880cd0c7509760ee835706b21e4c1554219885e2364299825f0b3a125428685170a6a19342eb82191712084410e809f0cf5086620481dd89a60fa40f44181861629220a5c8e30e1d04de327899b0c9a15243d086c70c5101c6299813300e2036414582c90a2e04dc29a864d0c0e210434a8b9d04dd04de0388517029614cc09980d90922105c12d845f07e606041c18137135d06061458b2f167e0ba43ab41378266153c24885d10a6a192c5b184fb00e204dc54881a90812134a0a5c071026603643d4853305160b2420b854f0a1a145c0a587ff173608645348a0b0896096c30c858b0d722dd440c89e1165a0ca4631414b8266036416989530266105c27d891d00e206440a583ef06ce14cc4038c5d04ba31c20a5c533074204cc27d80d900e2145c248854f0a6a192c5b18b7b0ba206a42698137893615c2038c133082e01c42268447132d01c6099807101b21ffc0c08491082e0fcc0a5856b08d214cc25683e304b60e645778b03167e2d2c09b833d11fe077422085c30951052e09980d9026603ce25688b305721862038c13301e6111c03840f3826613ec20b8a8b0d260f5406c84910a1a14cc1f9825b029624f425683e3062e06c415980f28d270f541b2841707da1a4c1dd8095140d2a2e09980d905a622ce2568ad90c3113ee22f84fa8ae315c43874789895a2dfa27dc5330266096c06c82c909f62a2c63785350c9a181c5ca81230f1222ca5cac5330266036412d84fb151631bc29a864d0c0e0b245c9c553173a2e4624686e096d3131c5bf4a8b895a2dfc1f1859987322b0a27dc1330922297409980d905a6124420b850d0b32153c28384fb03da0c44030805b00be00f42b945998a6604cc54580d904b6105c2a7850d17121662545c13301b212442568b7f14bb09ac2d740f3874203ca25eca8b0c5112ee24880d9082e1ffc5cd8b69097a12ec0c98a5c8d2715d430c4599851604cc06c88d913d62cbc2cc803b0d252e261bc8cc4970b071c65780590331146e28d8a7194e20662505c531141529ae0258ce70b11246e48d848d18ae29ac242876097031dac4654b7f8c3212445bd84d305ca16a25bdc4c516ea1862420c39f10812de6289854718c61d4e2448b6e8c6312143a9457d8c6215f25b7c48d0dcd2da65488619032601842d44a698a9e124420b8a6896cf131411441e9898e07a2543ca870a112d962f28254928f251c0cb4a8782aa0d9a3e9c3b110951b8e3a38a86827716ec61c813a8dbf140c21d8379073d12e6345803b0dd907a6262807d0b4d03ce5818acb13d62d2c59f8aa701e611040f44055895a0152038c417092214ac25c80708c931b9436f86e30c9219da3e5c7d3060e1f2a274c52309d120d624b8834916f123c45b4b618a9a228c1db44bf850212fa59cc67707961b9259bc66d154921ee168887a89d313a45d347838a46147c3c149ab8a9226ac3cd407b80f60d6a58dc4ad082e2a4430c8b0d061a01641ad834e961b22443d9819295e701740c9474d8a961d32561c67d15952a2608d8890920b043c482810894d3282c21d4a5598ea291a276c3d9081503a602f80e8883f20b422b42db8a06107c16d838c849f14b4648824e838729dc15c81c282e313b40b84335866a102a527c5490f8505be5b6816f0af5272e1d18100928f064c5d1805d00c212f44c444bb801a002c25e84bb03260c4423e447b88f211ec20f83109237318c29a8b09079a1934327894681a3) (q (ReplayFast.packedGroup 6 0x135426c40a18c0e12f200dc1970036073435d401b81e6006c465854918ce26aa00dc0f3032e05e400f80ab0a761954313801b07c6072a00dc0f302f214ec32985fd00e202840cb87b314e605ec0cc8499051e258c24281dd063e006a0eec4850fde006c18d8b5682f30f340bc41cd87c61ae20bcc0f302f2145c29a864d0c0e21cc465854918cd05e60ee80f3832e007c29980d901e60f8c0bc41cb890a1f8c33786c0832f24ec29a86530c6a072c0cb81cd16121afc58586c4832f0f340cb81dd917a075e2428c66839b065c242879a839724ec29a864d0c0e036416487b10e0102ae24286b515f61f22050c0ab0a66028435d839d0396232c0d2c0b10a92319c42b40a1892a007c28680a10d7209ac4fe40a18156072c47188cb034a14ec2a483e30c9a1b5c05087f48397154c5fe8c56834b294c465854b0a921b24639419798c6238c2a48ca915f61b5a055c01f0a6602ac0bcc2630b31052e4c88476820f01845e640ab803e03643ff826b0395026628180ab099d01be28184fd123100d6558865910c60ae4524401f80e2007c0838034803f0cac22f8035041200d40388107006a125403780990a1a065c0a583bd0b3a1e3400f414b8c622cca00fc099006a01c4037801f032e07dc299814b07422f5c0bc4197892a143415082a30b5e129c2ee80250ad20ef40d285131701007e03783d9006a125434d850d032e1e3427e82af0b02007c21d419780e200d40378099032e052c0ee819707b208142908067049605ec00783e501c9065e15082a3039905e659f897105f2230a037c035041201ba0a5c2a70aca10ec454817880df14cc037803509a20e7c300822880df01bc01a80710132041c3aa86bb01af18c446540cf95c2249a037c14b17361ffc01a8071040a05ec067829f00dd033e24a82c9013201c428682a713fa09fc3bb80d70d8a033a0a5c2c9006a0a84151809900e2143424a89fd094e1ddc01280d7104a0ef40678107898e2a72067c14b0c121caa01ac45f0a6600d4083809900e2033c132832d093209940e481d700162bac023890919e5033e03880cf032e09fc1554197832e033c0388495157605c20cbc071019e125404c8a6b032e077615981dc810f1f840438726832f0f8417f417187ee020c2cf40cf80e200d404c850d0a66125450b80cf03f205c42a68a7304fe28440cb877712c60e841f88b8d102e0494025830d0202045c0bd837f15d50cb613f82a8861b16e437141718132125406781f9142e00d42998a6b032e05c20fcc19516da16420eec1f90a26298a0cbc3a1156105c61d0893b0e8e07e2067c49500e200d4286853307b2033c2a68a7304fe14b454e83e9098a102c36f811702e21f841c6850516c905c646c81dc819f00d424a850d07b2026450b8533127602e414e81710dbe033c3f0838d0832292418640cf8a66125401a83d90a1a026450b80b9053a05c436f893b032e033c186c2b303f31d5434881a58c62318a067c88f127614d43258b63092a29ac1ec852100ce1024269849b126a07e40d280cf121d07e62588766832f24ec29a864d0132065c0ca800f00ba0184072886d124e07e4159c48d12761d543508c6283f31d5434886310c5105c60388099092a29ac01a81cd0ab614341ec822308160d5c4368ab107f20174092810102e2264c3f0417182e20dfc08b41cd892a17442d7828f004900d601a80710a66006413f8140806b02641a78034815f3334037cc91049500d624a8533006a01c41d1809905261ecc0cb80af00de2a7446c8a8f009a00345408228815f02641498a6b00df02c403740358a660acc24a80af013210ec20d803504ca073201ac099015e10ec20d8197016200d4004804d03f100d60578071013210ec282841b006a29cc13f817b12f900d6058843b0832106c5358035002902be29980af0567099c0c140af892a1ffc04c80af04ca146c0e040af91b202bc3ff8099032e07e61498533073e01ba0a5c345117a1fc206bc51318b21934303891a80df1d1c3478a2912522864511806f03f1026604c807106760fbc06c814b05a601c416a8ce50a9e0d9420a83d5082e1244286882501ae0a7c42a84c708ee2434186824b024a2ea206bc53301b2052c169807105aa33941b283d501ae062c4dc8417140e14b404c83a1135e02b4044800f0cae01740c982918e8e1b720a5c07106ee01c404c833b0a660a440a540998566036403880990922153c2868a61153626e420b83d7065a131c51d43d7865a131c268847707ca0d24426432d903a0bfe55d82ab04f608f6031823b86b201f204cc0710676036415984910a1a153c1ec885501322dec269849b14ca1c3a04cc071082e0acc2a780d905aa0b4c67284910a1a0f6414e885514c22a6c4dc822306ca281c11d823d05fe003c4688171111e0ee404c417181a2172c00f8ab3155a05c455f42ff80e2105c15980d905aa0b4c6728a0704760d942a7845f127614d432985fd092214341ec885514c22a6c16488ad0d5e0bfc23984d306a60cb45ab8ad0865b24ec29a864d0c060b241eb832d0dde00ec34643d78592151c33d86050db90ace03882b306ef105c06c854f0a1a040c0168987154a2324117823705790ace24880710676153c2868a610297036416481230a76052c32686071725072e248850d082e27f42be82b111a1041e13389c280e3) (ReplayFast.packedGroup 6 0x153424a850d057e31d400882b9058e10ec23283490ada21b41dc83b107da24b40de8b8b029a29cc4508cc0829b178c54a80cb0266096c3bd89750ce223544898227029907c60f8844f022d136645281310e25135e019802d075913561ee8659194e171c1b48904861b122418644cf9212106a260c05900ae0a2225ec52d07f1051e640814689772e343de44b191da0c42255c05900ae0a2464d44a980b220f2246c90b01e20be4034448193ca245417b89e288e7279448a82f913d111be517892305ee28b2236c3a10d6e2b2a226c217175907162fa8c790389048e3a18413024500ee174803b13dd030639f84b90181112e0fe82f1112a168210cc21901b103c60788a9301e222ec5014447893222bc0bd88a900b2209a20dc4990836058421d44298a0624741b34427861623e21fbc52d0a9a143421783f6883b1f9c17283f882471ca40918742829f1254454814f02f510562948a9e876b143429684ad08ae26dc30c828711be0d241da83f08823147460c8ab9161510364488572868f0d942a8850f18523132161c3470585050e0a1824c855f0d941ea8491082e281c15789bd19c90fde16a837905a621aa1f9c0a70e410f5e245855484f314a428582790495093e0078215049d0f464768b82812f025c5c343ab94220fc21d1c3cd10f50dfe16685ff081d0dde1668860821b0d5408643758a5a08fa1a7c05d00be130219ec3090491065e0cb88fa8613004c59141838a660c24104818305fd0c26212820684e31dc43a5420782ce02820a5c15d0e9904ae0ab88be80d70bfc00d895d00360bfc03586a5013e0bb207cc503029501ae00d82ff00d602842a986b110621eaa035c01b05fe1214103806b0f6e2dbc13787ba80d70d3c00d82ff0d4a19ac13882730a2614dc325860d0c9a175c2d58a6505fe006c2a983090256027c4d88b7101f2088419e806a869f0bfc050801b0f15081e00d82ff069e081c3ba434f80360bfc352402980520eb21a2c517083909be1f484ad04dd0cb60538221084e0dd2137ca7304dd0bfe17f83d10cf50c8e21484d709aa22c218fc54b0c3d0c36246876286131eb435242ff891218b4166894485db27d426a84e1118d0ace1c4859314960e1a157c36512210a960a884f2853f15344ea426f892e0c22122cad3114d08161a485f883f312ac4e041ed8a9e07b20eec27f12f9010e1348042839b147433a41cb859a29b20cbc2f711e5057e54e827f098e0502050c15f0142065c0e1c27f1549065e29980fb02bf057c0cac7710db905e610986f0826f097c155412386c60eaa050c70f014205e4091801b032a122409b41958d4a21c43d54137923e238a091c15f0142082424b8c590c9e193413284890246143c09b85d103162ffc208878f0f420c1c34041238912048c471418384be269a0bcc20913da050209bc54f09262a6a050c15f01421dc437740a182be04dc00d81790b660284372417982f2099c1ec85b30a1e3164326862b19620c5c37541798b66122455a8676826f006c09b415f80361c1a09cc53308cd04de3a9854718b2193409b85b30dc20f3431441378e360f345bc40a187922de204cc2670549021e16682ec80eb23840ae868e80e32494476406f82ba1ba201ac2670fd9007e09f81a2803b09a44e4401b88be04dc0388035010e006c00f853300de153441787b304d2066c24a852d0446109453783a304c625c45778b03003a0edc09c8b1502be16dc2dd406f892a006c0378075013210ea03ac13700e200d40378a73032a14cc00f826305aa0b4c01a8087003601c4296854d0a1a33941d08cd7085e003c0aa8b35049e091431d406f826e021c03a8533006a1254038852d0036007c28687ed014210ec03787ce80eb14ec03a848516a102860438b1f059214ec32681370c620284380413780e200d400d80d9082e1244296854d0a1a29cc4db84ad08ee22d44c88a830079021e00d803500e214cc00f81370306021c16982d50a5a29cc2a683e90a1a273c6728379039504de038803507d2006c2998a73073e273a03ac64d0c0e1ddc3af848d0c9e19343ed8628806b0cac00dc179032e006c00f853300ea04dc1d0803481830ba44f7407580e2007c00d80c1092a143429983e31342021c135826305a60b541f383e914e61254031859b19ca07340ea836900ea093a0bcc53b0caa189c0cb801f02f2030400d8481032e01c400f850d0a662684043826307c60b4c16a8481051e070c1bc81cd8a5a15342868ce5039710bc28441c3968a0c8c18d89eb12122d1a0cbc071018214b42a6801b0a1a036420b82d505a633942848a0706ce070c0c8823e805300a45c241378a7604dc29986d10a02232c131889682f3121428084030e5d03060bc80c119be1d5454b868c810f098c0434179818205e4471893b0a6a194c31a83d112761aa458586a682f3121438540f38742218a037c11d04c601ba060c01f0a6603041318178818324ec29a864b16c61c3c00d80f3032e036416a8533003e098c248854f0ba20f64038841705a6063c0c888af03520d9c00a881d01822dec269849b12690306604824b023a030403183bb0d5a07520cbc9fb152103ce4dc801b01b2007c1358c7d032e03cc5b4826f1029065e00f801b0a9e124413585d1127614d432a86270c92124452e417987422b0a079c4910b5d02ae050864d0a6a))) (q (ReplayFast.packedGroup 6 0x6c21b801f09a6101c2b68357031e269422f8465089e102443e82ab0356017409288a104be29341c385a3020106ae24a8cab09a5063e2a6887d0049050e00f849b092a075423284d306ae000422f8407134a050c2e287c702930fa409a879303ea0a6a0a1c4950936134c22f800108ca0d4c00f87c707d20a6c0a182810af60b242f441438f8608943d3400189361254269840708120d5c22f846503aa007c2b6850d0292096c09987bf02861a8c1f481fd053600042728441163a2b1459d87cb052a2cac44081759622053623587428003117c0f78b5d02fa002c007889f01da00020a1c46508be007c0a481330285052624d849508ca134c203835708be007c2868135003205241fc805d024e0494270814d155622840bd84cf037d05360d6801b0287050c3df414989361254269813506ae05d424d849503aa119426981350032101c1ab850d079e09ac27041438e8610443a2413587d229cc14d40f18aa2129c0f940d184c60c82047c01f0f86104434e88008047106421d401f803e023c0118c2908ca00bc004839f19220402011c08f026a008c2d8408f8046007c232813508be105c40e82f1092a006c21d802d05aa023c45b8019073e0302047c01f082e125421d802d0062119409a845f0036002c0118009103a0bc42628b7b1522023c1f18018811f1a2c0478af301c9023e2c58068804704d400f8163082e125421d802d037e063c00d8465039225d4006891d0f8a14342a782e10012117c40e82f108e208f41f28b7b0919007e232801f135a007c232813508be105c40e82f10a1a0c5c204808f004609940684023826a117c20b84950286119445b801909a626e403e85ed00460f94078880c811f023c232813508be006c3df8417092a10ec00f8409103a0bc40da814907060ba451380d312d50526232839e811f119409a845f0036105c24a843b003e102445b8019103a0bc42a7839f111e0b4c42989a5137201f4047848d0d15034621b814c803f119409a801f0816131430c8149013200640684149824e06aa068c13508be007c20584c515220d642868317113e119420b881d05e2125406883e500c6191c0a48437003603020a4c417190a10ea068c4c50c322a442868317082e12545bd8311087606b45af401f826a12541e98149003e1864158841708ca04d422f881d05e2098c4c2401f87a60f6c2b38465026a117c20b881d05e212542568b67086e007c1fc812500360724068414987a6159c2328135082e207445c82a9029206ac25683f88357105c40e849515220754440414984fa097a09ac1350412131c0a48779152105261fa820916be105c2a784950a1a117c263890d029223241ec878d01e20d241f28ba8826b0fd44078417092a153c09a846508be131c54881ab0292006c21d87bf05720b641ec85d103520b94507859107060ee408284b88293131c54882bf190904d600583f50a1a0524263857d152206a409a899f07ce16420a4c417092a10ec15f857c826b117c232800900160fd420b8495108a143409a82d5029e131c2be8a910352267c2c8805f038a33040a44591882e125418885a916be0afc21d458b85d21efa2c2c6db02ba1be22b9c7df0e7515c629d89590ca912e638a84b90d160ba44e2455593be25ca2a9c3db00d5023e090808f00461862181c303158115161a885790fed14c651a83ee81d30ee4074452187b20b5a28ec3a516e9023605880ad011a0e1a272caaf12aa13940698c931435146e292882d0af514665ea825306dd144e2a08b268107049404144fb91022adc4c441f383e60092279c269062d138618b87e50ad1136e1e68bf888e70f6c13381030056207a227caf708cd103602f82e106b50f3e1a18c0e878f088c05f8541072a0d2c62e898115aa034c51f439597ae0bbc0fe8011018e22221a5c54114fd0cb60058858858f2b544a482f915b50a8e1d283ee851b310439c420f878e029456b83fe830f0f3c196414d84c60bd2078c49516be2e0c188841700c2016c02f857311222d7c188805b1706036400d814916e6053420b849500be15cc1a580610132119400c89b90a9e143414681930f66061c269820f10aa0e1407841878ba20ac4151826a829b016c20b849500be15cc0308193001e31b20a4c495029a10c40a48bd517060c44030805b030d0526232825f029a10dc04c845f108e052458c8226857f131c0d38a90844f2ca459582f712cd061e02f840c829b0264232801908be211c24a801b051e03642d48b7500b60d2c0d1814d0206096c18180cb16560be44b3414d892a0a3c06c809908ca00642d4805b03462dd400d845f108e097c25c847281e31a2c43a80f081d303a400880ea81d303a4188400196422cbc58a89eb159600045534099829a26dc04c843708ae14941a4852d0bc6211c2868893116e061c12d822709522a9444842278a9a101c1f1863317aa2b620c3c8b708ae14942968187081226120c3c81707e203cc1cc80c9819231c204cc14d082e115c29289b70bc614b41a48847092a10ec00d85a907720fb41f180991752134412d83a11441032e5808b3d113a2d2204cc2c908ae14942f1852d16ba144445b835309520d6c03c80cb0132096a065c73f0dfa0ba45ab86cf0c260e5204cc099154a064c00787ff0196061c1c180d0830f1cfc0c3868a81a312e4068414d8bc6) (q (ReplayFast.packedGroup 6 0x8b207acbbb023e001c62e80cf065a0c2c31e803b014a02fc52d809b00de24cc01b843d0a46294409688a507b2084c460815901ea012e025800714a2220c09482eb06960b9c24f890103b6299c1508a78814b2eec067811f000e3174196830b0c7a00ec2c289568077026c23082ef0bee029436d803b0df5029605f80a515da26ca003c0cf177619e405f800701363174196813d0c7a296c3428461014a1a1a09ec0cf177619e4003809b0146027434040a3819e0c2c08f850b07aa0d944fb8a54813b0d8c30740078096033c5dd86790426047c32c868102f2028c04e80070d062c4c0804007817e148c5d381e30286185c15a858d045608b40ed813d000e2fcc0b9843d087e0f1a0bcc679017e21a44fc401f9776031c00f8a00819f033c08f83dd10162bda08fc701177605e426d40cf847a0b5c11d8bbb03be21dc067406f814a01bc39a40cf905e142c08f804b1776033a11ec23b1776077c43b82670a1629f422283dd11fa218c18b84f90a0e0f442c7831883bf031c59b800903bd08ee5dd80bf0de1087e0b389f9143202fc2c2401f818e007c0048916835f0bbc5eb88f881df2a044328c24819f14fc09140c988ca0b5a052c0bf05d20e5453f8c5d147d012e0258527130a07f444d404b8a4e2f5c02582e9167d012e232854309f2012c06480ef014a149c5be8bbb019e066c0b381af0f0a20142b98213091622ac2ec41af87ae1cd2077c3bd070e2c7a067c527130e1ba2064c527130e1ba423282c9014a149c5dd86fb0e6a084c0ae821e8097150c27c804b07b2199c23282b28097261c33380b108ca02945dd82d70192033c077804b09a2102c1e9856d035d03be247854308ca13dc5dd80cf09a2131c20584770ace0c14093834913a5033e155866d019d032602b80c8814b150c04d84f9177602941c584650475029605280ef0d3d029611e80a50a86026c27c8b7d0cfe13bc32c83ee847b02942a1809b09f22eec653896913e508ee5738a0c83eb00040b341e38c3a050c1d481e281b7169c031857b03ca134a067c2d7088a24da046c08d071d02a6539888a809f013c1e18702809f0e5c1ec836503ea109415981f5084a033c05483970d660f6443183e301b6013c12c828b16322cba027c71119d6013a06dc3e507b2213c28788e7062d02a6359884f01520e5c1ec83650b2614a45128ce5187a1e7a067c84f06ca0f941cb886307b2143c06788eb11ce036c20541f580021c1a086c2cb021907ce1f189d683df0f0442f41e38a9613a20eac41705b5071613488348357123c17941a3886e068c081418f850e166a0c0c559129d05d6286897a829f28cc2a08a44829b086c2738bc0829315044b0414396b62e9a09fca390c99048e5728c32823f099c26a40f1879a2c145b5840e803f19b4154400180020f8c00f846508be1efc174801f08ca1d140788465003e050a078c45f003e11943df851f0826127422186350ce6306200cc4650031007e00083e306560004078801f08be0f8c242893b0a92048c62c88e3023e192a091c6c518c5047e35f8b630add007e0008365003e047c0c0894c823f10dc00d40f180020f8c00080f106ca006c0ab845f086e24ec3e0894c81e3007c00d815718ce271a047c6d5060e1b2a000c01f092a0004078846508be1804047812707d20d3c55281230812134c08f813f0f7d048e04783e9003e117c1a781250002262a047c1490942117c24a8123023e119404787be8293117c23280f1003e12541f3859b0292134c2ba85790e660534131824f19a202ba0a6c1330e521e0c3a1858b0721052607884650a9a117c3008001003e14342038135098a18cc099825b0b162d020a1c01f0f8504fe17482631681048e25085c109a503c623280f108be1efc000801f024503c609f845f028603c412e81488287117c09f83bd003e00040998a650286177449d876b18c5050e00d813f07b62fc420383e707d229cc031807d03d2047a09fc01f0ada14cc0a68019027e012c0f98825028609aa0a6c01f028604cc22f801b0a6612541f383e9026a29cc03188a1029a20dc08f84d2829b094c660414388be006c00f84950a1a1714078854d07ce0fa412e8a6117e208ec2d3879300c62a740fa40f188be14cc00f813f0032012c078814303560d3c2504149803e12542b3840705521514269400183de126c000811f08ca12540e2845f0f7e007c2b6860102920f9c1f4859b029a102c0ba844109ca22a443c81e307ee053a0bac01f1676257c0ba414d88be18043df83db07b21a6c0ea84e508822cf459d831d13c9052624d845f0c0207bc000811f031e052423287bf003e15b4174841d029a101459f414d904a06a4588814d167507be0a4885283ab078c0a741c589a200020a4c465003e126c000811f04ba05220c7c01f0a9a11940a4c45f0f8d047e00f856d0036047c32d81f2823f007c00d8533092a143408f81b304120b840b0856916ee04cc22f8437088e05240938a3c829310142cd834d0451047e00d865b003e14340a482e502661f9c25e845f09a210dc1298bd505de0fe42bd811f04521014412826b020a09241bd836e8293117c0a1c01b17aa0bbc00f856d09a210dc0a184050451050e00d843709a2143424a865b10aa0c82000c49b003e15b424a84d303aa117c1ab84070002063c4d28143003617140a481ab892a) (ReplayFast.packedGroup 6 0xbd2026c46508be006c00987e104b613dc28284fd01b21434199804c818f117c232801b00261f8420c825b09ee141427e80d90a1a079c1e882ef009902b6009846508360364000849901aa037426880c7015a007414740ad8932000420d80d901aa037426887e10832006c2328013018e096c147831307d602b206ec1bf028a134a06ac4c70b9102b635b80d4808f14ec32685d7127d004e00084990a1a099410480fb026e0374232845f0032040c2698047002604a427083df03460e8421380ef0159004e24c82090206134c232800101c202b422f80fb0932082408184d319ce105c0008019026e1434132831707be247400984290a9e03741698ce50a122a9411b8986808f1264104810309a603ec00c826500b612bc41383010016011c07a410381f600641048265000212642628103083612a40a8805b0c42209c30c819882a3261c26280dd026e08241328001093214341ad8aa500f2301c11b822f180a12c430c414589520662081c0fb003210dc4848102826f261c00e8aa50316000409b8257046a02c44e5413788ca097a092c1cf17d103ee06680dd88ca03ea051c983014503360e180c281971fcc3d086c28187119406e8a730a5a028c24a854d0a1a117c0618125022a032c21888a104a62f5428481dd06de016c066412588be180406584370a5a2d9c4c2822f0af5045653980631072284417240c388be18041438005098a030c21b82288187000400d80c281bb0004051839c819b125400080cd06b60fb406d40cd81460004232839900ae032c1298887018a098c31d40cb81460004232845f0036030658f872110ea162c17e402385a6008a051c0a308ca023c00684950002117c22580c101960d1c25d80ad09a5032e24a800d01821194000801b0876140c3ee826308d9030604c846508be045400080c08187162c43a8b548183006c3df801b05921d0c376873107922d642a485fb0e9d028e232808f001a026424a8001098e2f8417287e70af60fc40f283d506ca16bc1dd826b11ce0a243ee83f7194d023e24a852b001a112c04c852d02661494000876904b61cc42c588dd0bd5013606e858b1675003600682d5013200042a6850d08be11942178115009a023c27c850706ca0de408d8371150e05fc1d581250201023e232800d085e013416982d50a9a143404785670702028c296886a8147097c587863a811f000423281e1009b003422f8465022a006c5eb8495053e0b5402683830181003624a829f013200341ea83650c82291c5af8a48801b0034262800d096a028c1418ba904fe1194047825f1171023e051800d096a000404c849508ca0e9c2a6850d053e258c496829d01860f143938bf10326023a061c0a3092a0034141829f0cbe07a2051c00d0002046c25a80c307e2049422f80a30196119421884c70552159c0ec8495053e030c2a6850d11d20332065c4950876141423284c704aa04da061c00d08be149444a8001015b0e845b3400d8002125406587e108ca003422f8bd505de051427c829f04a602b40614145823615ec1418b8d02a220e2065c00d08ca000408d845f014612542a6850d0a06141427b8145066615ec1418b8d10720f3c00d82a110ea032a0a2c54d1899003604c800d09ee27442bd82830002046c24a829f171a20e41e782a10b120c82006c00d092a000422f82ef028a054425d84d283271ddc06b415189a20a8417a41458002125447484650af613e4061c3a1071502660008417136e051404c87e1190a2244614811a8133064c19d8495028a276c4db854d0a1a0b5404c8ba3001e0544061822d056215dc512422d85421e341c28326832700041da89b713b602640f5882c828b276c4db841703261f840a28ba30131064e0008465136e117c08a8193116e1ecc2be419389521ffc0c94177803605dc318422b84e21e5a10fc3510af20612109caa315420bdc49c41e387ce13ea0efc2e915e1076e5d884c7000e150415541b5836a150416341c98a820bd20d7c96d190206620d0c541000d067e003888a83230e5c0034179800e204a0a4c14912c905ce2bf819f03422b8a05fc6fb0e8202fc22e84e70725056e2488619076215a20acc3eb07da2ea2052c26301621adc05241438162143c066413d867e1852098c63f000d009e098802703060d143c340278e0a122417f83dd0262060c3b88533004e1db43a4826904c21b3443341318e0a0f240988830825b2c7c244832305a21c02094c27b13fd047e1418209092e2902047c021011e1b4c1aa8b4281eb323c0e440d585160c0a063c25b0641004e00984930842064406340cf8ac6071c2b18a710759031e23c894b08f9029642e8a08814705ec4508aea813b08cc510406f98d60ab2025c033104500ee452812d0d09007e285854d0a4a0cca003cbbb003e026c003835d0c1e1bc2003c01f0076028c04d80071776012c03786f70dea04b41aa836308021894308846317821bea037c0d5013a1c92025c80b023e00ec06783d9134a0aca00fc03b04ca001c067801f020100ee003811f019e2eec01d804b00de027c10f84610df606bc57f406f9776033c08f80070076012c05f809f13f1012e62580c7140223641c5403b800e047c0678bbb01363174196830b0c7a00ec0528523017e296c0378933087a00dc07a86e70426035446088a502b617541ec85df0096)))) (q (q (ReplayFast.packedGroup 6 0x23c0408457083e07ac02887810a6e19543138127110a22dc1a98b1f008500a601580350051010e1fe8704806b12b4047848f0a7619543138019163e14cc38283fd06a6008c2f084668053020401584ad011e115c143848f14e614ec32a86270c9a181c00c8b1f02a60d240318035005218a41dc84df0e0a08ac1b983fd01360d4c0828077116d00d600c802b0102115c136853b0caa189c58f800d011e0c341fe8353116e07dc14b84890f1500ae01a800f005500d629d86550c4e193430d8019163e00d41f687770e0a0ff40218629063612143f581ef0ff500d6015801914e600d40e283eb0e0a1ddc29d864d0c3603dc021c13f0a7500d60158269092e29cc040854d18020254472859b15320c243f68147006a0dbc0b582490085025624b8269196e20e2015c019163e14ec32680c308aa2a143b88a04805314ec04a864c8033006404080970a7619340148a7307d20f9c00083db0a9a09a40e282e111ca018c015804109e9025e1f383e3001a02642568457091e11ec1f484c109f500a604b8a7307d20f9c000801907b60f8c031813500521d941e6862901560b446504029916e0dd403b85610051025e00083e30c561d6c04b86290a96137446d87d8812f2be42158758812b18a42c1814b0f45006603581f5012a09bc29d864d07c61ae43bb862900d6055c29d864d0bae006204ac3e30102059404c40818102025c1e68bfc810302540008080813300340994097812a00042928721012a0f8c296851109d6003409985390c9a193c2eb80990efa1f64518809713350266296800d0a2214e43268133012a14ac27582ff07b613cc3ad842b03961d7204bc1570eb6154c279806a812b025404c852d004e025c3cb4099812a14441944097812a14b4006808f02650256292852b0181023e00780988103020429287b88103149439085250a5603c43df40698a0e02544928920803b1104272401b8afe05cc0ce89dc801b0074009801d0002007400d8069001a2a245ea8a770eee0f1406b4069803a033400e801b0862007400d8069086a0a7a034c00d003a006c12980690a1a15340a38519119d01a600e8001003a0264288801d011e2c7c006877702ee318a00ec01d05062a94103401d803a081a014c10b0c72043a00ec01d005200341a183f0806b0d442bd401d803a016c2d38c24803b080400e8533006900a600e8267001a081c01483e7040207441544029850609740a0401d827200742f184b3097e14ac006806b03f2081c6008265092e08246128a8d023d00764198138801b0034014801d031601a42ba823900d501a61f18705001a2a740c1802907c630ac0068a9d0306145c29a86550c4e05641fe8353116e134c5028afc803b0f8c58f801d0a2e1c1429a8655154a189c2bc8a42806b099c4e6402984ce14cc0ac89cc803b081c006c50d0036003421a8034801b00341f18533073a0074014801a803b00341f181370132069400e402982ae271a00ecb1f0d1e121c633400d87aa05d4006401983ae0882007c0190052004c007843102c2058c0ab80010a1a0074099853b0a5a19342eb870500d2086c1aa8211077e26343d240698052004c00e81330a7619342eb800f02ae000400c852d086205840b1850d00d2314c4c640698f5e12142c1401d803200a42328069014600743e18a4f0f3a1e9c24283610d2d01a6000801308ca00a46188a4f0e0a1f0c3c886ab090a0d54331404781c2134a014c0290a9e003c00084990a1a00644db89db095a069c31088b706b6056c5c64019808e1194009800f02ae117c00c804d0f7e1e44355866f0c4618942eb861102990136483804780021c12014c45f001e119421b8431000206b427189a3098a00a40798399045100a60078431035a268c24d89b70366207442882690ace0584232816300020c441628011157a09a400880eb0376055c1cc80b5010225d45328046804700140c784d2801f119422f8001003602b4000870506aa003c0268023000a131422f860108ca006c3df800105d20e845aa402388be119400d87bf0026000401186d910061f5433786230c4a1e842fd82191011008e00087050002119422f801b0f7e04342088bb30c4618942fd861116b2336416480d9019603cc3fe400f88ca006c0008c3104da003c01186d900521b4a011c0010026119400d8c3104da003c0348023025e1c12034c7d10faa00a61aa81cc80470004232801b04da003c22f82990bde2d8c01180971005008e2f986270805003e052804d0052003c29689db055e0462007c029085e0134296854d08be1264052802305de000428680c7001e29241c18b35097608bc510400f8ace00a4052804d001e0b541fb8324801f117c232801b0f7e25d41748029085e0134143852d0932029401182ef0002003c10a83f701ca281c25d8069013a0552034c1b100d1031e16a854d0932143449680cf038e0df44514029893202940008465083603643f0850307420e1c1c585670051029600084650036004c052404d88ca004c12d801b08ca117c000804d015b09a44e180c0809b000400d846508be013400986b717ae162c562404d88be119400d801300021f8420c825b018e0374026884705e9013622f87e108321194009825b015a000400d80c701ba035424c804d09a606dc53d85af0d160fcc59840dd90ca1adc48940d59502) (q (ReplayFast.packedGroup 6 0x149430084650a9a01a45be8869064e03dc4cc87bd039101de031800d00de149401a80cc80d30964031c06f10d2003401a806303b60a0c1f84063800e1504029860108ca0d0c17a80458b7a0c9a00fc0b10d3e28b2006c06f0a4a067c03783eb07da018c5d8800d17522212006c06900a601bc2a0801f00c62ec41f68525014a003430083eb08ca00d42a6836507aa0eec055895b134e13043de80db05ea1594079804512ed018e1f6806f014a003429283eb08ca014c2a684b700d20d941ea83bb00c602ac26284c701d603fc03e400d8a4a15340068c7480d300d41cd401f80de1494029854d0196007c07a8864803f032c01a8069092e007c03783eb08ca1ef416b807b095201e42ca80770a360e6c5b340cb80d201bc29280530a9a034406e80ca80d30294037852508ca014c4c1836507aa0fb40558adf00d2281a06ec0f511e9034624b806f184a134c101851a819701bc23282d7039208a200fc0a500de1494232805301a20a941db836b06ca007c00580cb17620b7c26281c916cd032e052806f0a4a00d40b783b7031a04c410f851a814b01bc29283eb0a9a123c256845707da029449e8477020a07ac1d88991098201dc01e40a580de14941f6845707d6140c0528105012e130410580070a8226fa052c06f0a4a0fb422b848f006a15343e980a5116e032c3de8077098102960528884819701bc23281670a4a1f4c4258457091e014c01a854d116e1ef409e84c10196035e00d86e50dd20dfc37340cd8236107a029c46300dd00d61f18011000200d4029806a806b11a41f18703002201ac1e1800106ee00d205dc36901b902d624b8848815304a412f409581c61c0a01ac0350f71024e01a86b6811f00d43df4073806a2172038c0350f2101be01a870c80d700d43e1405986ca1c0a026c3ed00c500d601a804d0e0d01063208702806b04ac020853b0c9e00d2020c19500d609a402c40138026010423981a100e101061ed826708e601c4020819b0526097c104814100de04a419880d70b02044c40885bf00e60492038c3db134e16740dc809480b3125c066404b8892114c02340118022012c02c81c900220e5c0b68b8f07d20f9c1238541064d016600883970191012e2048010808710bc023401182f201641f485250a9a010c04980c501820024008842f05bd010e0388bb116fa01641f482c90096010c1f187030a4a15340808031057603bc42182550a0a085c10a814305c6251c1ed840b06a633ac26485b50e8e02d411286ea80e30a1402c83e908ca0a6c038405996fa001c12c83e914e6118c1f3860104ee08a2025c4390087153402c804b0086101c047404382062ec409380590086119454c80c506120f8c02584070a4a15342cb8a99061202ec017898f06de03ec05440bb82d6037c05d808c8207131402540a990de02a2025c04b00b2040c184816c82071184300404b80b2010c02582288087102402140fb84d20c52021c0fb0c02118402c80fb07ce010a07dc39708ca0b5c0e4405980b20fa41f3859a80b3016429281bf01f60f8c1f481e281f70d6402c8102815302c408040598152158c2b381c107d201641f3810480b302a42b1856707b2070402c83e30a4a15340f980fa820b018c4408c9e815302a41cb846505ae118c3008409039102a61f383e9081601e403180070a4a02a2081c3e30a4a0fa41f381bf00fa13ea040c081186501c6290840a801b003403840fb801a06ba07bc00d084503d6006858681e7003409140ef801a07c2075c00d09850396006840c81c300341a040df801a051a06ec00d0899036600680de81af003431940d5801a0cf2068c00d16c1033e006823e819b00343f640cb801a0a72063c00d13b1030600689428177003417040b5801a07b2056c00d048102ae0068244814f003412140a5801a1e32051c00d062d0286006887e813b003405d4099801a045a04bc00d11bd00f6006803c811700340454095801a1142047c00d0379021e006858e8103003415e4077801a2e2a028c00d0ad1011e0068508806b26a4381402b85de2f5c160400d806a0144006802b056e23ca015c02b0aba29642048046801b0144006802b0aba011a006c50f0a1a142c3b7800d00a201dc1a6855f09e2203c204853080a31434285850f05ae065c02882fb05ee1dbc47b8409163e16b404340518a1a143c16b81970a160144204839880ef143428782d7088a23ca028c8ef11e20be4410404386120baa015c02b006b142c287839f105500ae2688035101e1434285850f11ca059c01582d710760a3405080d0806b143428784d1006a0b5c50e403589a2143428782f9125d00ae286850f005600d416e844511e100d6286850f126100ae285850f05f20bec015839f11f500ae285850f125500a62a0859c804f15045744019800e15042b284cc801b006458f853b0c9a175c303802b001a009c053818705d9009e0138029006a15243444035803200ac29d864d163e182a006c02b005214ec326802700322c7c00685f10d8100ae014802b0132003c061400d801a00643ca85710f0d00a6021802700320034040808f006a00a43ca87870d7a1fa4097851508b21692014c035011e00a2021c45f005600d600c812c805714ec32a86270052003400c80270f2a1e1c33786bc805300640138b1f117a029c3524027801a006401480270132) (ReplayFast.packedGroup 6 0x1ba045c34b00dd02160008b1880fb1054037407984f201ba03ac81b00dd01ce000871280e30004172405b800217d2024c001177d0106000826a807714fc037402d8a5201ba015c54100dd00a62a1806e80430e5c037401f80021bfa00ec14f00dd006e000828a8033015402c804900ed004e564896f01a628ac6498a32801f0154015400784b2000603780070a8201bc0078007002600041cd4013801e007405880530026248c519801917ae07f444c401380de1344155826d0036118c1a9801d001e07f401080010162004c00f4021801e2c7c01081cd0e090086002870e803b01bc232800f05ae118c13382a7055a07941068601079e0bd200dc06f001e032200cc92305f228ba007c06f000e1504007801900362364037801b000e003c1c082650b3a20a40dc82ac8037006c0378007001e0e0419b826508ca125c104801d0169006e037800f000e00841a9837900320644002846502ce14f426882ab04da025c00d8b3900b500860378463001e2f5c003838300321194010400f80de003c02081910059003e002806f000e118c00c830b05de0cb42a082f5001e31740be806f000e150427284630032064423284d1098a261c0b382ab04da295c05f85cd0076110403d400f80de001c2a0846300320c2c17782f50322132c2688abb001d006603783dd04ce001c00c80291051006600c806e80db022c059406797ae07f459482fb1659018e5a68b4f05ee25e202dc6ef039a1b9202bc0c900dd01561ec802d006900be232806e805b0014151401180aa156c017806f07b200441cb846308ca0acc32e8ae709f2141c02c83670142067c0168c911282009c526402f80de15941ec8397071e0234437842704520cb46498335005e13e4281805900e2118c0cf84c509a2250423b81bf1846293202ac06f08ca01bc1cb83d916a613fc159404d8bce20ba022c05d1779009e093803e802b009c032804d002900860b38045023a00843428180809330cc1c3403f910601a2013c05500c60192011c05f00b60b0a009c92305ee28ba000c023002601e40008073000e01d40b388e100e60b5c16680268027026c1ed82670212004c03e8085010e0f6c133809b00da042403e82ad028204840478049007e17b45d7806700ae02a2024c267013601b4009807d055a0504024800517ba095c037408f81360f6c133810900da004c090800500120254024805b00d10216090800117a22fac0ff81690aad01f61ed8267021204845d48057041a004c03680490012019a03cc19100dd01de02c8035071101c619f899c80d70d0c0424069874a0fe2033c3a501d901961dd870280c70c3c381405787c21c0a02ac36b0e0501361b68702806b0f543814023826201ba00ec00b09ad005e232865c801f00140b8400d80ae0392002c0350e0a0034007806f08ca001438383c90dba10ac1ff400580de119400280530a9a125c134881b1306297c1de87970f320c7c381400f806a00341078704801b003c038800502be0032007c00d13ce1bfa002c00d001e014c061800513ce119a002c01d0a9a0014075800f04d5001600b870b0a9a00d4029852d001e030c00b8005153a01343b2826d0046152435886510f9a152435888cc804715242a6803500a614b400780c3002e001454e804d0eca09b40118bc6809b2c7c1e280bb00d1008e4528713118a1a1200ec563002e003c061852d00a600d4300801d02ce119c2a0816f00460014143804d0b120b5c0e484d101ad01362b1803507aa2e3408a4023801e007402980c308ce180401a84c507360e040e4401d80a6180400780c3006a008c2628167003a0b1a011c3bd0ac6005c00780c314e600d454e802307aa12ec5c68c4680470134011870a809b02c435888e11425008e2a48483059e1e1c64b8794803b00ec4a84017801e29cc296848f095a0cec0a9826b01460ec4067400f80a6153424b806b001a0074028802303fa125c03584ad01f201ac006807700c602dc24b854d003a01440268023006a115c25d8a73079e01e426884ad12fe003c0cd8a47186a11d4045804700aa08bc00b821311ae244c24089bb03a609d2031c4970a9a01ac03b8457001a12b403184771322011c056822f064d018e24b854d003a0144026806b001a008c01a8077097629cc02985030a0a11d445683bb0012019c0ea80d9006a09444e5854102010136035800d092e153400e8051004600d403b8457097629cc1e7807909a212b40078053127a06fc425847f0a0622842cb80e901ce0e34032807d08cd008e2568497116e008c0d4834910950076035800d00ee0ecc2b38a7308ae12b4007849700a6153400e83eb0b5e018c02683af004601e40fe82d7012222842338a9901aa019403ec6a705ae01f42a08235020101f62aa891301a611ba00ec06b001a0cec539807708ae049c256849700a600d45c683f110720d34486807d011e024c1318acd003a2b1203ec06b00ee00345398457024e00d45c683f1069a0cec1e7867d036901de296800c80d70034007806b00a6119a035c06b006a014c00781c30c021c1403b86b100fa1ed203bc549038600d42418077079619ea035c1c300a600d4300850100d61cf403ec2e900f72b142a08ad480ef1c1464b86fe80d30f541b28205115901361f58a730099018e1f583ed0b35003601a806f001a018c255807700a6))) (q (ReplayFast.packedGroup 5 0x241a18068801300ac017816709a21314029805d024e2934567817b0016005c330801b00c6255c0398573052a2b743a380090ea1000e003800f0bce00d402c802b00ee004c032800301fa021a009c03500b200ac2c983870bce00b415c8ce500860062007c001002a1c12000c02b07f6287c01080070026017c02a880b005a0fec02c8077070e026c04a85e5056e003c00e834900ca007c0018039009a00044ab401390160fec1518055005a0fec02c8077070e164c0c280450a62324c15c8ce504aa004c023402187f60a8a00fc08901fa11c200ac3d90042102a004c009005e059c027802b087a1b740d5870702ba077a004c49b009e124c4bf819b007600ac019849d0946129421e856b05d2008c028803700621414004806100be05ec583813b162e016c00f8255169e179408e80c504e628fc554807f1906027c42d4009893610f425284a30066013c174802b0926008c0288037006225fc0cd849d0012134c4868b07027600a458b4009805615ac268804b03f62f9c2e78111017a30dc0248189023a03140418069162e00242038475002900c6249802312fe066c2a7803b005615ac23c824d160e007c02b802909a2012c5f38111017a09cc02d80c114e900a6017802909a600c42cd8af102222fbc51b405789260d2423b402385e20ce4011405185d22602027c49d0a8e00bc39b83a30c3e1c7c1e4804f0e5d00ce1118006806300cc57a401b8062006a009c0130035012e046801a8093022c00d40478132006a015c02b003500ee0168006807310cc0284007800e006a014c01b005608a200dc005005200e401d801b009100ee029859d05e20bbc19c803b014e011a024c40905e9006e01c801b00fa015a01dc0530b3a00ec1784047803600b402f808f008d00e60298038808f0304125403b803601840478078807300a41cd801b005a0a8c02285e700b2036402480ae803721a4029803b000a006c0428039044d00ee017800500520b5c1c1801b010a116a01cc06712cd00a6014886918e100a6016802880632c9404882f70119007604982f900dd004e118804a801f014c00e80970026003c1144013803a004c01d85d3005e00c428280808063004c01d807b012e00742e9806d005e001402a852f012a001c01882c9008e050c108821506be01d446880c7007201c42984039920601ec10e85db0c5e1b743a3842d00720cbc39640978056004a03dc0130056007402980130ba613b401d806d00f608a2036cb97085e01b204ac4370139003e007807b971e0bba037c07b00dd005e00b806e81272854037400180021362048c14900dd023e0008106811b144c037404f809e) (q (ReplayFast.packedGroup 2 0x1540048387056e001c00580110e09002e28e8055001600fc035400b80aa003440b80270049001e015805500120e1c00780030a3a001c01684d119d6199405c834300d2017401e82908013001c016800f09fe141c070805500060024043804100220a8a004c007005a003c27f850701c20da4001882f1922) (ReplayFast.packedGroup 0 0xa61c24000802f0e0d00060788701000a000c00780010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21946 : (runProg 6 (evenMask 217) (s21946,get4 s21946 0) p21946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h111 h116 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u12 := (R (R (R (R (R Z4754 u20 20) u29 29) u76 76) u84 84) u93 93)
  have u36 := (R (R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93) u100 100)
  have u43 := (R (R (R (R (R Z5106 u20 20) u29 29) u84 84) u93 93) u107 107)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1210,Z7062,Z1210,Z1210⟩,(R (R (R Z2479 u44 44) u47 47) u64 64),Z3670⟩,⟨⟨(R u1 Z392 1),Z6252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,Z7278,Z1588,Z1588⟩,Z2772,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z695,Z6672,Z695,Z695⟩,⟨(R u38 Z1873 38),(R Z7592 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u121 Z2960 121),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z969 u67 67),(R (R Z6865 u44 44) u68 68),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2173,Z3321,Z5494⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5998 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7112,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2551 121),Z3756⟩,⟨⟨(R u12 Z453 12),(R Z6328 u80 80),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1637,(R Z7354 u28 28),Z1637,Z1637⟩,Z2839,(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z6733 u68 68) u80 80),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u38 Z1931 38),(R (R Z7693 u28 28) u44 44),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z3033 57),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z1082,Z6895,Z1082,Z1082⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3390,(R (R Z5559 u29 29) u93 93)⟩⟩,⟨⟨⟨Z287,Z6072,Z287,Z287⟩,⟨Z1379,Z7158,Z1379,Z1379⟩,Z2632,Z3830⟩,⟨⟨Z531,(R Z6436 u44 44),Z531,Z531⟩,⟨(R u65 Z1700 65),(R (R Z7444 u28 28) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2877,Z5017⟩,⟨⟨(R u1 Z830 1),(R Z6774 u68 68),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2010 71),(R Z7753 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z3117 116),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨Z1124,(R (R Z6936 u28 28) u80 80),Z1124,Z1124⟩,(R u62 Z2354 62),Z3505,(R (R Z5580 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6184,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7227,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2694 116),Z3875⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z6548 u28 28),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z7508 u44 44),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u57 Z2944 57),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z897,(R (R Z6829 u28 28) u68 68),Z897,Z897⟩,(R u57 Z2089 57),(R u126 Z3206 126),Z5288⟩,⟨⟨(R u71 Z1158 71),(R Z6992 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u111 Z2429 111),Z3575,Z5768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5871,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1223 120),(R (R Z7072 u28 28) u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u111 Z2485 111),Z3713⟩,⟨⟨(R u65 Z418 65),Z6272,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),(R Z7289 u44 44),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R Z701 u80 80),(R Z6713 u68 68),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1885,(R Z7633 u28 28),Z1885,Z1885⟩,(R u121 Z2964 121),(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1047 u5 5) u29 29),(R (R Z6874 u44 44) u68 68),(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,Z2185,Z3333,(R (R Z5513 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6012 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R Z7124 u44 44),Z1359,Z1359⟩,(R (R Z2581 u52 52) u58 58),Z3763⟩,⟨⟨Z473,Z6352,Z473,Z473⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7379 u44 44),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2851,(R (R Z4975 u29 29) u93 93)⟩,⟨⟨(R u12 Z759 12),(R (R Z6744 u44 44) u68 68),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u38 Z1940 38),(R Z7733 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u121 Z3048 121),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z1104,Z6903,Z1104,Z1104⟩,Z2313,Z3447,(R (R Z5565 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6104,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1387,Z7182,Z1387,Z1387⟩,(R u116 Z2643 116),Z3854⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6468,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1712,(R (R Z7448 u28 28) u80 80),Z1712,Z1712⟩,(R u120 Z2914 120),Z5032⟩,⟨⟨(R u65 Z847 65),(R (R (R Z6789 u44 44) u68 68) u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z7762 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨Z1128,(R Z6941 u80 80),Z1128,Z1128⟩,(R u62 (R u38 Z2362 38) 62),Z3522,Z5613⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6196 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1546 126),(R Z7248 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2719,Z3879⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6576,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z7523 u28 28),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z6840 u28 28) u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2119 121),(R (R u126 Z3210 126) u128 128),Z5308⟩,⟨⟨(R u71 Z1167 71),(R Z6996 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u111 Z2437 111),Z3610,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5968 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z7077 u80 80),Z1235,Z1235⟩,(R u57 Z2512 57),Z3719⟩,⟨⟨(R u65 Z427 65),(R Z6300 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u93 93),(R Z7301 u80 80),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u126 Z2803 126),Z4929⟩,⟨⟨Z705,(R Z6719 u68 68),Z705,Z705⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7645 u28 28),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z3018,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z1056,(R Z6886 u80 80),Z1056,Z1056⟩,(R (R (R u43 Z2210 43) u44 44) u47 47),Z3373,(R (R Z5519 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z7131 u28 28),Z1369,Z1369⟩,(R u116 Z2590 116),Z3782⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6380,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z7417 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2855 120),Z4985⟩,⟨⟨(R u12 Z777 12),(R Z6759 u68 68),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1977,(R Z7741 u28 28),Z1977,Z1977⟩,(R Z3069 u107 107),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z1110,Z6911,Z1110,Z1110⟩,(R u111 Z2323 111),Z3471,(R (R Z5570 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6124,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,(R (R Z7198 u44 44) u80 80),Z1391,Z1391⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R u12 Z551 12),Z6500,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u38 Z1729 38),(R (R Z7457 u44 44) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u120 (R u116 Z2923 116) 120),Z5038⟩,⟨⟨(R u65 Z854 65),(R (R Z6802 u44 44) u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z7799 u44 44),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z6955 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u38 Z2368 38) 62),Z3548,Z5636⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1562,(R (R Z7253 u28 28) u44 44),Z1562,Z1562⟩,Z2758,Z3883⟩,⟨⟨Z653,Z6610,Z653,Z653⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7548 u44 44),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u121 Z2952 121),(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R (R Z6844 u28 28) u44 44) u68 68),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R (R Z2157 u44 44) u58 58),(R Z3233 u64 64),(R (R Z5423 u29 29) u93 93)⟩,⟨⟨(R u71 Z1174 71),(R Z7043 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u111 (R Z2449 u107 107) 111),Z3616,Z5782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5984 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7091 u44 44),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u121 Z2541 121),Z3733⟩,⟨⟨Z436,(R Z6316 u80 80),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7326,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2816 126),Z4961⟩,⟨⟨(R u7 Z716 7),(R Z6726 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1925 38),(R Z7688 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z3022 57),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R Z6891 u28 28),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R (R Z2289 u100 100) u107 107),Z3384,(R (R Z5546 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z6044 u80 80),Z247,Z247⟩,⟨Z1375,(R Z7141 u44 44),Z1375,Z1375⟩,Z2605,Z3806⟩,⟨⟨Z493,Z6416,Z493,Z493⟩,⟨(R u65 Z1692 65),(R (R Z7430 u44 44) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2862,Z5013⟩,⟨⟨(R u1 Z817 1),(R (R Z6769 u28 28) u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),(R Z7747 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z1118,Z6925,Z1118,Z1118⟩,(R u111 Z2336 111),Z3491,(R (R Z5575 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6168,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7209,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2656,Z3866⟩,⟨⟨Z606,Z6532,Z606,Z606⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7478 u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u57 Z2940 57),Z5056⟩,⟨⟨(R u26 Z869 26),(R Z6818 u68 68),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u120 Z2076 120),(R u126 Z3198 126),Z5269⟩,⟨⟨(R u7 Z1145 7),Z6977,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2386 126),Z3566,Z5762⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u29 29),(R Z7261 u44 44),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2767,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R Z678 u30 30),Z6636,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u36 Z1825 36),Z7582,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2956 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z6852 u44 44) u68 68),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2164,(R u111 Z3257 111),(R (R Z5427 u29 29) u93 93)⟩,⟨⟨(R Z1203 u20 20),(R Z7049 u44 44),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u111 (R Z2453 u107 107) 111),Z3653,Z5822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5852,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u120 Z1212 120),Z7063,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2480 u44 44) u64 64),Z3672⟩,⟨⟨(R u1 Z398 1),(R Z6256 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1589,(R Z7279 u44 44),Z1589,Z1589⟩,(R u62 Z2777 62),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z696,(R Z6675 u44 44),Z696,Z696⟩,⟨(R u38 Z1874 38),(R (R Z7593 u28 28) u44 44),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u121 Z2961 121),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z1023,(R Z6869 u68 68),Z1023,Z1023⟩,Z2177,Z3322,Z5501⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6000 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R Z7114 u44 44),Z1341,Z1341⟩,Z2556,Z3759⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z6332 u80 80),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1643,(R Z7355 u28 28),Z1643,Z1643⟩,Z2842,(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z6738 u28 28) u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1934 38),Z7699,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨Z1086,Z6896,Z1086,Z1086⟩,(R (R Z2294 u76 76) u100 100),Z3433,(R (R Z5560 u29 29) u93 93)⟩⟩,⟨⟨⟨Z290,Z6076,Z290,Z290⟩,⟨Z1381,Z7162,Z1381,Z1381⟩,(R Z2634 u52 52),Z3833⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6448,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z7445 u28 28) u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2905 116) 120),Z5019⟩,⟨⟨(R u65 Z840 65),(R (R Z6775 u44 44) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z7754 u28 28),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R Z3120 u128 128),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨Z1125,(R Z6938 u80 80),Z1125,Z1125⟩,(R u62 (R u38 Z2356 38) 62),Z3506,(R (R Z5582 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6188,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7232,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u120 (R u116 Z2697 116) 120),Z3876⟩,⟨⟨Z632,(R Z6552 u28 28),Z632,Z632⟩,⟨Z1765,(R Z7512 u28 28),Z1765,Z1765⟩,(R u57 Z2945 57),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z909,(R Z6833 u68 68),Z909,Z909⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3207 126),Z5292⟩,⟨⟨(R u71 Z1161 71),(R Z6993 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u111 Z2430 111),Z3579,Z5770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5956 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1224 120),(R Z7074 u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2506 u80 80) u128 128),Z3715⟩,⟨⟨(R u65 Z421 65),Z6276,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),(R (R Z7297 u28 28) u80 80),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u62 Z2790 62),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z702 u80 80),(R Z6715 u68 68),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1897 u5 5),Z7637,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),(R (R Z6880 u44 44) u68 68),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,Z2186,Z3337,(R (R Z5515 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6014 u44 44) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1364 u28 28),(R Z7128 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2582 u52 52) u58 58),Z3776⟩,⟨⟨Z484,(R Z6363 u28 28),Z484,Z484⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7401 u28 28) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u120 Z2852 120),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R u12 Z770 12),(R Z6748 u68 68),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u38 Z1945 38),(R Z7734 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u121 Z3055 121),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨Z1105,Z6905,Z1105,Z1105⟩,(R Z2316 u47 47),Z3452,(R (R Z5566 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6108,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1388,(R Z7184 u44 44),Z1388,Z1388⟩,(R u116 Z2644 116),Z3858⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6472,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,(R u120 (R u116 Z2916 116) 120),Z5034⟩,⟨⟨(R u65 Z849 65),(R Z6794 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R (R Z7765 u28 28) u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨Z1129,(R (R Z6942 u44 44) u80 80),Z1129,Z1129⟩,(R u62 Z2364 62),Z3524,Z5630⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7249 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2735,Z3880⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6584,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z7524 u28 28),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R u121 Z2949 121),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6841 u28 28) u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3211,Z5309⟩,⟨⟨(R u71 Z1169 71),(R (R Z6997 u28 28) u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2441 111),Z3611,Z5775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5972 u68 68) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z7078 u44 44) u80 80),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u57 Z2518 57),Z3721⟩,⟨⟨(R u65 Z428 65),(R Z6304 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z7302 u80 80),Z1606,Z1606⟩,(R u126 Z2807 126),(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z6720 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7646 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u57 Z3019 57),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6888,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R (R (R u43 Z2212 43) u44 44) u47 47),Z3376,(R (R Z5543 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6032,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1372,(R Z7132 u28 28),Z1372,Z1372⟩,(R u116 Z2598 116),Z3784⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6382,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z7419 u44 44) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2856 120),Z4986⟩,⟨⟨Z782,(R (R Z6760 u44 44) u68 68),Z782,Z782⟩,⟨(R u7 Z1981 7),(R Z7742 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071,(R (R Z5177 u20 20) u84 84)⟩,⟨⟨Z1113,(R Z6913 u44 44),Z1113,Z1113⟩,(R u111 Z2325 111),Z3472,(R (R Z5571 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6144,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1392,Z7203,Z1392,Z1392⟩,(R u116 Z2648 116),Z3862⟩,⟨⟨(R u12 Z557 12),Z6508,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1746,(R Z7468 u80 80),Z1746,Z1746⟩,(R (R u120 Z2928 120) u128 128),Z5040⟩,⟨⟨(R u65 Z856 65),(R Z6806 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z7808 u44 44),Z2030,Z2030⟩,(R u62 Z3191 62),(R (R Z5231 u29 29) u93 93)⟩,⟨⟨(R u7 Z1139 7),Z6965,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3550,Z5648⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6212,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1563,(R Z7256 u28 28),Z1563,Z1563⟩,Z2761,Z3884⟩,⟨⟨Z654,(R Z6614 u44 44),Z654,Z654⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7557 u44 44),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2953 121),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z6847 u28 28) u68 68),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R Z2159 u44 44) u58 58),(R (R Z3234 u47 47) u64 64),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u71 Z1175 71),Z7046,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u111 (R Z2450 u107 107) 111),Z3618,Z5784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5988 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7097 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3735⟩,⟨⟨Z440,(R Z6320 u80 80),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7337,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2825,Z4962⟩,⟨⟨(R u7 Z719 7),(R (R Z6727 u44 44) u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1927 38),(R Z7689 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z3029 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1076,Z6892,Z1076,Z1076⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3385,(R (R Z5547 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6046,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1376,Z7146,Z1376,Z1376⟩,Z2611,Z3823⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z6420,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R u65 Z1694 65),(R (R Z7434 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2865,Z5014⟩,⟨⟨(R u1 Z823 1),(R Z6770 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),(R Z7748 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z1119,Z6926,Z1119,Z1119⟩,Z2346,Z3498,(R (R Z5576 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6172,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7211 u44 44),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2658,Z3868⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z6536 u28 28),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7479 u44 44) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2941 57),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),(R (R Z6819 u28 28) u68 68),(R u26 Z873 26),(R u26 Z873 26)⟩,(R (R Z2078 u100 100) u102 102),(R u126 Z3199 126),Z5271⟩,⟨⟨(R u7 Z1146 7),(R Z6978 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),Z3568,Z5764⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z6236 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,Z7266,Z1584,Z1584⟩,Z2769,(R (R (R (R Z4907 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z683,(R Z6638 u44 44),Z683,Z683⟩,⟨(R u36 Z1831 36),(R Z7589 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2957 121),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6857 u68 68),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2166,(R Z3259 u128 128),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z7058 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2454,Z3654,Z5824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5856,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1217 120),(R Z7064 u44 44),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u111 Z2481 111),Z3675⟩,⟨⟨(R u1 Z405 1),Z6264,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1597,Z7282,Z1597,Z1597⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z699 u80 80),Z6688,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u38 Z1876 38),Z7599,(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u121 Z2962 121),(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R (R Z6870 u44 44) u68 68),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2180,Z3325,Z5502⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6004 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1352,(R Z7118 u28 28),Z1352,Z1352⟩,Z2560,Z3760⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z6336 u44 44) u80 80),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1654 u128 128),(R Z7356 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2843,(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z6742 u68 68),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u38 Z1937 38),(R Z7708 u44 44),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z3045 121),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z6897 u44 44),Z1088,Z1088⟩,Z2295,Z3443,(R (R Z5562 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6080,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1384,(R Z7163 u44 44),Z1384,Z1384⟩,(R u116 Z2640 116),Z3835⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6452,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z7446 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2910 116) 120),Z5020⟩,⟨⟨(R u65 Z843 65),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),(R (R Z7755 u28 28) u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3124,(R (R Z5192 u20 20) u84 84)⟩,⟨⟨Z1126,(R Z6939 u80 80),Z1126,Z1126⟩,(R u62 Z2358 62),Z3519,(R (R Z5583 u29 29) u93 93)⟩⟩,⟨⟨⟨Z334,Z6192,Z334,Z334⟩,⟨(R u126 Z1541 126),Z7242,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 (R u116 Z2703 116) 120),Z3877⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6554 u28 28) u44 44),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u36 Z1768 36),(R Z7518 u44 44),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u57 Z2946 57),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6835 u44 44) u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2115 121),(R u126 Z3208 126),Z5299⟩,⟨⟨(R u71 Z1163 71),(R Z6994 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u111 Z2431 111),Z3608,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5960 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1228 120),(R Z7075 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2507,Z3716⟩,⟨⟨(R u65 Z422 65),Z6292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),(R Z7299 u80 80),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨Z703,(R (R Z6716 u68 68) u80 80),Z703,Z703⟩,⟨Z1911,(R Z7639 u44 44),Z1911,Z1911⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z1050,Z6884,Z1050,Z1050⟩,Z2187,Z3339,(R (R Z5516 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6016 u44 44) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1365 u28 28),(R Z7129 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2586 u52 52) u58 58),Z3778⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6370,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7407 u44 44) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u120 Z2853 120),(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R u12 Z771 12),(R (R Z6754 u28 28) u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u38 Z1946 38),(R Z7736 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u121 Z3057 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨Z1107,Z6906,Z1107,Z1107⟩,(R Z2318 u47 47),Z3469,(R (R Z5567 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6112 u80 80),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1389,(R (R Z7192 u28 28) u80 80),Z1389,Z1389⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨(R u12 Z547 12),Z6476,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u38 (R u36 Z1724 36) 38),(R (R Z7452 u28 28) u80 80),(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,(R u120 (R u116 Z2917 116) 120),Z5036⟩,⟨⟨(R u65 Z851 65),(R Z6795 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7772 u44 44),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z6949 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u38 Z2365 38) 62),Z3545,Z5632⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6208,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z7251 u28 28),Z1553,Z1553⟩,Z2740,Z3881⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6600,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7526 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u121 Z2950 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z6842 u28 28) u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2128 121),Z3229,(R (R Z5418 u29 29) u93 93)⟩,⟨⟨(R u71 Z1171 71),Z7004,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2443 111),Z3613,Z5777⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5976 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),Z7084,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2535 121),Z3722⟩,⟨⟨(R u65 Z430 65),(R Z6308 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R (R Z7303 u44 44) u80 80),Z1614,Z1614⟩,(R u126 (R u120 Z2809 120) 126),Z4956⟩,⟨⟨(R u7 Z710 7),(R (R Z6721 u28 28) u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1921 u69 69) u102 102),(R (R Z7648 u28 28) u44 44),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u57 Z3020 57),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z6889,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,(R (R (R u43 Z2214 43) u44 44) u47 47),Z3378,(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6036,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1373,(R (R Z7133 u28 28) u44 44),Z1373,Z1373⟩,(R u116 Z2599 116),Z3789⟩,⟨⟨(R Z491 u90 90),Z6404,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1678 1),(R (R Z7424 u28 28) u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u120 Z2859 120),Z4987⟩,⟨⟨Z811,(R (R Z6764 u68 68) u80 80),Z811,Z811⟩,⟨(R u7 Z1984 7),(R Z7743 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z1114,(R Z6922 u28 28),Z1114,Z1114⟩,(R u111 Z2332 111),Z3473,(R (R Z5572 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6148,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1393,Z7204,Z1393,Z1393⟩,(R u116 Z2649 116),Z3863⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z6512,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1758,(R (R Z7470 u44 44) u80 80),Z1758,Z1758⟩,(R u57 Z2938 57),Z5052⟩,⟨⟨Z859,(R (R Z6808 u28 28) u68 68),Z859,Z859⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z7823 u44 44),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),Z6966,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3563,Z5652⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6216,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1574 u29 29),Z7258,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2764,Z3885⟩,⟨⟨Z657,Z6632,Z657,Z657⟩,⟨(R u36 Z1819 36),Z7572,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2954 121),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6850 u68 68),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R Z2161 u58 58),(R u111 Z3254 111),(R (R Z5425 u29 29) u93 93)⟩,⟨⟨Z1177,Z7047,Z1177,Z1177⟩,(R u111 Z2451 111),Z3619,Z5785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5992 u28 28) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7101,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2544 121),Z3737⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z6324 u80 80),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1633,Z7347,Z1633,Z1633⟩,Z2836,(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z6731 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1928 38),(R Z7690 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z1077,Z6893,Z1077,Z1077⟩,(R (R Z2291 u76 76) u107 107),Z3386,(R (R Z5549 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6048,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1377,Z7147,Z1377,Z1377⟩,Z2613,Z3824⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z6424,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u65 Z1695 65),(R Z7438 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2866,Z5015⟩,⟨⟨(R u1 Z827 1),(R Z6772 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),(R Z7749 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z3105 116),(R (R Z5183 u20 20) u84 84)⟩,⟨⟨Z1121,Z6927,Z1121,Z1121⟩,Z2348,Z3500,(R (R Z5577 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6176 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7217 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2665,Z3873⟩,⟨⟨(R Z621 u5 5),(R Z6543 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1762 u100 100),(R (R Z7485 u44 44) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2942 57),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R u26 Z882 26),(R Z6823 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2083,(R u126 Z3204 126),Z5272⟩,⟨⟨(R u7 Z1148 7),(R Z6982 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2393 126),Z3570,Z5766⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u80 80),Z6244,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1585,(R Z7268 u44 44),Z1585,Z1585⟩,Z2770,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z684,Z6652,Z684,Z684⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7590 u28 28),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u121 Z2958 121),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6859 u44 44) u68 68),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2167,Z3318,Z5467⟩,⟨⟨(R Z1206 u56 56),Z7060,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R (R Z2475 u44 44) u47 47) u64 64),Z3656,Z5833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5868,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1222,(R Z7070 u80 80),Z1222,Z1222⟩,(R u111 Z2482 111),Z3708⟩,⟨⟨(R u65 Z415 65),Z6268,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,(R Z7283 u44 44),Z1598,Z1598⟩,(R u62 Z2781 62),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z700 u80 80),(R Z6700 u44 44),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1879 38),(R Z7614 u44 44),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u121 Z2963 121),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1046 u5 5),(R Z6873 u68 68),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2183,Z3326,(R (R Z5511 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6008 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,Z7122,Z1358,Z1358⟩,Z2579,Z3762⟩,⟨⟨(R u26 Z459 26),(R Z6348 u80 80),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7358 u28 28) u44 44),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2849 u56 56),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z6743 u68 68),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u38 Z1939 38),(R Z7714 u44 44),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u121 Z3046 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨Z1103,Z6900,Z1103,Z1103⟩,Z2304,Z3446,(R (R Z5564 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6084,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1386,(R Z7178 u28 28),Z1386,Z1386⟩,(R u116 Z2642 116),Z3840⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6460,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z7447 u28 28) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2911 116) 120),Z5029⟩,⟨⟨(R u65 Z845 65),(R (R Z6787 u68 68) u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R (R Z7759 u28 28) u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨Z1127,(R Z6940 u80 80),Z1127,Z1127⟩,(R u62 Z2360 62),Z3521,(R (R Z5586 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6195 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),(R Z7244 u44 44),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3878⟩,⟨⟨(R Z647 u69 69),(R Z6568 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u43 (R u36 Z1770 36) 43),(R Z7522 u28 28),(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,(R u57 Z2947 57),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6839 u28 28) u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2117 121),(R u126 Z3209 126),Z5306⟩,⟨⟨(R u71 Z1165 71),(R Z6995 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u111 Z2435 111),Z3609,Z5773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5964 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1229 u84 84),(R Z7076 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u57 Z2509 57),Z3718⟩,⟨⟨(R u65 Z424 65),(R Z6296 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1603 u93 93),(R Z7300 u80 80),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u126 (R u120 Z2800 120) 126),Z4927⟩,⟨⟨(R Z704 u80 80),(R Z6717 u68 68),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1914,(R Z7643 u28 28),Z1914,Z1914⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5114 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨Z1053,Z6885,Z1053,Z1053⟩,Z2188,Z3372,(R (R Z5517 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6028 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,(R Z7130 u28 28),Z1368,Z1368⟩,(R u116 Z2589 116),Z3780⟩,⟨⟨(R Z488 u76 76),Z6376,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,(R (R Z7413 u28 28) u80 80),Z1659,Z1659⟩,(R u120 Z2854 120),Z4981⟩,⟨⟨Z774,(R Z6758 u68 68),Z774,Z774⟩,⟨(R u38 Z1950 38),(R (R Z7737 u28 28) u44 44),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z3059 121),(R (R Z5174 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6907 u28 28),Z1108,Z1108⟩,(R u111 Z2322 111),Z3470,(R (R Z5568 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6120,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1390,(R Z7196 u80 80),Z1390,Z1390⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R u12 Z548 12),Z6492,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u36 Z1726 36),(R Z7455 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u120 Z2920 120),Z5037⟩,⟨⟨(R u65 Z853 65),(R (R Z6796 u28 28) u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R Z7778 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u7 Z1135 7),Z6954,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2367 62),Z3546,Z5634⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6210,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,(R Z7252 u28 28),Z1560,Z1560⟩,Z2744,Z3882⟩,⟨⟨Z652,Z6602,Z652,Z652⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z7527 u28 28) u44 44),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u121 Z2951 121),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6843 u28 28) u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2131 u107 107),(R (R Z3232 u47 47) u64 64),(R (R Z5421 u29 29) u93 93)⟩,⟨⟨(R u71 Z1172 71),(R Z7018 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u111 (R Z2448 u107 107) 111),Z3614,Z5779⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5980 u68 68),Z35,Z35⟩,⟨(R u121 Z1277 121),(R Z7085 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2538 121),Z3724⟩,⟨⟨(R u65 Z431 65),(R (R Z6311 u28 28) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7310 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 (R u120 Z2813 120) 126),Z4958⟩,⟨⟨(R u7 Z713 7),(R Z6725 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1923 u69 69),(R Z7669 u44 44),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6890,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2280,Z3382,(R (R Z5545 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6040,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1374,Z7139,Z1374,Z1374⟩,(R u116 Z2602 116),Z3803⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6408,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R Z7428 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2860 120),Z4989⟩,⟨⟨(R u1 Z814 1),(R Z6766 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R (R Z7744 u28 28) u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨Z1116,Z6924,Z1116,Z1116⟩,(R u111 Z2334 111),Z3489,(R (R Z5573 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6155 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,(R Z7205 u28 28),Z1427,Z1427⟩,Z2651,Z3864⟩,⟨⟨Z599,Z6516,Z599,Z599⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7474 u80 80),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u57 Z2939 57),Z5053⟩,⟨⟨Z864,(R Z6812 u68 68),Z864,Z864⟩,(R u120 Z2064 120),(R u126 Z3197 126),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z6972 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2384 126),Z3564,Z5761⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6220 u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1577 u29 29),Z7259,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2766,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z663,Z6634,Z663,Z663⟩,⟨(R u36 Z1822 36),(R Z7574 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2955 121),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),(R Z6851 u68 68),(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R Z2162 u44 44) u58 58),(R u111 Z3256 111),(R (R Z5426 u29 29) u93 93)⟩,⟨⟨Z1182,Z7048,Z1182,Z1182⟩,(R u111 (R Z2452 u107 107) 111),Z3620,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5996 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7108 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2550 121),Z3738⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z6326 u80 80),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1634,(R Z7353 u28 28),Z1634,Z1634⟩,Z2837,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z6732 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1930 38),(R Z7691 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨Z1079,Z6894,Z1079,Z1079⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3388,(R (R Z5550 u29 29) u93 93)⟩⟩,⟨⟨⟨Z284,Z6052,Z284,Z284⟩,⟨Z1378,(R Z7154 u44 44),Z1378,Z1378⟩,Z2629,Z3825⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6428,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u65 Z1698 65),(R (R Z7440 u44 44) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2869,Z5016⟩,⟨⟨(R u1 Z828 1),(R Z6773 u68 68),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2007 71),(R (R Z7750 u28 28) u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z3106 116),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1123,(R Z6928 u44 44),Z1123,Z1123⟩,(R u62 Z2351 62),Z3501,(R (R Z5579 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6180,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7221,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u120 (R u116 Z2693 116) 120),Z3874⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R Z6544 u28 28),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R Z1763 u102 102),(R Z7502 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2943 57),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z6825 u44 44) u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u57 (R u43 Z2086 43) 57),(R u126 Z3205 126),Z5273⟩,⟨⟨(R u7 Z1149 7),(R Z6988 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2396 u102 102),Z3572,Z5767⟩⟩,⟨⟨⟨Z387,Z6248,Z387,Z387⟩,⟨Z1586,(R Z7274 u44 44),Z1586,Z1586⟩,Z2771,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z686,Z6656,Z686,Z686⟩,⟨Z1871,(R Z7591 u28 28),Z1871,Z1871⟩,(R u121 Z2959 121),(R (R (R (R Z5102 u20 20) u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6863 u68 68),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2171,Z3319,Z5468⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z7061,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R (R Z2477 u44 44) u47 47) u64 64),Z3658,Z5834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21946 ok21946)
