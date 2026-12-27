import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31136 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 918820090991149084) (lf 286725) (lf 286725)) (node (lf 3691421747) (lf 13422362676) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 936830094608564244) (lf 16711885001) (lf 16711885001)) (node (lf 3195173) (lf 972874282441244694) (lf 3195173) (lf 3195173))) (node (node (lf 6346382602072256233604) (lf 918820093004709916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105565935550638) (lf 9150566945342316298294) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806339) (lf 6051162634893771505672) (lf 6778806339) (lf 6778806339)) (node (lf 3490139) (lf 15570763808) (lf 3490139) (lf 3490139))) (node (node (lf 981886983818403978) (lf 1008908577555300392) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 48933703852103) (lf 112163071557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 127555697967112) (lf 15906676941) (lf 15906676941)) (node (lf 85771235967004) (lf 1044946175365038118) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 125355399856260) (lf 105564659515436) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 981901274113589332) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 1044953870201716748) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 100064618692662))) (node (node (node (lf 1335443) (lf 9150359765465805717532) (lf 1335443) (lf 1335443)) (node (lf 65425170161687) (lf 123152416636980) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350171) (lf 1130494776270176282) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244337) (lf 127557845057558) (lf 3244337) (lf 3244337))) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 1153027620231151800) (lf 8265006138411358617658) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676963) (lf 972852292208476168) (lf 15906676963) (lf 15906676963)) (node (lf 3359083) (lf 828753601907441700) (lf 3359083) (lf 3359083))) (node (node (lf 846763051944411276) (lf 109958276907048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638077641) (lf 9150611986836148224064) (lf 15638077641) (lf 15638077641)) (node (lf 1657385143260282928) (lf 666609712812425228) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 125353654517800) (lf 7305766433879904206896) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 26940786663433) (lf 9150539918246993887276) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 208915397509228) (lf 81366679289876) (lf 208915397509228) (lf 208915397509228)) (lf 102263910383674))) (node (node (node (lf 11074117765) (lf 7527091322972686172188) (lf 11074117765) (lf 11074117765)) (node (lf 16711688377) (lf 8412553067204515938358) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 138002265882656) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 792718200034115610) (lf 3522875) (lf 3522875))) (node (node (lf 46731190509587) (lf 1026915279751708712) (lf 46731190509587) (lf 46731190509587)) (node (lf 14295867587) (lf 8043735281518988918842) (lf 14295867587) (lf 14295867587)) (node (lf 131407143297191) (lf 972852292208558088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 7453277329477995986980) (lf 3424633) (lf 3424633))) (node (node (lf 4362346525) (lf 1117012562409111592) (lf 4362346525) (lf 4362346525)) (node (lf 927853687049044106) (lf 119860189937736) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 828747003226963980) (lf 2007219) (lf 2007219)) (node (lf 981879286095626284) (lf 972886383511928902) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 59926403915789) (lf 900819985864507444) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531287650685304852) (lf 1117015860944126048) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303889002688) (lf 84664543035414) (lf 141303889002688) (lf 141303889002688)) (lf 112159515033676))) (node (node (node (lf 1155211) (lf 9150422815860589019164) (lf 1155211) (lf 1155211)) (node (lf 12685107357) (lf 109963377180726) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457250336) (lf 936845487771353136) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375437) (lf 792724797103849504) (lf 3375437) (lf 3375437))) (node (node (lf 14564139157) (lf 426024) (lf 14564139157) (lf 14564139157)) (node (lf 1026937276696379524) (lf 125356808634426) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 136355080077512) (lf 7674593206973476683784) (lf 136355080077512) (lf 136355080077512)) (node (lf 85771235426332) (lf 792724797103882278) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 1351717) (lf 94565113954348) (lf 1351717) (lf 1351717)) (node (lf 14832771277) (lf 981896876067078220) (lf 14832771277) (lf 14832771277)) (node (lf 2040053) (lf 7674584201973245181964) (lf 2040053) (lf 2040053)) (node (lf 125353386082356) (lf 1044949476047454278) (lf 125353386082356) (lf 125353386082356))) (node (node (lf 16040583343) (lf 12482723892) (lf 16040583343) (lf 16040583343)) (node (lf 135254830153926) (lf 137997836271624) (lf 135254830153926) (lf 135254830153926)) (node (lf 3293449) (lf 792723697592205334) (lf 3293449) (lf 3293449)) (lf 15301927012)))) (node (node (node (node (lf 1106053) (lf 1026906483658653724) (lf 1106053) (lf 1106053)) (node (lf 12282388643) (lf 13690830900) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 137999715434518) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 122058139484182) (lf 3309863) (lf 3309863))) (node (node (lf 7527046286980775231620) (lf 8486457122796149047324) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 175926223028272) (lf 1008906379203444790) (lf 175926223028272) (lf 175926223028272)) (node (lf 106993846205060452603936802) (lf 666607513118081032) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490145) (lf 1071961172301299744) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236565) (lf 1116994970222805032) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477229061658452038) (lf 9150539929242110165056) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1957999) (lf 7969849198544423469064) (lf 1957999) (lf 1957999)) (node (lf 94567060045864) (lf 891809487940616234) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 1324087979945549858) (lf 900814490588217388) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6510223433) (lf 1008922871877861460) (lf 6510223433) (lf 6510223433)) (node (lf 136904835801273) (lf 891794094777614356) (lf 136904835801273) (lf 136904835801273)) (lf 12214919222))) (node (node (node (lf 1089541) (lf 864776894657495068) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 125351439925300) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 101165405528090) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424565) (lf 855768595756744730) (lf 3424565) (lf 3424565))) (node (node (lf 14027202705) (lf 9150611967044938924060) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 9150449853951027707962) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 6125012661583527231496) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 7969741127546529169444) (lf 3285391) (lf 3285391))) (node (node (lf 8117414155484147122316) (lf 112157300195368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012041) (lf 1116998268758081600) (lf 15638012041) (lf 15638012041)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931)) (node (lf 136348770959400) (lf 7969885249331675054128) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 1333091880732491784) (lf 119858310889516) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698586323) (lf 125358956118106) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 909808493555613716) (lf 2056381) (lf 2056381)) (lf 954868683179196480))) (node (node (node (lf 1351813) (lf 8412535038512355262492) (lf 1351813) (lf 1351813)) (node (lf 11585104751532957909034) (lf 7379562420672666271798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 1130494776941264932) (lf 15101321435) (lf 15101321435)) (node (lf 3440961) (lf 7969786158045244817434) (lf 3440961) (lf 3440961))) (node (node (lf 10182981046450943836164) (lf 11543085096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15369609417) (lf 954865382698156090) (lf 15369609417) (lf 15369609417)) (node (lf 9076843046387410583718) (lf 738665108498317320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539321) (lf 855785095276511268) (lf 3539321) (lf 3539321))) (node (node (lf 1297089473536073756) (lf 1117018059967332392) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1679437) (lf 1026930673317609544) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603)) (node (lf 94567328989228) (lf 127557308973136) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 130304007577741) (lf 1008906378532012084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368533) (lf 1117018059967381604) (lf 14564368533) (lf 14564368533)) (node (lf 3227907) (lf 855768595756695574) (lf 3227907) (lf 3227907)) (lf 14228185172))) (node (node (node (lf 42334217674757) (lf 8265006121918684200988) (lf 42334217674757) (lf 42334217674757)) (node (lf 864795044787617948) (lf 918834386655871030) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490641) (lf 1071953476190060592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375445) (lf 972868784883023904) (lf 3375445) (lf 3375445))) (node (node (lf 14497022100) (lf 954863182198259752) (lf 14497022100) (lf 14497022100)) (node (lf 56629748359235) (lf 7527172407557188288576) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609002) (lf 127552475971592) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 819740903148535836) (lf 7305703377987562766374) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 29139809902597) (lf 7379517379178834346028) (lf 29139809902597) (lf 29139809902597)) (node (lf 15906480269) (lf 123158993305676) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 101164465340428) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959412) (lf 8191291228506517274698) (lf 136348770959412) (lf 136348770959412))) (node (node (lf 3288703017) (lf 981890277923356724) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 972867685371379734) (lf 3293453) (lf 3293453)) (lf 15436177510)))) (node (node (node (node (lf 1597573) (lf 10469310492) (lf 1597573) (lf 1597573)) (node (lf 837769598262853778) (lf 1008926169741606964) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 138001460477974) (lf 15101272265) (lf 15101272265)) (node (lf 3162411) (lf 972886377069330454) (lf 3162411) (lf 3162411))) (node (node (lf 1695889) (lf 8412697168098940895260) (lf 1695889) (lf 1695889)) (node (lf 106115691421873) (lf 125356540198966) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 74768938352648) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 936859778536783904) (lf 3391845) (lf 3391845))) (node (node (lf 1279039888305635348) (lf 1008911876090232872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14027399367) (lf 981890278997311552) (lf 14027399367) (lf 14027399367)) (node (lf 131407076245678) (lf 1044946173351772168) (lf 131407076245678) (lf 131407076245678)) (node (lf 102263909990440) (lf 936857579513495594) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 127005875364007) (lf 8265060173910305767468) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085556881) (lf 125358553464916) (lf 123709085556881) (lf 123709085556881)) (node (lf 9187586568371679461560) (lf 6125012668180596998164) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 900822189384204346))) (node (node (node (lf 1409392645) (lf 1026906483658752028) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 136347495776308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130517866014703642) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 972862187813208090) (lf 3359031) (lf 3359031))) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (node (lf 1859779) (lf 8265042167208377647162) (lf 1859779) (lf 1859779)) (node (lf 13208400242012121219110) (lf 7969687068957837836296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 891802890870800420) (lf 3482023) (lf 3482023))) (node (node (lf 516129) (lf 1008922871206674472) (lf 516129) (lf 516129)) (node (lf 50032947060803) (lf 918844282260521032) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 891789696731103244) (lf 1007667) (lf 1007667)) (node (lf 819749699241558060) (lf 1044953872617635888) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 14630600794) (lf 1728707) (lf 1728707)) (node (lf 2007229) (lf 7674593213570546450452) (lf 2007229) (lf 2007229)) (lf 12886007872))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 105015911276699) (lf 8412580088802280210486) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373646) (lf 127554355683364) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162439) (lf 127555698114586) (lf 3162439) (lf 3162439))) (node (node (lf 10537312389) (lf 109955995041832) (lf 10537312389) (lf 10537312389)) (node (lf 15369576581) (lf 8412697184591615311930) (lf 15369576581) (lf 15369576581)) (node (lf 128108608659657) (lf 7305649318299359805448) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391869) (lf 7674737337554715590692) (lf 3391869) (lf 3391869))) (node (node (lf 6644080675) (lf 868392) (lf 6644080675) (lf 6644080675)) (node (lf 12249124497688531386380) (lf 1117002666804592712) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 891789696731185164) (lf 1859795) (lf 1859795)) (node (lf 100064886702132) (lf 1044943977952362558) (lf 100064886702132) (lf 100064886702132))) (node (node (lf 1062952877965025420) (lf 12214255668) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14564352199) (lf 136354877866086) (lf 14564352199) (lf 14564352199)) (node (lf 3482023) (lf 972862187813158934) (lf 3482023) (lf 3482023)) (lf 14630871130))) (node (node (node (lf 1207006484530044932) (lf 105563585773596) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362592311) (lf 8265096208204882935862) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 891817187676307518) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490133) (lf 855780690384781344) (lf 3490133) (lf 3490133))) (node (node (lf 1269787) (lf 1035927976698888232) (lf 1269787) (lf 1269787)) (node (lf 179227241013314) (lf 900825485704495168) (lf 179227241013314) (lf 179227241013314)) (node (lf 7315742797) (lf 7453277314084833198088) (lf 7315742797) (lf 7315742797)) (node (lf 900805696441352220) (lf 8781442903887011250214) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 55528894341157) (lf 819749697295401004) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 1035940071595622476) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 828759097855049740) (lf 2040055) (lf 2040055)) (node (lf 900819990360948790) (lf 1044957173300052048) (lf 900819990360948790) (lf 900819990360948790))) (node (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297300) (lf 1130512367248523272) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3391773) (lf 891803990382395414) (lf 3391773) (lf 3391773)) (lf 16644104312)))) (node (node (node (node (lf 1597575) (lf 7822194192156302082076) (lf 1597575) (lf 1597575)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002698) (lf 16443572246) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440941) (lf 972891874627551254) (lf 3440941) (lf 3440941))) (node (node (lf 1695879) (lf 119857237147676) (lf 1695879) (lf 1695879)) (node (lf 106115557171377) (lf 7379562422871689527354) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603345246266892386) (lf 101164196741128) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3539301) (lf 127557845057568) (lf 3539301) (lf 3539301))) (node (node (lf 86322065875085) (lf 1116998268757737512) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614601) (lf 1008911876761583680) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449747505) (lf 1044953869933281288) (lf 7449747505) (lf 7449747505)) (node (lf 119855827861544) (lf 936849889374634032) (lf 119855827861544) (lf 119855827861544))) (node (node (lf 1035927981531652230) (lf 9150503889449974857772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 941365585509941392) (lf 136353669906516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 7010456383720266088468) (lf 1007675) (lf 1007675)) (lf 981886982677020730))) (node (node (node (lf 10000343173) (lf 10469408796) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220161190) (lf 7379535399074901999670) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 12349038624) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 7969732114849716273178) (lf 3359035) (lf 3359035))) (node (node (lf 12013756563) (lf 94561490010152) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 8265060181606887161914) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 101164196823048) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391859) (lf 127554355019812) (lf 3391859) (lf 3391859))) (node (node (lf 778267) (lf 14227767336) (lf 778267) (lf 778267)) (node (lf 113813212455107) (lf 954873079279550536) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 6051225687487578062860) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 864785695783780396) (lf 936853188446388286) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 59926403964965) (lf 126455380754476) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 125359358771296) (lf 1744981) (lf 1744981)) (node (lf 9445858999802391134396) (lf 8191327227616722354196) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 954875280517398604))) (node (node (node (lf 145140367032329) (lf 8043618171436002656284) (lf 145140367032329) (lf 145140367032329)) (node (lf 1126003273486450842) (lf 8043681236124437119030) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332689952801) (lf 127554489901094) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 792723697592205344) (lf 3342663) (lf 3342663))) (node (node (lf 954848892909928580) (lf 123151745187880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674885) (lf 9150593969139103825978) (lf 15369674885) (lf 15369674885)) (node (lf 136355080093924) (lf 1044925282630533128) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506557) (lf 1044949473765752868) (lf 3506557) (lf 3506557))) (node (node (lf 15235063971) (lf 900814488306352172) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 8486457149184428113996) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 127552744325132) (lf 991349) (lf 991349)) (node (lf 112159514787892) (lf 1071984267414585406) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 12819243183) (lf 981886979388424244) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060294) (lf 1130480481410842632) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3178761) (lf 111055640723478) (lf 3178761) (lf 3178761)) (lf 15033491552))) (node (node (node (lf 112711552868493) (lf 8486403079600620503068) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214430691536) (lf 972891876976427088) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359067) (lf 108863999754272) (lf 3359067) (lf 3359067))) (node (node (lf 120409073885339) (lf 864793387331960872) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503777987) (lf 8265060184905422045248) (lf 15503777987) (lf 15503777987)) (node (lf 892973) (lf 855785093397463048) (lf 892973) (lf 892973)) (node (lf 981870490002604060) (lf 7674737338654227218470) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 136353133035596) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 1044931879968833548) (lf 2023607) (lf 2023607)) (lf 981884783653765174)) (node (node (lf 864788446912544912) (lf 981894675969933364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777877) (lf 1130534357481406472) (lf 1777877) (lf 1777877)) (node (lf 3178785) (lf 111055640805398) (lf 3178785) (lf 3178785)) (lf 819740897712603164))))) (node (node (node (node (node (lf 548869) (lf 954848888546983964) (lf 548869) (lf 548869)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 1777865) (lf 138004279754772) (lf 1777865) (lf 1777865)) (node (lf 3162407) (lf 127555160375318) (lf 3162407) (lf 3162407))) (node (node (lf 7526974222789667537028) (lf 112160655638556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015844192430) (lf 119858981978166) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 630578717441228808) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 891817184522125344) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 1026922976333217832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 8265096213702441074752) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1071957875511640072) (lf 15906676909) (lf 15906676909)) (node (lf 1116978478555529244) (lf 7969930279830390702118) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 125355869642884) (lf 7527172396562072010796) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750395977) (lf 119860995244116) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307144792) (lf 1071984264059142156) (lf 206716307144792) (lf 206716307144792)) (lf 100064887128118))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 84670247419930) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 130857453862934) (lf 3309873) (lf 3309873))) (node (node (lf 14026940557) (lf 123155772080156) (lf 14026940557) (lf 14026940557)) (node (lf 1153027620231151792) (lf 8412580091001303466042) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789605) (lf 127552475807752) (lf 15369789605) (lf 15369789605)) (node (lf 3391851) (lf 7010510435711887654948) (lf 3391851) (lf 3391851))) (node (node (lf 990878240020267148) (lf 13422362664) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027399305) (lf 125357211287616) (lf 14027399305) (lf 14027399305)) (node (lf 202317387923504) (lf 666609713483513868) (lf 202317387923504) (lf 202317387923504)) (node (lf 126452897726504) (lf 7969849220534656024624) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 101165002129428) (lf 2105595) (lf 2105595)) (lf 1116994971498381370))) (node (node (node (lf 1155205) (lf 7822239228152575868956) (lf 1155205) (lf 1155205)) (node (lf 136352328261814) (lf 8486340043499488362550) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 138003608223776) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 101165404864538) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122323) (lf 1035922479140667432) (lf 46732801122323) (lf 46732801122323)) (node (lf 15369609411) (lf 8265096210403906191418) (lf 15369609411) (lf 15369609411)) (node (lf 135805189808295) (lf 999873890375434248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 7674638258362913259556) (lf 3449251) (lf 3449251))) (node (node (lf 6509830173) (lf 14630469672) (lf 6509830173) (lf 6509830173)) (node (lf 981897982156300426) (lf 1008916274808094792) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056439) (lf 7010456379322219577356) (lf 2056439) (lf 2056439)) (node (lf 1008900883591462956) (lf 999907981276201030) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 11068532859376786292772) (lf 918834384642424884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531287650886656020) (lf 15033253984) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3162371) (lf 738675003700232214) (lf 3162371) (lf 3162371)) (lf 1008922874092453972))) (node (node (node (lf 1269899) (lf 102265050841116) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 7822338321638029361206) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401054597152) (lf 972874284387729456) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391821) (lf 101166210138144) (lf 3391821) (lf 3391821))) (node (node (lf 14564139145) (lf 837769590141796392) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276964814980) (lf 126456320278586) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 59930564976683) (lf 7969741112153366380552) (lf 59930564976683) (lf 59930564976683)) (node (lf 774704907143184412) (lf 909818389160345638) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 29140078370853) (lf 1116987273641361452) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906513101) (lf 119860458373196) (lf 15906513101) (lf 15906513101)) (node (lf 2007269) (lf 7969732107153134878732) (lf 2007269) (lf 2007269)) (node (lf 126452897726516) (lf 8191327255104513048646) (lf 126452897726516) (lf 126452897726516))) (node (node (lf 1071961176731410598) (lf 900825483422728244) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 135254830104774) (lf 1130488177992351752) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178765) (lf 101166075904022) (lf 3178765) (lf 3178765)) (lf 15301959780)))) (node (node (node (node (lf 1138821) (lf 1035913683047612444) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1008922871206674484) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 137999849668630) (lf 14564368585) (lf 14564368585)) (node (lf 3408169) (lf 15570763798) (lf 3408169) (lf 3408169))) (node (node (lf 1187979) (lf 9150539909450900865052) (lf 1187979) (lf 1187979)) (node (lf 175926223028256) (lf 9150593966940080570422) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 666607513789169672) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 936857579513495584) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 12482723880) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477224663142154248) (lf 116561118134336) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449960551) (lf 1044939576281907208) (lf 7449960551) (lf 7449960551)) (node (lf 94567328481320) (lf 972874282441244714) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1324114368224616482) (lf 9150485875051465343020) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812360920) (lf 936830091722407956) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 12214951990))) (node (node (node (lf 872488965) (lf 900805692213329948) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 138001058578458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473717) (lf 891797393312579610) (lf 3473717) (lf 3473717))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229092) (lf 6493947543058389352456) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375473) (lf 1044926384021225508) (lf 3375473) (lf 3375473))) (node (node (lf 990895282651824268) (lf 1117004865827602472) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 128107132035209) (lf 12885770304) (lf 128107132035209) (lf 128107132035209)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899)) (node (lf 1105960) (lf 8191246178216592326704) (lf 1105960) (lf 1105960))) (node (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 936830091722489876) (lf 2105581) (lf 2105581)) (lf 981890281211904064))) (node (node (node (lf 1122439) (lf 8486322014807327686684) (lf 1122439) (lf 1122439)) (node (lf 11585104751532957909018) (lf 7527136373262611120182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 792723702625468452) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506497) (lf 1044931880908357658) (lf 3506497) (lf 3506497))) (node (node (lf 10537312403) (lf 100059182432296) (lf 10537312403) (lf 10537312403)) (node (lf 13758963845) (lf 9150539925943575281722) (lf 13758963845) (lf 13758963845)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 15301640232) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 125357748158536) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 76968632778764) (lf 2056419) (lf 2056419)) (node (lf 1116987274916986924) (lf 130857454469230) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 846773498580074636) (lf 1026920777309929524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832803989) (lf 15301689444) (lf 14832803989) (lf 14832803989)) (node (lf 3318163) (lf 891797393312530454) (lf 3318163) (lf 3318163)) (lf 1008926172627337306))) (node (node (node (lf 42334217805837) (lf 8412580074508629049372) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 138001461477438) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391829) (lf 127554489204768) (lf 3391829) (lf 3391829))) (node (node (lf 118759605043336) (lf 981884780365135912) (lf 118759605043336) (lf 118759605043336)) (node (lf 179225227747394) (lf 7822320312737077985344) (lf 179225227747394) (lf 179225227747394)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613)) (node (lf 819740903416971292) (lf 7453277330577507614758) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 55528894308389) (lf 7527091331768779194412) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132620) (lf 1026932872340865100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 909804095509184524) (lf 8121147447) (lf 8121147447)) (node (lf 1105972) (lf 1071984268219891786) (lf 1105972) (lf 1105972))) (node (node (lf 4362477613) (lf 1008911876090232884) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 137997836435464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 127554354970646) (lf 3195157) (lf 3195157)) (lf 136348770959466)))) (node (node (node (node (lf 1138823) (lf 774704901304713244) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 1026940568519524404) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 134703462531094) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 127556636950550) (lf 3195179) (lf 3195179))) (node (node (lf 1433739) (lf 8486484144393913319452) (lf 1433739) (lf 1433739)) (node (lf 106115691389105) (lf 126456051843126) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 738665108095549448) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 972891874627551264) (lf 3424613) (lf 3424613))) (node (node (lf 1279039888305635340) (lf 1026926274868150312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15638012103) (lf 9150566950839874437184) (lf 15638012103) (lf 15638012103)) (node (lf 16040706222) (lf 7969930263337716285448) (lf 16040706222) (lf 16040706222)) (node (lf 105562176487464) (lf 130857453862954) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 819750800901554310) (lf 8412634126500250615852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085524113) (lf 1035944469642133588) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 693635709294297108) (lf 2056315) (lf 2056315)) (lf 918836587893719098))) (node (node (node (lf 2483134469) (lf 1035913683047710748) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974287311026) (lf 868404) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14832853205) (lf 1130534358689366042) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 6125057707475405668378) (lf 3408183) (lf 3408183))) (node (node (lf 10403094675) (lf 1116978477548781596) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 8412616119798322495546) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 738665108095631368) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506545) (lf 909817289648717860) (lf 3506545) (lf 3506545))) (node (node (lf 778273) (lf 1026937269984591912) (lf 778273) (lf 778273)) (node (lf 58829040083011) (lf 9150503904843137646664) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 936825693675896844) (lf 811091) (lf 811091)) (node (lf 819749699509993516) (lf 8781623053369664536624) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 136354072559706) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 972878684514615316) (lf 1941725) (lf 1941725)) (lf 954873081225707592))) (node (node (node (lf 145138219294724) (lf 7084387479601361141788) (lf 145138219294724) (lf 145138219294724)) (node (lf 1126004373065261234) (lf 105565330604086) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 792724802137096230) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 7674737332057157451802) (lf 3211591) (lf 3211591))) (node (node (lf 14295474325) (lf 112155286732840) (lf 14295474325) (lf 14295474325)) (node (lf 15369674957) (lf 9150566947541339553850) (lf 15369674957) (lf 15369674957)) (node (lf 136904835915977) (lf 7453223270889304653832) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 1044943976207532068) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 16643981352) (lf 2886000675) (lf 2886000675)) (node (lf 1495254455082893324) (lf 13422641224) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1859763) (lf 909804095509102604) (lf 1859763) (lf 1859763)) (node (lf 102263909990452) (lf 1044946176975650878) (lf 102263909990452) (lf 102263909990452))) (node (node (lf 1062952877763625100) (lf 864793387331960884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14967054535) (lf 16643981418) (lf 14967054535) (lf 14967054535)) (node (lf 3514795) (lf 127553683800086) (lf 3514795) (lf 3514795)) (lf 123154631311456))) (node (node (node (lf 1207006484530167821) (lf 7822320292945868685340) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4228341815) (lf 8412670160794827784246) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564942040) (lf 936853183950094398) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3539285) (lf 891809487940616224) (lf 3539285) (lf 3539285))) (node (node (lf 50031738724379) (lf 100062672109608) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490512067) (lf 9150485886046581620800) (lf 13490512067) (lf 13490512067)) (node (lf 7315742765) (lf 7674638242969750470664) (lf 7315742765) (lf 7315742765)) (node (lf 900805696709787676) (lf 972878685722574886) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730831) (lf 126457528238156) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7010555458514021908492) (lf 16712130743) (lf 16712130743)) (node (lf 918834388602028086) (lf 1071984268622544976) (lf 918834388602028086) (lf 918834388602028086))) (node (node (lf 864788446912544912) (lf 12885426228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 1130514566271811592) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 936839987327189014) (lf 3440925) (lf 3440925)) (lf 16644137080)))) (node (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 1387172460461588500) (lf 14630469684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 16846225430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457325) (lf 999913472794427414) (lf 3457325) (lf 3457325))) (node (node (lf 1695919) (lf 8412724189696705167388) (lf 1695919) (lf 1695919)) (node (lf 141300197695665) (lf 7527136375461634375738) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382426148) (lf 891787497707847688) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359079) (lf 127558247759904) (lf 3359079) (lf 3359079))) (node (node (lf 103914386186389) (lf 12885426216) (lf 103914386186389) (lf 103914386186389)) (node (lf 128107668906183) (lf 9150593972437638709312) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315529777) (lf 8781623031379431981064) (lf 7315529777) (lf 7315529777)) (node (lf 119856096297000) (lf 972878686393663536) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 7674539170375017906196) (lf 2056411) (lf 2056411)) (lf 1008908580441292858))) (node (node (node (lf 11074084997) (lf 6863008536317934354460) (lf 11074084997) (lf 11074084997)) (node (lf 12953526455) (lf 7822257256844736544822) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 104461859536928) (lf 15101305037) (lf 15101305037)) (node (lf 3391803) (lf 6494001596149522546714) (lf 3391803) (lf 3391803))) (node (node (lf 14161240211) (lf 819749693805658152) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 8412634134196832010298) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 891787497707929608) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 516119) (lf 1008926169741606952) (lf 516119) (lf 516119)) (node (lf 120410416455883) (lf 9150539933640156676168) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 6125012663782550487052) (lf 2056437) (lf 2056437)) (node (lf 918828891312324652) (lf 972881985465417790) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 26941055082509) (lf 1116987273641803820) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1035951066711900256) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018081) (lf 1044953870738587668) (lf 17249018081) (lf 17249018081)) (lf 981896878281670732))) (node (node (node (lf 13490004101) (lf 8264979100320919928860) (lf 13490004101) (lf 13490004101)) (node (lf 1126004372998078618) (lf 8265042165009354391606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287299617) (lf 101166881873968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408201) (lf 891802890870751264) (lf 3408201) (lf 3408201))) (node (node (lf 152835740327954) (lf 125351036878888) (lf 152835740327954) (lf 152835740327954)) (node (lf 1026937276964864194) (lf 123157785346106) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108541542600) (lf 747672307753074696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539325) (lf 1044953871812329508) (lf 3539325) (lf 3539325))) (node (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 14832738507) (lf 954875278302806092) (lf 14832738507) (lf 14832738507)) (node (lf 958565) (lf 828752500785184780) (lf 958565) (lf 958565)) (node (lf 116557561364532) (lf 1044946177512521798) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 16040468655) (lf 1008908577555300404) (lf 16040468655) (lf 16040468655)) (node (lf 122060287918278) (lf 74774642606088) (lf 122060287918278) (lf 122060287918278)) (node (lf 3211529) (lf 114354578259990) (lf 3211529) (lf 3211529)) (lf 15033524320))) (node (node (node (lf 95118293049477) (lf 900805694495195164) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015911309487) (lf 116560447045686) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 134706148212846) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 111063023042592) (lf 3391835) (lf 3391835))) (node (node (lf 120409073868947) (lf 900822184887795752) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503843527) (lf 8412634137495366893632) (lf 15503843527) (lf 15503843527)) (node (lf 7315693645) (lf 891813890416492552) (lf 7315693645) (lf 7315693645)) (node (lf 1008892087498440732) (lf 7969885243834116915238) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 8265123246295321624660) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 127555697999884) (lf 2039929) (lf 2039929)) (lf 1008906381418037302)) (node (node (lf 105564995960976) (lf 1008916274136809524) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101272265) (lf 936825696159399948) (lf 15101272265) (lf 15101272265)) (node (lf 3211553) (lf 15569600534) (lf 3211553) (lf 3211553)) (lf 837755296490520604))))) (node (node (node (node (node (lf 286739) (lf 981870486713860124) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 112157300195380) (lf 3959873587) (lf 3959873587)) (node (lf 2040025) (lf 137999044263958) (lf 2040025) (lf 2040025)) (node (lf 3211559) (lf 108863999754262) (lf 3211559) (lf 3211559))) (node (node (lf 7527046280383705464964) (lf 8265096193911231774748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 6493884492663606050824) (lf 6913024067) (lf 6913024067)) (node (lf 3408225) (lf 936853181466918944) (lf 3408225) (lf 3408225))) (node (node (lf 981886983751221386) (lf 1035930175722176552) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964745) (lf 8412670166292385923136) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 7305766411889671651336) (lf 15906480301) (lf 15906480301)) (node (lf 1116978478823964700) (lf 1044949473899970598) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 8412724220483030745172) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185305) (lf 693635708220522516) (lf 141303956185305) (lf 141303956185305)) (lf 1116992772206690358))) (node (node (node (lf 1597603) (lf 819740897712701468) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 15033172020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 137999044395034) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 747682203089240090) (lf 3375413) (lf 3375413))) (node (node (lf 11879456905) (lf 8486529180390187106332) (lf 11879456905) (lf 11879456905)) (node (lf 1153027620231119024) (lf 8486367067296275890234) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 693629111553441800) (lf 15906709733) (lf 15906709733)) (node (lf 3441003) (lf 7305658340891777351716) (lf 3441003) (lf 3441003))) (node (node (lf 990895282651873428) (lf 954875276826345512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15638143177) (lf 9150620994035402981440) (lf 15638143177) (lf 15638143177)) (node (lf 1007735) (lf 828743704692031500) (lf 1007735) (lf 1007735)) (node (lf 9329000488) (lf 1044939578966261808) (lf 9329000488) (lf 9329000488))) (node (node (lf 1333091880732508196) (lf 8265123224305089069100) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107586579) (lf 1026940568922259546) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 855765297221861396) (lf 2056429) (lf 2056429)) (lf 12483387450))) (node (node (node (lf 11074183301) (lf 8043600157037493141532) (lf 11074183301) (lf 11074183301)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 16443572256) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 972862187813290010) (lf 3375425) (lf 3375425))) (node (node (lf 46732801187861) (lf 94565113888808) (lf 46732801187861) (lf 46732801187861)) (node (lf 15369674947) (lf 8412670162993851039802) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266394310) (lf 127552475889672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785))) (node (node (lf 6510092321) (lf 15033172008) (lf 6510092321) (lf 6510092321)) (node (lf 981896882577490058) (lf 9150593976835685220424) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651)) (node (lf 1008900883859898412) (lf 127556637884486) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 11068532859376786243596) (lf 954863182198259764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916693) (lf 136354475212896) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 84665214124054) (lf 3187075) (lf 3187075)) (lf 116557561544788))) (node (node (node (lf 1663115) (lf 7379562406379015110684) (lf 1663115) (lf 1663115)) (node (lf 12953559197) (lf 8265060179407863906358) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 972874284790382640) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457357) (lf 891803990382395424) (lf 3457357) (lf 3457357))) (node (node (lf 12349243528) (lf 864791188308672552) (lf 12349243528) (lf 12349243528)) (node (lf 1026937276964864132) (lf 12483117114) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 61030076604459) (lf 1044926382142177288) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967089180) (lf 127554489237542) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 24741763391493) (lf 11543150636) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027432077) (lf 1008918473831350348) (lf 14027432077) (lf 14027432077)) (node (lf 2007253) (lf 1044925282898968588) (lf 2007253) (lf 2007253)) (node (lf 9329000500) (lf 1044953874094030918) (lf 9329000500) (lf 9329000500))) (node (node (lf 1450033) (lf 918839882200645684) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 137997836353544) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 891802890870751254) (lf 3195149) (lf 3195149)) (lf 1117019160485757030)))) (node (node (node (node (lf 1204357) (lf 85769020833820) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1117009263874179124) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 16844668950) (lf 16711885013) (lf 16711885013)) (node (lf 3457321) (lf 127556100014102) (lf 3457321) (lf 3457321))) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (node (lf 175926222913568) (lf 123157516910646) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 972886377069330464) (lf 3539297) (lf 3539297))) (node (node (lf 15944730714125) (lf 954868679756480552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477229061188665352) (lf 8265123235300205346880) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040902862) (lf 7674737322161552801800) (lf 16040902862) (lf 16040902862)) (node (lf 9060122664) (lf 127555160375338) (lf 9060122664) (lf 9060122664))) (node (node (lf 100617059360931) (lf 109962706092076) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085573321) (lf 123159530176596) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812360888) (lf 127553281114132) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 864793392096739386))) (node (node (node (lf 1409359877) (lf 981870486713958428) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 15301640244) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1130512368456482842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506485) (lf 909811792090497050) (lf 3506485) (lf 3506485))) (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 828747002958528520) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 101166075953188) (lf 3408241) (lf 3408241))) (node (node (lf 270363) (lf 13690830888) (lf 270363) (lf 270363)) (node (lf 8560262142083443769480) (lf 136352327729216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007715) (lf 693631310174011404) (lf 1007715) (lf 1007715)) (node (lf 94567060111404) (lf 7969930285327948841008) (lf 94567060111404) (lf 94567060111404))) (node (node (lf 1342104577746755618) (lf 9150593961442522431532) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 972858889278324756) (lf 2105565) (lf 2105565)) (lf 1026926277485690944))) (node (node (node (lf 1368199) (lf 819740901202378780) (lf 1368199) (lf 1368199)) (node (lf 11585104749883086422042) (lf 7822284278442500816950) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321423) (lf 138001058660388) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 972878684917268506) (lf 3522881) (lf 3522881))) (node (node (lf 14295408787) (lf 102258474123304) (lf 14295408787) (lf 14295408787)) (node (lf 15369674953) (lf 116560715481146) (lf 15369674953) (lf 15369674953)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 127555698196516) (lf 3219847) (lf 3219847))) (node (node (lf 2617548835) (lf 15435874344) (lf 2617548835) (lf 2617548835)) (node (lf 59928551710733) (lf 1035937872572366920) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056403) (lf 101164465258508) (lf 2056403) (lf 2056403)) (node (lf 11543830572) (lf 7674737351848366751806) (lf 11543830572) (lf 11543830572))) (node (node (lf 1062952877965025444) (lf 1035927976698888244) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 9003002018649834406036) (lf 136354743648356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326211) (lf 909811792090447894) (lf 3326211) (lf 3326211)) (lf 119856096428122))) (node (node (node (lf 1206988891270258692) (lf 864776897476165660) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441489) (lf 138002669437008) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424597) (lf 12348375072) (lf 3424597) (lf 3424597))) (node (node (lf 14497022088) (lf 1008906378532012072) (lf 14497022088) (lf 14497022088)) (node (lf 1468229558448218178) (lf 8265042170506912530496) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 893035) (lf 7010555456314998652936) (lf 893035) (lf 893035)) (node (lf 837755301926486044) (lf 7969786164642314584102) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 55528088969221) (lf 8264961094718503436332) (lf 55528088969221) (lf 55528088969221)) (node (lf 14027448523) (lf 9150611993433217990732) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 972854491231895564) (lf 7986798647) (lf 7986798647)) (node (lf 1138740) (lf 8191327260602071187536) (lf 1138740) (lf 1138740))) (node (node (lf 4362477609) (lf 1026926274868150324) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769417) (lf 1130500272620437512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 792724797103849494) (lf 3227925) (lf 3227925)) (lf 1106026)))) (node (node (node (node (lf 1204359) (lf 6715389547731715719196) (lf 1204359) (lf 1204359)) (node (lf 1387172460461703204) (lf 1035947767908483124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885001) (lf 138002265882646) (lf 16711885001) (lf 16711885001)) (node (lf 3244331) (lf 936859778536783894) (lf 3244331) (lf 3244331))) (node (node (lf 1695883) (lf 981870487788011548) (lf 1695883) (lf 1695883)) (node (lf 141300197744825) (lf 12214681654) (lf 141300197744825) (lf 141300197744825)) (node (lf 1035953273856082082) (lf 747672307484508168) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 127557308121120) (lf 3457381) (lf 3457381))) (node (node (lf 1279038238836817932) (lf 1035933474257109032) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490512009) (lf 119859653066816) (lf 13490512009) (lf 13490512009)) (node (lf 131407076245678) (lf 1044949471886704648) (lf 131407076245678) (lf 131407076245678)) (node (lf 112159246352424) (lf 891813893100847152) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 1035923583015338118) (lf 8486421102795223040044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322191048) (lf 126458065109076) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007723) (lf 6493947549655459119124) (lf 1007723) (lf 1007723)) (lf 954865384644313146))) (node (node (node (lf 2483200005) (lf 85769020932124) (lf 2483200005) (lf 2483200005)) (node (lf 1107986675685277862) (lf 16643981364) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853197) (lf 137999849668640) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 738675004102967322) (lf 3424567) (lf 3424567))) (node (node (lf 12013707411) (lf 10469851164) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 109963645616186) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 747672307484590088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539313) (lf 936838887815594020) (lf 3539313) (lf 3539313))) (node (node (lf 221207) (lf 116555346772008) (lf 221207) (lf 221207)) (node (lf 58829979623499) (lf 112163608428616) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 972854491231731724) (lf 811059) (lf 811059)) (node (lf 837764098019508268) (lf 1071984266475061296) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1026943867457142880) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 7674737328758622568468) (lf 1941693) (lf 1941693)) (lf 109960491778120))) (node (node (node (lf 145140366778372) (lf 7379535384781250838556) (lf 145140366778372) (lf 145140366778372)) (node (lf 9224227824150620029082) (lf 7527172402059630149686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 1044953871141240858) (lf 3227975) (lf 3227975))) (node (node (lf 14295408773) (lf 116553870114856) (lf 14295408773) (lf 14295408773)) (node (lf 14295867525) (lf 119859250413626) (lf 14295867525) (lf 14295867525)) (node (lf 136904835899593) (lf 7674584199774221926408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441021) (lf 1044946175230820388) (lf 3441021) (lf 3441021))) (node (node (lf 11208532131) (lf 819749693805723692) (lf 11208532131) (lf 11208532131)) (node (lf 1495254455284244492) (lf 136352864600136) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1728691) (lf 936825693675978764) (lf 1728691) (lf 1728691)) (node (lf 109960223064116) (lf 7969930293024530235454) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 8707709976289488437388) (lf 900822184887795764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967005383) (lf 137999045009434) (lf 14967005383) (lf 14967005383)) (node (lf 3547567) (lf 104457765650454) (lf 3547567) (lf 3547567)) (lf 1117015861950873696))) (node (node (node (lf 95118293082253) (lf 8265042150715703230492) (lf 95118293082253) (lf 95118293082253)) (node (lf 106115691405495) (lf 8486457137089800208438) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564942032) (lf 972881980969123902) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227993) (lf 972874282441244704) (lf 3227993) (lf 3227993))) (node (node (lf 102814874558611) (lf 1116992771199516712) (lf 102814874558611) (lf 102814874558611)) (node (lf 13893181639) (lf 109964048269376) (lf 13893181639) (lf 13893181639)) (node (lf 893029) (lf 7969786148149640167432) (lf 893029) (lf 893029)) (node (lf 954848891969896476) (lf 127555698212902) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 88255274378863047984037892) (lf 837764095804915756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 1117004865827848268) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 7305703363693911605260) (lf 2023655) (lf 2023655)) (node (lf 918834388870463542) (lf 1044957173836922968) (lf 918834388870463542) (lf 918834388870463542))) (node (node (lf 105564995961004) (lf 918844280247222324) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564368585) (lf 1130522262853320712) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 972868784883023894) (lf 3490077) (lf 3490077)) (lf 774704900767809564)))) (node (node (node (node (lf 1335435) (lf 8412490002516081475612) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 1026943867054456884) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 138004682096662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522861) (lf 127557308121110) (lf 3522861) (lf 3522861))) (node (node (lf 927837190414745734) (lf 8486511165991677591580) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 869299194305118384) (lf 7822284280641524072506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603345246266892324) (lf 909801896485765128) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3408231) (lf 130857453862944) (lf 3408231) (lf 3408231))) (node (node (lf 103914386186381) (lf 954873077803057192) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370640) (lf 1071984263790706696) (lf 202317522370640) (lf 202317522370640)) (node (lf 123154362794024) (lf 127555698294832) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 26940786663461) (lf 8265096202707324796972) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322158224) (lf 8486511200076538052698) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 7969687075554907602964) (lf 2056379) (lf 2056379)) (lf 1026922978950807610))) (node (node (node (lf 1122437) (lf 7084369465202851627036) (lf 1122437) (lf 1122437)) (node (lf 136902151184567) (lf 8043618185729653817398) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 138001460477984) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955))) (node (node (lf 945853788618653843) (lf 864785690750451752) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14295834819) (lf 918836585679126586) (lf 14295834819) (lf 14295834819)) (node (lf 131407143526567) (lf 909801896485847048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375481) (lf 7010555471708161441828) (lf 3375481) (lf 3375481))) (node (node (lf 778263) (lf 1026940568519524392) (lf 778263) (lf 778263)) (node (lf 120410282221763) (lf 116561655005256) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 693631311247785996) (lf 2007267) (lf 2007267)) (node (lf 954857688062918700) (lf 127556101013566) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 59926672416805) (lf 11543593004) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287650886656082) (lf 9150621011627589025888) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17249018049) (lf 1044957169273520148) (lf 17249018049) (lf 17249018049)) (lf 1008918476045942860))) (node (node (node (lf 13490069641) (lf 8412553052910864777244) (lf 13490069641) (lf 13490069641)) (node (lf 12953559227) (lf 900819988146356278) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315920) (lf 101166881923120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 936838887815544864) (lf 3457353) (lf 3457353))) (node (node (lf 12416360585) (lf 126450682724392) (lf 12416360585) (lf 12416360585)) (node (lf 954875284611940484) (lf 1026922976736215098) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1117020816129425608) (lf 828753600028393480) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 8781623046772594769956) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1008900880973856812) (lf 15235080355) (lf 15235080355)) (node (lf 15906480331) (lf 116561923440716) (lf 15906480331) (lf 15906480331)) (node (lf 958549) (lf 7010501415318493364236) (lf 958549) (lf 958549)) (node (lf 119856096297012) (lf 7969930297422576746566) (lf 119856096297012) (lf 119856096297012))) (node (node (lf 12819226791) (lf 1026922976333217844) (lf 12819226791) (lf 12819226791)) (node (lf 135254830153938) (lf 134699301388296) (lf 135254830153938) (lf 135254830153938)) (node (lf 3227913) (lf 118753161642006) (lf 3227913) (lf 3227913)) (lf 1035953267681312868))) (node (node (node (lf 112710479093893) (lf 9150485866255372320796) (lf 112710479093893) (lf 112710479093893)) (node (lf 105565935583414) (lf 8265123229802647207990) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 630578716099051528) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 114361557975072) (lf 3440987) (lf 3440987))) (node (node (lf 837755303000948874) (lf 954865381221548072) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8486430125394151096454) (lf 918839884214009920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 936849886690279432) (lf 7315693613) (lf 7315693613)) (node (lf 1008892087766876188) (lf 8191246172719034187814) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 125355869642914) (lf 864785693569187884) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 7674737324360576057356) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026920779659116598)) (node (node (lf 105564995944592) (lf 1026930672914726964) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 936825696562053132) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 891809487940616214) (lf 3244321) (lf 3244321)) (lf 864776894657396764))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1008892084880736284) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930389) (lf 16844587030) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 114361557975062) (lf 3260711) (lf 3260711))) (node (node (lf 7527046286980976582794) (lf 8412670146501176623132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024035) (lf 1044912088490803208) (lf 6913024035) (lf 6913024035)) (node (lf 3440993) (lf 127556100014112) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 102261695397928) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 954868681233039424) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307430383788) (lf 7674701293364533772296) (lf 130307430383788) (lf 130307430383788)) (node (lf 10470121500) (lf 1071984265803972646) (lf 10470121500) (lf 10470121500))) (node (node (lf 56628540153895) (lf 8265042159511796252716) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223437) (lf 8486511196778003169364) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 81366008119316) (lf 141303956185273) (lf 141303956185273)) (lf 1116992772475125814))) (node (node (node (lf 7158066364012550996100) (lf 837755296490618908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 1035953265466703924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 1130500273828397082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 84665214173210) (lf 3391797) (lf 3391797))) (node (node (lf 14026940553) (lf 1026906484061798428) (lf 14026940553) (lf 14026940553)) (node (lf 1153027620096901296) (lf 864793390150582330) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 6051225685288554807304) (lf 15638241445) (lf 15638241445)) (node (lf 3457387) (lf 7674593222366639472676) (lf 3457387) (lf 3457387))) (node (node (lf 990895282651873420) (lf 1008918473160097832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564270217) (lf 126456722931776) (lf 14564270217) (lf 14564270217)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (node (lf 136348502523944) (lf 7674737344151785357360) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 1333091880732508168) (lf 981879283881033772) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1745107) (lf 9150612001129799385178) (lf 1745107) (lf 1745107)) (node (lf 2056413) (lf 891794094777696276) (lf 2056413) (lf 2056413)) (lf 918839886428602432))) (node (node (node (lf 1220741) (lf 8264961085922410414108) (lf 1220741) (lf 1220741)) (node (lf 34638576050203) (lf 102266795671606) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 138004682096672) (lf 6510338139) (lf 6510338139)) (node (lf 3408193) (lf 7305703371390492999706) (lf 3408193) (lf 3408193))) (node (node (lf 46732801122309) (lf 1116987273641295912) (lf 46732801122309) (lf 46732801122309)) (node (lf 14295867593) (lf 8486457139288823463994) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266394278) (lf 1071931485487104008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506553) (lf 1044931881579446308) (lf 3506553) (lf 3506553))) (node (node (lf 53330676293661) (lf 125351439925288) (lf 53330676293661) (lf 53330676293661)) (node (lf 981897982089117834) (lf 123158724870216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 7674539165976971395084) (lf 2023635) (lf 2023635)) (node (lf 1026915282100977708) (lf 999913478834339920) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 97318390243469) (lf 981884780365135924) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836821) (lf 126459138850916) (lf 14832836821) (lf 14832836821)) (node (lf 3195139) (lf 101165404733462) (lf 3195139) (lf 3195139)) (lf 1117009264881107028))) (node (node (node (lf 1155085) (lf 8043645193033766928412) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 8412634131997808754742) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 127555160989744) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490125) (lf 936839987327189024) (lf 3490125) (lf 3490125))) (node (node (lf 14496727176) (lf 900819985864507432) (lf 14496727176) (lf 14496727176)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 792708304429465608) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 85771235524636) (lf 828759099599880230) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 55528357437477) (lf 7084369473998944649260) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832738445) (lf 9150593979034708475980) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 1044926382410612748) (lf 2023543) (lf 2023543)) (node (lf 136348502523956) (lf 1071984267951456326) (lf 136348502523956) (lf 136348502523956))) (node (node (lf 35737416605737) (lf 954868679756480564) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 936838887815544854) (lf 3244301) (lf 3244301)) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 1116978477548240924) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 14227767348) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 12349038614) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522857) (lf 936857579513495574) (lf 3522857) (lf 3522857))) (node (node (lf 1433745) (lf 8265123215508996046876) (lf 1433745) (lf 1433745)) (node (lf 106115691421881) (lf 1026920777712959542) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 693629111150755848) (lf 15369789603) (lf 15369789603)) (node (lf 3162467) (lf 127556636950560) (lf 3162467) (lf 3162467))) (node (node (lf 18143888187405) (lf 981890277923356712) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477229061658451976) (lf 8412697187890150195264) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040902830) (lf 1044943974328483848) (lf 16040902830) (lf 16040902830)) (node (lf 9328558120) (lf 909831583300042794) (lf 9328558120) (lf 9328558120))) (node (node (lf 127005875298467) (lf 7822338316140471222316) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556937) (lf 1026937270387376212) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445854497302812229816) (lf 6051225691885624573972) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 864793392365174842))) (node (node (node (lf 2483101701) (lf 1008892084880834588) (lf 2483101701) (lf 2483101701)) (node (lf 855785096552530086) (lf 15435874356) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224362949183415074970) (lf 1130514567479771162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 936833390257373210) (lf 3522869) (lf 3522869))) (node (node (lf 1812111379) (lf 9150620974244193681436) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 8043681238323460374586) (lf 1728707) (lf 1728707)) (node (lf 61029808136231) (lf 7010456377123196321800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 855774093314965540) (lf 3457393) (lf 3457393))) (node (node (lf 270359) (lf 981901273039798312) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 76967961608204) (lf 1007699) (lf 1007699)) (node (lf 94567328546860) (lf 8191327243009885143088) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 1342130966025822242) (lf 123156845821996) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1794259) (lf 1117012562409242714) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 7674584206371291693076) (lf 2105533) (lf 2105533)) (lf 105562445267008))) (node (node (node (lf 1630343) (lf 9150404801462079504412) (lf 1630343) (lf 1630343)) (node (lf 103916399648923) (lf 8265006136212335362102) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070927) (lf 936838890701586468) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 105557411659816) (lf 117108525670547) (lf 117108525670547)) (node (lf 14295834757) (lf 8265123232001670463546) (lf 14295834757) (lf 14295834757)) (node (lf 136904835916005) (lf 7010501413119470108680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375485) (lf 1044939578160955428) (lf 3375485) (lf 3375485))) (node (node (lf 2885984291) (lf 136347495776296) (lf 2885984291) (lf 2885984291)) (node (lf 1495254455284244554) (lf 126457259802696) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 2056371) (lf 855760899175350284) (lf 2056371) (lf 2056371)) (node (lf 100064618266676) (lf 7969885257028256448574) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 1062946280693858444) (lf 100062672109620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967054547) (lf 15435907174) (lf 14967054547) (lf 14967054547)) (node (lf 3449251) (lf 936833390257324054) (lf 3449251) (lf 3449251)) (lf 14630838362))) (node (node (node (lf 1207006483456303108) (lf 9150449837458353291292) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 4362592315) (lf 8043735279319965663286) (lf 4362592315) (lf 4362592315)) (node (lf 9445746397716005191888) (lf 16846225592) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473749) (lf 108856349114400) (lf 3473749) (lf 3473749))) (node (node (lf 118759605043336) (lf 1026920777309929512) (lf 118759605043336) (lf 118759605043336)) (node (lf 179227241021511) (lf 8412616123096857378880) (lf 179227241021511) (lf 179227241021511)) (node (lf 7315742821) (lf 7305703361494888349704) (lf 7315742821) (lf 7315742821)) (node (lf 864776899690758172) (lf 1044931881713664038) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 29140078338053) (lf 8412535047308448284716) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027448519) (lf 125358016593996) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 127552744407052) (lf 16712130791) (lf 16712130791)) (node (lf 837769595577647158) (lf 1044953874765119568) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 1369129474381414440) (lf 1035933474257109044) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1549291054346960968) (lf 138001058430984) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326231) (lf 101166210138134) (lf 3326231) (lf 3326231)) (lf 1138794)))) (node (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 1335431) (lf 1335431)) (node (lf 1387172460461703188) (lf 119853881704500) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 138003608223766) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 127556905418774) (lf 3309867) (lf 3309867))) (node (node (lf 1433735) (lf 9150566931048665137180) (lf 1433735) (lf 1433735)) (node (lf 141300197744817) (lf 136351656640566) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 792708304429301768) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 999917870841004064) (lf 3506533) (lf 3506533))) (node (node (lf 1279039888305586188) (lf 105560230330408) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 128107132035271) (lf 8412724209487914467392) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407076245678) (lf 8781587002582412951560) (lf 131407076245678) (lf 131407076245678)) (node (lf 116557292929064) (lf 909828291610361904) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 1035927981061849222) (lf 918828889097732140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8265082710607389065360) (lf 14227947604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707)) (lf 954865384912748602))) (node (node (node (lf 9463472261) (lf 1116978477548339228) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974287311014) (lf 7084387493895012302902) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832853149) (lf 16844668960) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 6493992588950267789338) (lf 3522871) (lf 3522871))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 7822338323837052616762) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 792708304429383688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359091) (lf 972867685371428900) (lf 3359091) (lf 3359091))) (node (node (lf 516123) (lf 1117009263874179112) (lf 516123) (lf 516123)) (node (lf 1486237360156401730) (lf 8265096218100487585864) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 679987) (lf 127552744243212) (lf 679987) (lf 679987)) (node (lf 864785695515344940) (lf 891817192172601406) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 1044949472692011028) (lf 1810621) (lf 1810621)) (lf 13422878792))) (node (node (node (lf 1188989886728839172) (lf 7822257242551085383708) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1126004373065261210) (lf 7822320307239519846454) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332690018337) (lf 138001058676774) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 747687700647411744) (lf 3293511) (lf 3293511))) (node (node (lf 117108525670533) (lf 119852807651368) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369609349) (lf 8412724206189379584058) (lf 15369609349) (lf 15369609349)) (node (lf 1117020816129425608) (lf 7969732104954111623176) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473789) (lf 7969930278730879074340) (lf 3473789) (lf 3473789))) (node (node (lf 12013838499) (lf 864785690750517292) (lf 12013838499) (lf 12013838499)) (node (lf 14027432139) (lf 8265096220299510841420) (lf 14027432139) (lf 14027432139)) (node (lf 9224480056518695862450) (lf 972854491231813644) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112159246352436) (lf 8781650082664010203198) (lf 112159246352436) (lf 112159246352436))) (node (node (lf 11879702695) (lf 954865381221548084) (lf 11879702695) (lf 11879702695)) (node (lf 16577716423) (lf 137999850315814) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 108856349032470) (lf 3383707) (lf 3383707)) (lf 1117015862219309152))) (node (node (node (lf 112710479126669) (lf 8412616103305648078876) (lf 112710479126669) (lf 112710479126669)) (node (lf 106115691405487) (lf 954863183674900534) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564909264) (lf 1103500669920936016) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277145) (lf 127555160375328) (lf 3277145) (lf 3277145))) (node (node (lf 120407060603027) (lf 12214255656) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503794375) (lf 7822338327135587500096) (lf 15503794375) (lf 15503794375)) (node (lf 893005) (lf 1044931879700398088) (lf 893005) (lf 893005)) (node (lf 954848892238331932) (lf 1044939578295173158) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 13691076684) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 7969786150348663422988) (lf 16577781943) (lf 16577781943)) (node (lf 954863185889493046) (lf 1071984269159415896) (lf 954863185889493046) (lf 954863185889493046))) (node (node (lf 97318457409680) (lf 954873077803057204) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885013) (lf 138004279656456) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 127554489204758) (lf 3522845) (lf 3522845)) (lf 85765396955164)))) (node (node (node (node (lf 1597579) (lf 774704904928591900) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 137999044313114) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211569) (lf 999917870841004054) (lf 3211569) (lf 3211569))) (node (node (lf 9731940489) (lf 1008892085552283676) (lf 9731940489) (lf 9731940489)) (node (lf 9445602264933595545776) (lf 8043645209526441345082) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241507) (lf 936823494652641288) (lf 15638241507) (lf 15638241507)) (node (lf 3457383) (lf 747687700915863588) (lf 3457383) (lf 3457383))) (node (node (lf 103914386137229) (lf 1035937872303685672) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564335817) (lf 1026926275271098432) (lf 14564335817) (lf 14564335817)) (node (lf 202317522370608) (lf 666609712141336588) (lf 202317522370608) (lf 202317522370608)) (node (lf 125353386082344) (lf 1071957878195994672) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 22542605918217) (lf 954857686116761644) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229187940496) (lf 1008926170412744794) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 1044919785877618708) (lf 1007725) (lf 1007725)) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 7379517370382741323804) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 8264979114614571089974) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 134703462531104) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 7969741122048971030554) (lf 3506491) (lf 3506491))) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 15369576643) (lf 112162668904506) (lf 15369576643) (lf 15369576643)) (node (lf 127008828350631) (lf 936823494652723208) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 7305703376888051138596) (lf 3408249) (lf 3408249))) (node (node (lf 778303) (lf 119853881704488) (lf 778303) (lf 778303)) (node (lf 8043708269824413548682) (lf 8265123239698251857992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 6493947545257412608012) (lf 2007251) (lf 2007251)) (node (lf 954857688331354156) (lf 936857586492899398) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 59926672416781) (lf 136350985551916) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486623764) (lf 126458870415456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248821441) (lf 1071984264596013076) (lf 17248821441) (lf 17248821441)) (lf 1026932874287022156))) (node (node (node (lf 900799099506311300) (lf 837755299711893532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685107373) (lf 9150485880549023481910) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315872) (lf 138001058758704) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 127554354970656) (lf 3162443) (lf 3162443))) (node (node (lf 14563844233) (lf 136347495333928) (lf 14563844233) (lf 14563844233)) (node (lf 1026932878649868420) (lf 9150611983537613340730) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136355080093896) (lf 7305658325498614562824) (lf 136355080093896) (lf 136355080093896)) (node (lf 85770966990876) (lf 1071984265669754916) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 1017911383462019235) (lf 1026915279751774252) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13758980237) (lf 8486484170782192386124) (lf 13758980237) (lf 13758980237)) (node (lf 958517) (lf 7453223273088327909388) (lf 958517) (lf 958517)) (node (lf 123154631229492) (lf 8191291226307494019142) (lf 123154631229492) (lf 123154631229492))) (node (node (lf 16040452263) (lf 1116994970222805044) (lf 16040452263) (lf 16040452263)) (node (lf 135254427451590) (lf 74775045259272) (lf 135254427451590) (lf 135254427451590)) (node (lf 3260681) (lf 90162772344854) (lf 3260681) (lf 3260681)) (lf 1117018061242564708))) (node (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 105565935583406) (lf 8412697182392592056374) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181475939) (lf 630578716770140168) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 118759604551712) (lf 3473755) (lf 3473755))) (node (node (lf 981870491076804746) (lf 981886979388424232) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 972878683709308936) (lf 7315497005) (lf 7315497005)) (node (lf 1035913685262712860) (lf 1044943976341749798) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1026915284114751620) (lf 9150449846254446313516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 8486484175180238897236) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 1044943974596919308) (lf 206716307161204) (lf 206716307161204)) (lf 1035927978913873974)) (node (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 1130488178797658132) (lf 1843417) (lf 1843417)) (node (lf 3277089) (lf 936845484885409814) (lf 3277089) (lf 3277089)) (lf 900805692213231644))))))
set_option maxRecDepth 524288 in
private def p31136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c5eb82390b5216940b08163137a07340e980a10bad2ffe1018c370496068c7fd4bd78b2609ac1158c371882068c0cf81d918a92f567c980e48c771b4c31d47ed894e060233dc1d904fd180e30b86830bd1175e0eb81fa8a77018405081c70c0508863608648820316a42d38bd50202049445a8bff0a76153451980c518be2e5a080c9510bae2f5454a822100c6168c2d49045208e09ac15187ed0b4e166c2ce8101201604ac010800d014231246058187179e19ec6048a33033e05ac5f08bcb1836134402f42218b4616a4822904704d60a8c15087ed043e0884805802117ae31260eb819297af16a42d380630b361674080812b0b262f5c1208a330cf62f4c6248163137a01fc5bb84f7202715fc7d8c5a10d7e1b4c3684c47842a0694615c62b0c1b1ac43064c05818a2e5a5eacf930bae41148238c05017e30ac1208a9517aa3ec42eb8205044228cc5e98c47042d174e2e9867098d7075c809439f873e117a2ebc5d71f61317e1fc83cc98af1674149827c8baf175c54a467b80c6166c2ce8105020216a42d38021001a02cc0bd81c7025518e6369867a8baf08142c9863917a615642b585d68c730814519855f209e2cac4a885930b3a092c31c86dd0c4a0904635828303ba07645198c5718be067410a504f92a2164c8288205209d41464a88593139e080c827c24b0c8b18e436e8645209b07b41444ff99ff218e2360c6c30d81412e11d82a08cd71b4c33550498abe080c10b5045850a41147d850478b3a2a9c822ca9504da2caa7fdc2891ff618e2636c203042930d6031859b0b3a02cc08c810286e70dcc28944c191920794260816d183a30d462b819d034231345f78c6f201e40c463644c1986a153c2a1859d03c20a0c11a81e10a1e150c2a684c107c60dfc28945c5813e1712821c1e10a253e4e059900a986b3e4c0f28c34a08305540bd4c418b3a310261bc55f186d40e62ce8241047e09f2620c283047609fa60acc41025e305261bc2032071307e60f8c05025a301a606cc37025e3032308c6cb0c213e4e2ce88c912ee0674820897304fa081412089bf12ca15642b58f92a08308ec0f68980a07f06740d08be6a07b17f481dc6bb0bb930be0d08c2e986b05b4605812f186940e610a8fe9049540de36e8638a06b157c7c9c215188f3ffc2bf4c1f825e04d460f4c2f805a014a2f2c6cd0bc9195e2cd8c21185e12bc7ec8c2c8c1314e42d08f930d6d180e02080808b971b3430945c580c200dc040405786da311a001c6030c1217142e585d90cae000c02b46558d761952819c1530315311e030859b188d40c601d832a98db146463650258d9a187a311c5cb0c45257e28c8c308007000c176416d83ba16a42d1859d204905a60b5896482cb05940b6816912bd40be0ee804d0456064a816c59d0356242a815c31105bd40a6115827ca04f07940e65025850609fc11582a69f7b3ef4301502383ba08d2810c6cb0c05407e2d485a503a119463658650a01f16a42d1859d201d40762ce859b2037018c0804fbd8d9617622f5c6cd0bd5311e1ac83428d4701947de41838da61a8a0bec17d001e060a60ecc47025e307280cc59d202f023c1415015809a0774809c1550325404602681dd02aa0652357c51f0ba31744357500f811e0294153827ea01b0044012817a9f3f00f47cf46cf8d9e1682805c59d0b36402603181048c6f15e411d8209046517562ea86368baf092c31c85d70d7a15fa7f4cfe90c71401e2b283f70b1d40160ad815d0aad01de132844300ed174e2e986c6a00715a42be500181e604427ffc6bf0c4f1b4c31345cf8d82173c32482889fdf16842308fef0da13ff60ac80269ff7175c3224ff98bae19141454ff7851608947fac6450c631b743184ff3830e3c0a7f8c66b1fdf1b4c3424fed828e0a2a7f5c565074e0fe422080d307993fa636e86249fcf085c7dfc5a11f7e18a2336c6c30cd918fe340868b0c7d19e636e867884af167412b4fe58be63f8e361862880ef01dc0934fe184ca16e27efc45d073f1b043618686872b0e54048839e9fbb003401182dc9fb7055c7ea4fd980ca0dd415983469faf16ec27042598b3a097c12c4fd58b3a09627e9c09108a13f462b885909f9f098c2dc4fcd8602343a7e5c04f0aea0bf27e4c04f06ea12e617e84b30972155a7e3c0950132009a7e2c4f51f87156c24e8fc18b421a4c7dfc6c30da905660ab81590aad0f6e2ba83db009e0dd417e4fbd86ee0d1a7ddc5710b153ee61bf809c9f6f10ec1b54fb58a8a15441ee4fb38ade1642554c97f04be2aa2195c04b0656017a7d8c59d15c93ebe02580a500bd3eb6025832900bd3eae0ed851487c30f842a383da9f53168c2d384789f4f11a423285b89f4b0dc42284fa387ba0f6c2ba8fa0867f0194156833e9f430dbc027831105560bf27cfc04b014e0c8c02f433f86ae0db419f4f9d8b420a2436886d30c8d3e6e22182670b713e6622185b89f2f165c19a84f108323e562d086791f271b743674f918ab215fc24d8f8f8d7e1a4636986909f1b168430d86b10dad3e2e2a6853f0a0a3e2621d85b88727165c19a841e871b0e341c9809c9f0f02ec07f4f858ab20fb42c145818ab215ac2c043ab87560eb40134f8389f207ac2914f818b32081413682489eff13dc1a74f7d83d613e40e14f7b830e06922bec5590af93de61c2838916cd) (ReplayFast.packedGroup 6 0x30b61d78431089210a22e5c5e50b9630b283fc1f720fb026c1cc507b892a155a15ac2b7056a155a83cc2b105b941de1b782fca0eb0e8c20c4fbd829a311c7de8188a0e702a40fd507186260bf2837c2990b7141b67fa8288a0d709fc140826120c941a60548398a0cf10fc2dc5065840e3f52082c1d90209418602482dca0bf0ac4170504f86fe3e4a7dcc1e11f7140c619083988657029c195502d887e0f32812c1a10056014a803c2df004a06027e8c2150c4e191c1444fcd82b206027e4c589095a137a716d0370d9d376601282de9b9b3764716812f1b993eee233839c9bb304b46ec4fb39fb605ea7c9c1e10a293e1e00b817a9eff06c4042453985560bf20e7c5390c49072e0e785b50395376609a8dd89b533f0424d4c37894e0b82616c06d000206ba152c2a50bcd1b762d0864d05150ac615886db855e155a36cc1e105011b5e368868908b91b5633386d08da70e8c1de42378af208e2117c22f0a9208da25cc04f09710f6e1ed83dc8d9b0acc7e446cb8ac23eea361c5611fa11aee2cc8c368d6f01140bd46b1860e3f32274c59509d1139e2ca84e6883b165c20e44198b2e1062354c3871efd08662af8218842f157c10b421b8abe086a1e1c55d07850f062ae83c0877f15741df42158abe08522bfc5590afd09262cc8248883f165c20f441b8b2e106a126c5990499092e2cc824a8b0715642c143bd8aba0ef224ec55b093912662ad84988937156c24d46938ac230b231ac6c30c691a2e36186928ceb1b4c35b46638da6198a2f8c6d30be1172635d85c88cbf1aec33a45ed8d7617b2244c6cb0911170e36585c28c9f1b2c32f464d8c9e1932320c64f0c8118be327862e8c3b193c30e460f8c9e183a2fbc64f0bed1a2634586888d031a2c34046718d1619c2333c68b0ccd17d634585f48d4f1ac4353469f8d621a7a332c6b10cc91976358865c8d2b1ac434a45398dba14e2350c6dd0d411a6e36e869a8cef1aa433b45ff8d5217fa2e3c6cd0b8d180636686008b431b6c2d046d18db2168235bc6d10b411a3e36b85a08b9b1b542d045398d6e14e2244c68f0911001e2e680068b93172400345c78b8e001a2e1c5c3000d31260268c4898db157c6364d538ae2401a694c5611f6502260308088810b018404244ab8ac612aa0c9c04d03250d060328340868b01941a2419b809a066a0cbc04d032d06560268194833301340cc42558b3a09522c5c5610b150f362b283cc8857166c215442d8b3610b2217c59b085d10a62cd842885fb013c17e408380c2020a040c0610101021e030808680bf012c02f458d8ac216322c8c5610b21163e2b0858e84b7167412d42538b3a094a62fc0631f0d03fe03180fe81fb018c07e410380c6040a621c03b1f5d3106053903097f3000c5fc4bf580062fd25f9c00317e52fc60018bf097db000c5f64beb80062faa5f4c00317d12f9e0018be697cb000c5f24be180062f825ecc00317b12f8e0018be2987b0d941cc461b8b8216e2091c62b0d62186a090c1230b6e0482618c505039930b62008fba984f309c08581091a51309e6a9810d1b51184e8128612984b129c16f45dd88a20ebc21742a58d761774029429d854a16bc14e4c21837600cc0364c1f800606d45f54c1783a6305605081fa981b00848054c0780460b8a5f7c00317dd2fde0eb81f692bf05540c048c385ee0f7a32bc00317ed0d1e025803b00bd0416054810186e2027202bc1db03f5000e608800303ba303402b8c1f180e0ddc8324057981a257c001c59b0b3a30340328003020a008c1a38377180d000e82f8c251866417c6138c210342166c6068fd9185a0cbc080854b0a86305460e84cd0cae40b44619033203e000c02b83031861305660881e118bd303660b8c1d20be040460684e51829305e60881e11f25301e603812f027a310a603cc070266305a619d0611823419c608812f1879257e1bc859b1fb201942a1859d0a9a41a4620905f1866309c1b6895e86f30de48275069820a008c1a3837707c5419e09d8131180d41962d485a70b3616748324f939f26144a832c063203a041400a80b3013a028409546b58d6a193c326828c9f270dfc7c9434380ca0d0a831c0a1013941862a785430b3a076413f8283052608d282fc0f1183d41761fd8478a0b7028482a505980ca0d1a82bc2a905d5415602681d701391a0e03286829883019462050538122026c0fb505186fe413e0ef8512a08f00ac03850458a1622c2817c09103f540a681d86149f27150c2a6837d07c531ae0d984c098bf0de42894c5583d207ac48d46b98da61ae429c4c47833e00bc0294621a0761882620c59b0d070ab41a341f3836207ca32cc1d90505185e34186168c87190c32c4c35a03a307a605c59d20513026110828c97ff05548174bd7808a41025eac06d00aa18a681d85e68baf01346354593a01602cc09542878b5216940e941018202307c0288bd5047e08ec4a8859d15ca2cac5198bd30abe080c1438593042e085405f81a301ce0a341f2864d0b06193c3644593850e25440808c1f00a22f5411d8b2b146608fc5e9855f0b52169431786290c9e1b0c3648649051a07940f38583137a0f940e88c3501cd0a1e2c989510202307c0288bd50b3a2b9411d8b2b14662ffc2a7854317ae08e40c282030abe0a1c62389510202307c0288bd50b3a2b9411d8a330a9e)) (q (ReplayFast.packedGroup 6 0x45fe27585030f4244543ce4c279a961bb4131806500c2072c0e981e5052613ac69187650f42309c272851e8ea709043f9876f017e364c35f86270ea645de10082169a9745fc0b08d4b017e1d4c10082190c5e1b246c94d4b80c2018c090471b84821fcc38d8d4b0edd44ee0308063219f1104720c0d30251369613291469b2715ac2bf4d738aea230a6aec4f30f41352e388856b0ea6350e0b18d3f840240d269dc439219d1f0603587c09a733f8c6364d2d9a5a34ec10f8d428ecb018403191771b311d768c5824a8eb706dc0d98d728e4b3efc636471b84821fcc3ad871b0eba1c942cc81b11b4a1d9469180f322b63b8c8c687788ecb16648c686ea8e4b06ac3928d3902c61d9269cc7830f7a15ac77187d30afa1d94667c6bf0c4e31b23aec1b100160074667913b0eba05ec69c4ccf812606c4045806100c634f48be8e35037607dc720475d80c2018c0db81b31a7d1d466ae81b51d791c6e12087f30eb61c6c37586e18dc21b9c2b58163225231b238dcd4b053209043f9875b0ea2364c0d8800b003a05ec14c828f0126064c8ad80dd1dc61de438d8ccf0eb91d460d8800b003a05ec0798d390b3206c46d2918f231a1d428c7c1b11b4a080c0b187250356308a8c6c56b216d462e31e8da18d8215fa6c9cd2303561fba6a5c5bf0362024c04581f705060a8a691cd931a46042c0868da09a47364c0308d230212352a89ac0930506304285bc55920251f361f984788f7b1f3438047bb8ab20fa436885cd0ce242da3dcc4f30f811d6e13280950126004c0308063228e04840938077017e034c21b8759209218b431786710eb61ef43dc91830f751d6e2cc855923151d662cc85590ebe1d643ad875d09fe44d2757c5970b413a8e19a84e6999f058c69c8e9f048e3a8c66781a11d793a7e7578ddf043e3a7a8c5c4ff0b41462619a8418a3070e8c1df4f0f877e0e8c3bc4ee380ca018c21991829b0f30b43bc4d859b0a347c0858d869bf306ac19a8f0f1bf2087c7715187877e085c8c2c62f0ce534e603080631a7238d40da8e36a3070ea4217518184ca01840318126a2ff0994030806303a616cc093517d801645ee00e817a9b8738cc10f8dc2a2f3087c647819f1b8545de6c8821f1b0a37040878d2ca2eb111420d4e2583f6072a6c8c06100c638946c8810f1a7545ce3478e2d8ba21472611c59900c609346118e2ca2e31abc347516f848244f2713c68f0d2a12626c9c06100c634f4713810f1b2545b60e88093011607ea8b5c48b0aad45a60059167803a0602274d0a509d1459627684f70f811f3607987cca2c7166433a515d80ca1d0461687449b4b13b427c8748849316641244d9980c2018c693cd271b31353e2b5915c9a4f349c6d2810d1a9d36666cc8e28a25318bc894516187460fa42c0915f8d7e19ac1de515d844a15f42ea86c8a2b7006c00580d8a2b3190412551578d8e16028aac4f30f05454e1ce836aa2a3080c7f3514f8036002c2b280d8a29b0194031914b875e10ba3dec7bd07d21ee23e9c7c507d21f4a8a4c77707d21dea8a3c06100c6451621e8126a2870e8c82491418c5a19c41e0513f8ba60efa89ec5710b1d351e08781091a8d44ee0d891398126022c0fb51378ba21a3a89ac3e9074642e685c85cca267434c1de51318b2e19d2897c5590afa1afc896c6910cea14b424d512b8ae210142de858ea2531b242bf4d999b32043c6a14d278212042c6935127821a355a892c1d72239448e0218084a2430e9c1ee83df06f641c288fc55f0c4e19d40e0821a849313cc0d586cf206e092288ec1550329170e0a685c2a0e30aac838511b855212bc1785119886a42ba876c4f521d9445e1d1841a9f1f12747c7857e856f0ec41eb82b70aad445623f849aa227018c7ea51119f621602887c1eb1f39443628f910b8ba21b12884c04f07c1180e0da806d0c0606b2883c6890da144160ee8192a20707641405029a05206b2880c15303591fb602487eca1ff012401350fd892215dc2ab461383de184c0d641af829e06cc0d750fb813602440ca800f00bd437e1ba90dea1f309ac12941fd8392028404241f583fa023c0fa50f79fc6192287ac27521e7081c12950f1888601fc09550ef854e041423c50ed88fa126a875c41321d310f423950e7816603f2872c4d50d25438e1fb90d0a1c3157434750df85660bf2330c55f0d1d0b96330835285b70b6c00882e4a1bb1a3c2e88522a1b7028c04250d980860d7c86bc2ad05b94356100862f0429434e33886d0a1a310cc1d483cc8a6719ac34884990a660ef2867c3a707e60f32866c4f70b99432e2bc83e2a19315442558049055e0b72863c3a7079943162bc8232a18717d436846618d421982860c57907f20f7285fc1ff042d42f62478026a17719c4363857ca17319b41df50b78d820efc294857ca16b123c2468026a1670ea421450b181f242be1d7842aa15b097c2dc50ab84420a2a854c3f308e5429e06983cca14b1a9c34750a381c20492850c5a10a4a15f284fc6cf040640dc126509d8cca19fa84dc203049942667d8857ca12f051c08950958746107a849c00d02f501de221807704ca02740308126a12310d4217508f8086020a846c0450301422e2f28652a113158c0c05087887a04aa842c0370105420e22783af085111de2118c5e88e311dc2d68470a10302947d6c03d1f59) (ReplayFast.packedGroup 6 0x337c75281a31dd13fde027804d00960c041838cde839f073c10a47dd8efa061c3ee4cf5833a067c67a4fcfa1da3e6661382149de302640278ef09e5f15c4787c04f074e0f7a778c3df075e1142775d0731e5d132e28984ca9dc310148848099009e11442b883af07bd33de0ce8cf69cdb099c8784e49886e03e40924e458c4e085a721c44108860b72720c097011a07ea71ec4370b7138ee8c290489b8b06840cf8eba9b87013c0268da3891613226cbc1a11e29365600480170301364604c808d0739363e09a81371fed361e7fa828a9ad315442aa815e9abb081c12f82549a9705340c5437d86fa0bf26a0ce77034239aa211c423201134b680281929a4b09847cc4ca987620aec2ab433b886a0cec8414c29813e017a611d0ab0b05303e08d90e6980f0fec2379109071919fe353867e8fe7097487a47d38096039a3e0c6bf0d2212623dec59d04ba16e23dcc4ff069d1ed61d3879f8af2155a3cdc5bf1f9d1e0e23f84988eef15e438087768ef714a429591868ef310f423a4777875e10a486f83e28eeb1dd434a849b0a4e14d42bf8fff04311dd631586c504321dc6295857e8edf16d42d98127024a00fc042475d8cce1a5a3acc4ab0092435a3a4c4ff00d61d16347866506a91b562bc83d88d531b5435447418a16120c273473f84ce141403f81d08e6b0afc16880268e670034603472f88124342392c04301111c462af87248dc3061c77a451189160bdc264417f82c2157c0bf4273817e08620bfc5cd1fc60852009c01302fe1e8c123876f0ad615fc2ac87351aba018c35f8675181e04d4614417f80261dbc12385bd0dc209cc2b8858d02fe1e7c39a80950126022c032871103ee07a40c38eeb1dc21e8428884e51de105fe3cd8735012a024c045800b003a134c26787110f2207dc1ce879d02fe07a40b383891d8509ce2de824700ed004e00982730fe518262b684830c111bae23e855b0c111b8e200913c8dc3024c00e819284e7091c89541c1a20e117a03bc3fd2279004e12380650dc601dc00981c10dd61dec1398d870eee45542ac859901e60e8c3678679083603cc0318783035604f46e242739dc61de407980631c8606ac3c141c18dc601dc12380130dc21fbc0d584f3040a01846118d69021639b2009cda50ef61cbc00941218ce20ef203bc6e300c2018c1398077024206e613290ce824309cc38340778e6601dc229801280ef091c399856b0ab2166403086f707d21b9c2be86bf0c4e19d463681c1037235a2009c2050ab2166404a8093002601840318265024e048403b8437017e1d6410b862f0b421cee27f87b88e67114c2ac859900c2018c8aa86eb04ca1cbc8a487770da219c40938121086e02fc787472f84ca44ea139c6e30ab21664123872f04e645543bb85a11dc617dc3bc80f30e66018403183f91a92391403581b5036e1dd47248e39058e310c076473387ca0fb43b882c70eea01ac08a80bf01d109ce12386e30ad6114c2ac859909f219d435f857d07da1ccc102827304911cce083806100c61f4c3da8ee30f7a0b1c3e08d408e5f1b8c2ac859907d21cbc2b5857d0d7e13e433a472f87d215648aa871b8cea1bb635f85828dc7091c39986ed0dc51c0620183dc8dc71cfc38086e300c2006c00580630e5e03640628da31b2e042c69247018ad636943a287010746453c21b87408e030fa48af857c8ddb1ccc123809300c200740318ee30e82064c38086ed0e6608142b5806301e6371c71e821f0eb91c067718741040a15642cc8063088210fc371873b01e61d246e38e3d0b42087c8ac46ed8dc609947204247a26a09043f9871b0dda1c0439982050126002c00e806303261c2c6968d4b0dc6363c6c8828f02f61cbc12380bf01ba456c10b8ee30c4a1d0481b80f30496370c8bc8e3b034632a26c8c2050ad616646c887450b7e365485b514f80ca018c1d083a3085e1d026cac06500c2007c00584eb0e9216e439d85650ac60dac1c782e09b2315ac04a808b00ca0184229918d09d61d2439d836b1b221cfc1f4914e9b230b1c1ce4d8f840a15ac2cc8d8f0e7e10fc39d8749216d363e371870b0016007403183b922b6453c1f4915d02f61cbc07980c51b2236540ce8d8ea29f1cbc0629013842e373631786c90af9352e399856b04ca369489d87450e7e0fa42be86bf0cd601840318127024210dc05f91830e8134b6049801d03261c0439980950026018c14d82930532352c69686e300ee366639d874989e21d22696c4eb00ca01840318107048e453c8ad85b91dc610fc3a0873b01e634b41a68dcc9a971c040498299052600740c98733040a16646a586e3048e02fc2ac85cd1fc6085c3974d4b80c2018c6d2913b02421d1439f878b817e1eea380c78b0e0215ac2cc85591a9613ac8094d4b84c60184005801d0ecb06040e947018ad6352c049801d03260a4c14d826300c2018c2b185030b721d9409082470e011d962b585991b32456c21f87648e03166438084ed216d36662b58599012a024c009806300ee1d968b290b6848f348c6cc82470ec9352e1318d2f80c207440e5850322d1309e34a862a8ddb09043f9876f0ad61bb43a9c6bf0afd1bb638d87350ea609043f9876f1a961bb4131856b0126018400e80630d22064c388857f0d8a18342e88c2702c245fc0e881e5052606946cc8765043e3614084810d1a5d))) (q (q (ReplayFast.packedGroup 6 0x11b6038846d009611a41818cb908b20ffc3ec446d809e3cfc025804f19f636dc73c446980e2111488444658afe047e7ff821682370c141818f6e80e30bfc64587e5023601c42348efb023e11e417f8efb231611a4001804b18d616e407680971945047e03887e5023611a423c811b00e21194182811f054b3a640978e20823f322c3f2811b00e21194182846d009a005c1528ddd1c0237d48cc81a11bd21c4c08f8d3503761c22389c30504be303c0968dd0854b046c0388465060a0a940978e74854b046c0388465060a0134152812f1cd10a960388465023633bc389836503620a92389c07119de1c4c63b4cf389fa05c410d8cd1984e1272389c0710342046c64582ff009603b4668871299df0bfc6774c7783421c22152c30506920a940978d56854b068401582a488db0bfc8c5846908da000c17f8c6b0b7111b6182830300060bfc7b78c770b7212946de846c88cb322c3f2811b00e211a423282ff1e85119608d804b08ca03b2677c099011a0e62232c04f08ca337e7478ca1825e384a635c099011a31aa64cc19f1f791cde2bc912088cb023417f809907320d243f28c8b023601c464c846508d2000c00b918b23320d8c1b285b91942337c39b4ce18e121c4e0f587128f5307ac3d4473785fe322c668801723321cda152c2a5208d337e0f281a119bd1cde0f2871303d6072c39b4cd1802a0024132824122ba0362650c0030b72013c65087bd0532303c6fe81351c8d3286027804d1c823ba46ba8ebf188e176c2f29047036e3c2264cc46905fe013c7b183071ebe32642394469812e013c2df8ca119a2338423490731e5533860278e411e4e0c1c7944cd18b7e025c181830519a211a47208f2c99a33bac7b64ca199420c0c1828cd11c3e04bc74b4cd188d23a4c0978e189943013c0268ca11dfa11a46d34ca183421caa038c11b0fca322c17f804f0096005c0388ca11b4e343c8cc8cd11e8616fc7208f4719dd3286670804b194204bc6604ce180960bfc02680170602338468a919919aa3d0c2df8e4119e63d1e0ce872a9e8711e477dc01900120f2c21d82dc80e3046c02580ed05fe02640468071073132ae12f80fc8c3f180430f433f88920cfa08fc08d0012047a651c29920e51d3622480fe80e301c4025846b994604bc662407185fe462c1b1836506921f94645811b221211a4232804b002e46643a687bd00e211ac7d3828f0532303c64acced026e32aa235c04b08d62fb2038c28500e131fe13181d480e33bec0258c7f00e2324c0978cb280e30134025803300e217a431181ef033a32d40978c9498ff012c63f812f18f93bee0258e4f190206cc64147378e6e07b43844dbba25245da3a6cc8b05fe462c1b187e5023644246dd8fa7012e41cc00b919906ca1d32727c1b5037633223a6c74d05a636f68ca8f2f09ad1d36025801500120364133874d1b7a32146658e09836e339a6dec1eb0f6136ee04b859d04fe304264cc01900120d841e582dc98d70d8c1cc411b9916046c02580e11972012c0978c9897d731ac5f54db9812e02340fb446b809a30ca233c0f9040e095208dc7e51916046c233846b01c236dc0978e069b6f013c181812f1c0936d66e6904888db006400482e10a020b72235c04f01c239f41818e788237013c08d80e11e85046e17f83031b6a11ac23683f30006006400482e105ba158c28085b901c2046c72781351c1136d60708f468e87099c3a14db18a56085a3f2c7e50fb136be35f862722ed369e027804d1df63fdc77c4d0d9ec20c1c7b24c8b9916013c6c4812f1b4d322e17f8099011a322c18183051a1a36ec6db8fbb1b79343664587e505fe34346c883031b6238ac6d74db1809a36c40cf871c9a1b322c18283031a1a0ffc6dc4d0d9a1a362c0978daa9a1b012c23380e69917012c644812f1915323602583ff01cd1f960258453071236d43f2916519191f962298db507120bfc04c808d009e012c3f2839d1a19345e23f84ef09351f966da82ff013202341ce87e49a27122c2554cfd8aa215141ef4cf799ee33923f2c3891dc2026404b804d0096338467e8d1307da465c3f284af0a2a345a67ec04b0712038467e4f5d812e0234270850303ed3b5e21284509b6b45fc6da80e107123d741828fdf1dad464e23e84989daf3d7418291931b6a0e2417f8ee1013202340268017073a3c0c8cc8ed7033e1c9a8ccc4a721193d767708f5d07da1fc27aec38905fe3d728cbc3ed07ce1f1c8cac5751e1d3d7604c808d009e3d728c9c389232646527aec39d1eb9465617f8099011a013c1ce8f60a3270c146da917f07120bfc04c808d01c20e747b74db587120bfc04c808d1b6a0e746db518f8c4e086a6dac38905fe0264046804f231e0e746da5191887e431a8c7c38905fe0c146c8918f1dc213828c7c04d1b623b842538daf033e1c9c7efcfdf0b05462e00c80090aca158c170517f871245948bcce07025e39f28b2c2ff1b2130de00c8009186d047e08f808082370054004811b01b138ae2538d949a8b3514715810d1aa1351608781091a89457616984e0a2b7005407f8d252011456635f91558c4e08528a7c17109fa12728a4c4a505bd44ee0258ca2a1eb012c6624e4984c23922175c5d90ca20baa845d08b00dd43c628185b8a1af0ef427a90d29fa308047e850cf8c4e191c752c1ed0519337e027804d0096) (ReplayFast.packedGroup 6 0x1d0e2af85990d1d1c761ff84728df703e417446b182aa064a327c55f214918a610382308c4705ac24d461783ca0a9a308c40307c118060eb81988bdb008400681808bd70c1c1828f051f423bfa2f4c229032d179e0aa81968bc713d424c45db8a46442c2c145c38aaa08d2287c0a3010d143602280d8896b13b427b84f516d5108e27c899e878f179c8938e30872f10e41e6437d969e142c5a943698aee122c2624367814a07ea08dc11b1a2a1ac468c411b823634321b0c0bb08450cde04f908485d30ea421541ad8aae0ac40c4c493004d05d6141828104ba3f520a6c4b506f905061bb8ed6827b04f40a0881302d620720a0c16302ce20c209ec7f5101205c43fb411d8aea1312057c50d0136143a038c1d7032900b627d8498800f15a423e87c10afd00161b3804b000e00141ff802d19220bfc04c808d073a0c0c6ed402d87fe012c0038be11aae001403882ff009a04740168303231605041a4814d015e36446f98e1d1a6616243f28cef0c5237fa057c2ff2316012c5f085b30b5a10d48ad8361087e0d2417f804d1be638746998dcf06b630dc67780af1c2a04f46f3414d82820bfc0c482ff013202341ce834905fe462c181804b17c202640268df306d20d7c6448e151bfe0aa461785d90c9e0cdc099841708a2386a0a0c2ff23160c0c016804b17c20264046804d003200241cb8df31c3a0b7416f8589078e125c25387e51bce37fc0cf814d188e176c2f28601028205d47bf8d32823b04741ff800700e202fc17f8099011a012c00c8009035a31f408782e9072e327c16e86fb078e04aa174c071000e012c0d68c7d021e04741ff80bf05fe026404682e90df60e7464f42e9888604aa0d6c04b000e2f6c5ef8bdd07fe0f945f08d5705fe459464f818922760e242c487e50faa325c2c186bf0a3619d208ecd5707fe012c003800500e20bfc04c808d023a32441748c9f072e06b41a4835718fa327401882a919de178c3278337082e31dc0968c8e85d3012c0038d57227638ac64982e9192e170c2f48c7c8b870e24038810f03761d0c37d42e98b6e16c42da804b17c2322208ec5b70b6216d40258be1009a00b418191651c3a37cc7158de7033e376c62385d90bb6179408e8c891bfd0476810804d1be605340c582e9028234cc08e8dcf015e170a0a0c10f028117a6025811d191e04b4648451787420ef2234c0bf1a7504f62f182a90b85001e2f48007009601340978cb4800f001403883670bd204f41fc812f05fe02b404c8097009632f487a82a9186e32cc01a814d000e190c88d82f1198e12b428b4425a20e118a09ec36705fe0064004846906be0d6c2f48071017e012c00a812f027a04d46618ca5084a31dc09580fe8bd332340028071025e0c0c01680ad009a399c74a8e2b1cba05340cf8c470bb240842e182e90315179e08781091a91178602783e101324344228453b8b7611e21b3c071017e1f4a0f9c28d08c61a2432541c78a8e155411c41ad8132023461e4189803200241b38d7482a708842c14141837601b2064c1eb0519001664d8071009e01340028e791cca050473980c91b7207240a981c71cb6067c04680090106013c61f804b17e20bfc04c8c890e2a10f41cb871d07063a2a0a9cdb90392013c61f804b17e20d9c64440c9809e375c056804d1cca00b417f8019001235440a980c90bce01b403781b1069234d472d8c470bb617ac31140c982a6013c6eb80ad009a399401682ff207617b462380c91cb60ee461b8e8e82a7013c6a88dd7020e35140a9813b1d05054e00a80fd048a025c046804f052639bc0f9804d009e39940a982ff003200240d686150c2e40ec2f48c47208e396c1a48c251d1d05060388c9b000a013c73c80bf009a399461785d92042068417f8e8f009a013c732804b1cde039c7e49032816313d42d0400580e2326c01682ff009e013464681410a7604bc0988e051be2383c6fe8307071230bc0d08e111c2617642ed85df0b1240842f586010bfe05242f083b90192001405881891a9e10243ea45e1809e01346f88019001230dc1708de5092e05340f581748a77355c29d8c9b060e178417f812f0c21188e06483b905b91846027804b17e200640048c131c22384c2c48e430fc914ee646853a8bc305046468071017e012c073853b07fe1bea29dc04f025e383a0a0cc8d193601c4046804f009a00540048107021e04240a08ef91afa394c04080fd036209142f0853b1da23c44623814d2051178600a80fd048a013c0268ef91e4e30bc2ec861122023c420a0c071021e041c64d804f00962fc417f808d009a0024183812f182638146f88d311c22384c041808106ce16240d887e51bfa30bc0d085e10c4605040f74d75878e0b7237dc3890df5355e03880bf00960392655c5e500d904760468015001204746558080991b0bfc04c808d191a0e72314c629185d323603880bf191934d60048f869937013c0258c9b025e32ea677c10f00dd328e05f80e688db1b142c1446987f20b72038c46d08d2038423483ff00e11f967ae8c8880e31f9403882ff1b2204f46c54c899c820a6e14d906e8fcb01c43f28303009604f464445d38ba6160a645c04f0aa215141f147e588da11a403880e10fc931de00a9009181f098407f47e5809e04f46c447138c5e086a236c46d05fe11a41ff8d9088db01c4236813d1c0d)) (q (ReplayFast.packedGroup 6 0x109c5e991b5109a434c23d8623101946d60628c9aa367157c45a80c50e2630062cb8bb083f330940fc4bfd817e04921adc4151a5107e607d9197137a2f2c5d881710b2e3f0a07dc1f9055a157c19780fb23461c941a0836d178622d44de8b77070e2ff207dc1f906ba0d6c164835705ae2f0c5a48b970abe46cc07d80d9116a2d4c69880c507ce300476851b396a62ec48d8c3e7215546be0b18f5e96a315ac76b41f9855a0d748d38c2517862d242b185011a4a0b245cb81f90b7a2d445d890ab8b2e42aa0fcc2ad20b2024404d82c903f22cac4de83570abe07ac69891ad98c243728d5c6752353191c14651a7984a0d128cdc147169a045a290c1eb0a41453e7a188b4a25f09ac7ce50e389f226ea5a4c4f9137921ee89981248ebb1674013820d03590d765a485e908660ea421580f1065e44bc8cd919717861d748cb84330aca0d74163887b17a6469c871487b903e22cc453887b0712453c34886ad1f0621b48d3c5bd0f7946960dd821aa25f2d242f4832f2336465c5e1912f0ebb2ddc3ae88b4a25f465c1638bcb137a2d4c0b883ed1f861494897519b969217a42af832f05a62f0c8d182cd0e4a0e545bb89bd116a34c45fec6a900d62ff25a4cb491fb20e9c8cd51a389ee13e44cb4e01874e38025a4cbc323422d2270fc56b15292d267ec82ad068a0b1c8d18597074e2d242af8e1f17952d261f28e0f1691468e4d38f8f17494686169919f855a0d12677ccef0a4a14c48094775817e1dd28aacf910d7e14d48aa4f8f82e213e47c7914f233b14ac7cc519b9c022f4a8ccc14708bd465e4de84fd1795438e2af8b2b137a2f2c0b890e3232e326a871c0bf21c51d762af89bd179601ac0b883530eba1994296868ea32f17cc2fb8fe30b4214c410c4b4d8abe17cc2fb8fe30b4214c410b4b4987da2d245a6898909fa001a8acc59d22b138061fb8e00a32b080454b518b82e23d1a8bfc5770926155a8b5c17102d6231a8b2c5950b9933be2ac8ceea2bb156484c515b84d6095a110c1470441456610387b4a2a339bc0b388e0a2770ab489ac04705bd44ce05f917699df3b5c2e6852b19dd44ae76b85691161449e2b48b72a24302fc7ef8d16a23715d40d6510982ce2362883c20704f6094a880c40b07993d1e2af8f46a1eb079c7ce50d58abe2e4481489a2a1a715842ce82070ae6155a85ec4f30ce9173e2e7857e8d2f05ac7e8412182421a5a45ec17102d622f23c1cfc10f051eee06287baa10b18bc8424d258b3a3492858c4f30da142b61f390ab87463eea852c1671f21427e7f190858a560852837c10d06a5411e0358116a0670fa4542502982e239ba810c16b11913ffe34d86bc9fef12ac16b90bc9fbf309c10d4fc982c212aa365c4050d951b561d786d49f7b15e48b54fbb8aba44ca734ce690b013e1e2bc83dc8ebb0d4c3ae849a9eff15a42bf4f6d808202227b2c3e91dad3d8e0b88f5f84020852389c7130b413d767a18bb8932713bc4c9495b89e613c44ad4f47a1aa168212ac25d040e09d412a4b6b96d613f427d899696d726c427f8b6a932713cc27889928f8301ac3e04f4387d23cfe062877a9e5f01040414f2b828e1b72794c16b12a53c9e77f82189e230fa43bd4c8986da11d23bdc77b19113bfe29b83c09dfb028c04140fb876e03ec2154efb86da0d0277cc06703a93bae316862f0ce2168429783c09dd313ec0034c7d818a31f41e04ed78abe4262768d0d307853a5e159837506813a0e01e832c9ce703c420e4e6f8b2a11fc2778da89cd308048ac4e67891639962ba85569cbb16748564e5ba092085c1008a409ca715642ad8a2a9c8f00143db4e43814e017a720c0bf209138ae1f48e1f89ea1c6a352cda10d49386e1c4851c9c33080410c4e158ac216ec2dc4e118762009a604cc090af9383e2ba83d89c0f15d426647538b2a120c2b486b90ea538161f58b409c0315c41ec4dff8b3237d62af91509be70ecc0134df187d20fac5a14c898afa1afc313866b191137a68ac85829bcf19d42e686bf1fc636c66d8857e9b6f133c2458db69bcb051c08b4ddb88fa375e27a8e269b9f031410d4dbda1a60f026dcc389084936de2b784c49b5f3f8c10d4d89818a36226d3c027041e36461d985569b17031444a4d89828e45dc6bed0f70519088614682210afd35d600881809aaf05ac3ba4d5183e207526a4c2010c11351684d8fe918d934ce2858b94992313b46484d3187122d4a68ac097004d34366d7858099e342ac2c04cef9fc6085a663c5590aba2832661cfe322ed1d56002875496a30f9c1f48b50997b07b486e4ca58d7e15f264fc0e9064e0392378c0050de132761e1918504351ece00287b29937051c0884c9187124372646c0b301b132261df8c7d8a6e085a63bc599213d311e27a8bc8987f15ac2b3823913a130f62c089d0986f0f9c1f489fe985f16545194a2989ea13b45144c29828e10923a8c75b0ea11dde1d787768eeb13d43ba473787f21cda311c4f50c452f5627787828f6b15943da46fb80562f522f4c4330df5056e0ad85e88bc334ec2f0474189da1d025fbc0a517ed309621b90b098270054805804b17e32f8409a8be297bf0fdc79740778b7601da5eec03718512f6e120912a903b167489a4813855a0d023f2c5551fa91f563ea8cd303423b023eac19d033e33c222ec38708b91f06347866506a5) (q (ReplayFast.packedGroup 6 0x39ca511c26114330e4c0788fd4942b157c2cb86d10d0241940788fbd072527fe7f58b5c939f3fac5c641399f2e04e41c947b981f628544ad8feb13ee1ee451189cf140e27fc5068a1914620e8c19a91b0939f285407d8feb0f72288c4ad89f7142e331c5c089cf2222271a4e7c95b142e331c7d889cf222227024e7c3a323621b4c19a867122ae273a7d8c95b2222270a5c0ca1501f63fac3dc895b13ee285c6638fb10b022712511c9f71392288c5058b81142128563dc80fb142919be33783bca3630e0c1de834f0cdf19943374fbd8a523b5a756c59516a12e062b58eac942b3fac50a8b811f7a44bc5d991b116a93ef66e78fbca17719ac3694fbd87d230045a88a831f2b0fa48554b819fd6285449b8b809d5b42ec3694b8197022f1250acb8d131e2e647568c0116a229ea4c7c98f09fe13c44cf498f96b613cc4c749619f2a445a3dccfeb0f7227dc07d91d1198e256c50b82070b3a19d435f8a0512c22862502c95b215525868018fbb1f7a28524adc95b140a25828ead09514120cd451951d19fd6283a3dcc0fb0f723fac5cc8261225e157c5d786d10d02081c7ea80f11766473684a8b79066a2f4a314c2750c5147161d18392a1b3003c01282dca143165c2ca8b9e9f7b0e8461e47b981f61ee4600855f1b9e2e041f49099191714a47dd4c3d8ac63ef23dccfeb1802157c07d8b5d1b9e2e0c59e8b8d13462e5c3688383066a1ee2376c3ed0dd930062ca8c0097032d1c5d183eb21552cee850862f042a14c42959098926f24dc27884f3132124de5b284ff1355247629882148f67123c24691b88dc309848e7850109560b0c7ed91b883f3165c2ca8b8081f70b2407d826108863fac0fc83af085e436409341f98a02110c7ba80fb04c2473c7f582d71f6612ac16184df0aea049405f81f907421b848718baf0f6615746de47b3926e2832370c4430a02098407d91cf1eea0b5c7d982c30956137c2ba81f90742247407d82c30dc107e62b1859d03f24712370c2d70a02110c7ba82611fd61ecc14ad1b71fa903ee8e880f90fe60b247f580fb146a27dc61e8a0e81f714048e880f905ae322c07d87f3095609846b4901504ee474c1648feb052a438c5d78b99239a2ecc1d18b3b1f750a5628091d101f20b5c64580fb0fe612ac1308d69202a09dc8e9835d052a0b24370855f238647541f4857d0d7e19ac36983bd234214bc84c51d5923a0e8c5d146e19fd61b848e9c5750992131c17d85128dc329ec49c86e1172930f661e86bf0cd61b4c50d51cd975e157c5458bbd186e35245e040fb81f60b2426f8c8b04c2018c161857501ea47142aa825296770f9c5aa49378abe24dc5c58b3b13420e248afc1e921b9180e3018b8d1d5b0fb459e442389da108a6b4c17b041a094a08cca8b07ce297a07dc2c90586474413a8c8b01ea018c7f584df0aea47141d080fb13ee283c1de86710d8e30f451a40fb8586474403182c909be15d464580f5238a0d7414a80fb0abe0e8407c844304c224748718baf1ad2046409580bf1b7935a68718fba923b0504301c3e907d62d1a0a0d15f0b0503ee1ae91d1052e0a5413a826b01f60b0c03182c909be15d464580f5238a129c22185011fd6041c12287b32372052c6b48185028204641b58f9f0c06473448e83ed23a5247648e8163130904661f2811917ba03ba0a0c2c90a02041c0a083651f3e180c75691d3926e058c4d04ead8b061af43188a7b1ab708042b582228c073aec7568d5b199a00ac301414188860dac08c8bdd01c903ee0a080fa991703d407c8063091e12347e38c8b237147462e0835ca39f154c7ea4aeb95d62c0a8e6c93102c626728e5c569145d47260f38288986f2e841d18b8a93ef27dc4ff8a2307ce28324fbd1c9186e0fb44fb51c993f60fac5054aeb87da2baa8a9ca7107d6296a7bac06100ca022c04a915288b33dbc74c84591ee9471e8db8252a38b158c8d1875d1f8e013402780970a2613328e1c56b0ad22a4a8e0c387071227d28dfc5590ce9285e2cb8595142d46f61c3851c99171144645471b8ab21c6a502c4ff140946ee03182568f73199c3dc51b984c246dc01380f51fa946de106820f004d46d6095809f01cd46ce247815e9fcf157c7f34baf8b2e16545d74b118b2e165458850a18d9242828d3c6cf0cf20e4a36bc3870dad468e2b1859d041a123c2ab4b4989da2d228d0c4ed09f2269a871c4ed21c544be89784f109e62662897c9bb09fe2dd2793c4cf0b21373e27691a2995313e44b846298af218a22f4c0d30255109e10089270433058c10a41f9841e155a07dc219184a268c07d84f3043216542af832f1fb2109c34786a70e822e542b781f8884f03ec10c84f30b2a157c1978b8317321a3c2e686cf0d4e1b0433c8741172a122c2ba84271b2629ea213c5630b3a0cbc103855719520e848d3841f06ba03c412a85c086bb158c2808d2483f3122c26781f8843317a48d041f99b6e0de426440fb937a0d7407d81f9172e465c2af8427179605c46e785cd0a5a14c445a80c5043218ac34a862312a1373e7f1866d0fe6373c0628f269b9f3d7c426442786ba03ec0fc8b971786465c5e581712366109c29888b5165603140a381eb1afa0862213cb2b02e2157c2e68fe303d63d7c213912f1b9e2132897c55f040e44bc12d44278abe17347f18f5f229e1a2c36885f501e2) (ReplayFast.packedGroup 6 0x16545d24c61a1ee085a5b5c4830ada142c258c187096119fe33f84e6869f0cd41a7499388aa0d3a3d9c16b0f1708047e7476f870e43723acc99316d51b862ad8e6e8b0b3f0468b43d187ba0f7c1bd845086a30e141a7420f83be34b207dc0fb041e474207dc20f144a0d4407c820f01f61d641ae85bd1dc21b84267858509aa0f423acc35104c203e421b91d718491a962ca90b087b315a4352874086a30d441078a1a86a30d44164820f1fd6283c1a88dcf1802083c130855d0eda1dac367867923aa03c41ec434386ee0d0a36cc1e90a3d16360f485da8a4307ac8b843d183ea02bc5198965140227cc51783e703d6142c7994351841e28941078feb141e083c50d835107ce2d2485543519402083e1078bdb01f63fac1308c6106a210dc07c8ee10dc23f542aa842f00ca1dbc3ac4351980231843c5855f01f63fac36c835107a216346e785a10c5e148454189a91ebe058c4a145218916157c6008dcf0b4218bc290860914da3d7c0b08f7d095514862af85210c130cd4354452196ba42b459a43518db23004630878b0abe03ec7f583511b9e19d436786ad0d421ecc8d885210abe373c36886810b4218bc13083a30c122dcc54991c501e2473c88846098abe1b3c350860904023522304c6cf0d4218246a4d19514d91ece7f5826120ca03c44e787b28a432d8c5d689a9162a0e1c2858520939f15cc4e747b39802373c33a86ad0f6626a48ab8b148f6730046e786d10d0219d43568fc91c3647148ab899a86a31b643c5835105923fac2768c010abe1ecc5a089a9162a0e240f590dc8f67157c33a86ad0f660e8c85583e714c235245a747b39616455c4d143518db2318407d84ed04c2081c88982d71802157c7f5835117061f3c3d98d6886a33f24855857306a135a62b990d307420d447dd46d99f7a1e2a2c6c0fb0ade370c24582610a02110c16b82c909563dd416191b91ad2055436c84c687a303ec2b78dc309163fac130820721a6444c8e9906501ea39cc24590d3040e15bc7f58261219216ac2c6858b07a213241158252a3a7098410391131b86122c28082d709560b0c8dc8d6902aa09ec8e94fbd9802157c7de8dcf0cea1ab459589bd16ee07ac1c385229f7b0b245a48c011f79475e7ea8555085e47361bb8812a3632d745c18b95232b0cd43a04e1b9602471458a4c6181f6318426784d50f1613b42ca855f0cea1ab48ca898d1c3626e28cac5950abe19d4356915715ea2c9c70dc50b1c35455e0f58f830a3e0e241be4fc99346165433a86ad172a2c2c2858d3183d6147a630c0fb03ea13543c5855f1f92373c1ca8fbd1a622cac4de81eb18c13f2607d81f509aa1e2c2af8feb06ba16142c38b9722ae3f2427c897d131223141f381ed1e35455e59589bd16a607ac1f38c649f9313547dec6750d5a26f46988f8316551e2e07d8bdb0f151aae34d86aa8f1709843c591cf0abe03ec7de8937163a2da45e189af0b2a19d42d086ad0c5e3f248889065151944461008f5f042e058405f84ab0b6604927e4c4d51f060e145a34759a39e0f643ac4fbd8f16157c07d8bc30b2a13b433a86ad163a1f644d786e103d6133c28f8bfd8a162efa370c4430a020b2416b8f750dc125e64bc81ed117d1e2e07d8bdb01f24284078855f1fd61e2c49b86d10d022f0c5fe8b8c9ce739cc7bec5ab0d2539ce267848b0956432439a82f702aa13225fecb69238a2e8a4e7c40102711e2e07c90a10abe03ec4e78bc309da19d42d086d10d5a187434080f905ae14040788063163a1f644d78ba303d61ecc84a878b0a1613945df8f7d099e3f223c5c4f90a3d0d461f28139847e164207dc20f146a0d447f58261027203e407d820f086e30bc6e7878b141d28562d582a690f70fa40e0476f84c21dbc04787dba0d6095a1a8ca25041f03ec09c820f178a2e042af8dcf04c203e421b86d10cce2de41c38127075e019c217832f06a1083e09c8e7301f6083c13080f904aa373c21b8feb0fb621ec2ca878b8f16049243dc3e904c203e412a84371c3e2a541008bfd20251f6e2af8b970b2a17347f1887b14f5083e09c80f901f6373c7398255139e2f0c2ca8a8d0fb21f6c5a88a1507d608341078735168d3ec61008bfd1fcd39ce07d81390ac609842ce84370b8216e407c8a310ede023c1408256970316545e94a3184c203e48324a0586ee0d023dcc5950ce91d663ac90c9085d04e609c8a1b02721ee451a44278916109a3dcc1391fd6289450783e91fd603ec09c8a05141d0f667ea820d041e1cd209cc0fb0f7204e41ec8bb29447047450cc1df032527fe17b832c8fcb08047f343d9975e1f944ff8bd307ca0e8c2af912f0da21a0413091cd01e228645bc8f97232a11141ec8a9694332ebc89786d10d024734078906493ff1f9489790aa87b318241ec8bd08fcb3fac5cc413981f604e45d187e507d2373c2af8c0113fe14a484c49ff9b9e0fa46008fba8fcb3fac5c1413981f627fc09c8dcf1f29109e17b811c87b30bdc2ba87e507b104e65e189370b2e2864213855f0b2e1b4434083a30271109e2af89370b9a3f8c4c8842714c9286610385970abe24dc368868117860e8c1308a1916d128561308fd493ff3fac4c785970abe27fc4d18a7b040217347f1821502c624e24ffc9ff1fd6263c2cb855f04c2081c5cb83350da21a0450a83e514460e847c38fd5088a))))) (q (q (q (ReplayFast.packedGroup 6 0x487e04f80849a2b024c68a521d8af20f7a90dc3ff19f9453621b914ca10f0994843521987460f0252bc5770991046652b8118875b0ea41d69008a42f123c0bb84aaa42b082c804514da29a03dc0134a5f94be2cb2909c02701ea095a908c20718ed1b6e2bc86da838706ac0e1520f889242ba906c3a722352f665f684c117b1482e0d98288a40f11242394f0b8b3216545724ec18b2e166456a4eb789fe13cc57e4d918aea3642759c26b239135de2d7812a9abf357c76081b51d652ac60328ab09adb166c9034d639ac63c2c6bb81b71d89358e6b181b3037635b26b1cd63036a3ada5f5cbed18222fac5f3520984da2742903c9a10f3f0ebc3cf51538b2616e260fc5dd0859130660f84c0a127008484945938b26049a558c2ad004d2ab65568ab107d62b0a556c3e91559295e8a983ed14ad481667f8f1b03423bca901cf97179d331e2af8cc6a40331dc86291ff83ba06528fec37b05f947ae8f589be94bf2b9c1368a9681ef10dc1db80f714be4756502842e94bf10dc8ea842b068203dc7e34a5794ae296c1f48a5ea3f713fc49651f987060d528ecc5771342155a773d1d9119d371647b890b04da246a666cee7199a371475051f782c60692556c3ed155947d60b18c6ca3e7023c13f51eb97a606ac57350998af236424c2c98707d2261277bc559238642624d0c2091ded262e4c589ad07ce2682792c24301dd1d4e2ac87529dcf47ac7734ef78416009a685cf251a16068477b51f183be06528f7c529077947b61c18462a3d7068c0ce8cdca3d3340478e81a11de9479e39a91e58af20ecc1058556a3c711041d58027019e0f328efc60323bd47867c383e107620bf263bc57904692bb65668c6d141d29e62af8c768233046453c4aeb95d62bcc58483e716352bae57583eb07d22bb28efcb5517320f9c5e24ee79dce371467551dd84220ac28edc43d1c292ade27b8ab6a3b331b447c51d7816a02dc2ab51d5886e10a251fc203040228fa8e9c20307d237a28e8c1ed11c1473e03a8126a3970fac507518fa31e1ab28d8c4f721b9469e8e5857ea33b09b47e8519789ee42da702ce051705465613b809ca317002400c82e28d473e3c51946838ab61e0a19ccfb70d060ce435150d5a31642b486a89bca31701f485690a51802435451981711f85455e2ba84c699a3334410a5151811e0a02890c07d0b7e412e1308275209544562ca8b96a14b1124612505d887a16ec1fe8478881f15bc2dd840f1d5b134c2c54585871e41721c5c3910716027207dc441079901f62c280fb177203ec2c28bcb1fd601f42c280fb214a3ab42ac8a2d136a2cec0b1894aa14b13cc4da4ead87d22e426b4c201222a2d424ddd0f9051116164dd8bc3214a16144d789bb937615546b484411d5a0f948534d699ad201f475683e9172d3ab64dd8d6900fa3ab410389bd02e239a454a4ead946635a67f590a500fa26ec1038d6907d2268c2778595231629ea6b4d0a500fa26ec10381ff1ad23ab44b94d6989de35a2852c9651376081c4e8807d0ad642944704ead89de3ab288ac3e521a60f32888c3e9141d44262ca91a6a0cb467424d4189892206224ddc9bb178644244dd90648b0b13bc2ca8584a0cb13bc2ca855b135e17343459064a21326ec51250a588fe13bc852446d88da126a7cccf991a2d26ee7f589baa05317343458fe3042a14d424d4e2b87ea431a4ddc07d0ab226ec6008e2b0ab2268c5cb9029141d26ee130910880fb01f407d89bb1799442607c8fd4937701f44df807d17a601f44dd8b81146a16160b88584937713f427789baa1ab156c73750b18ab63e72510c553023922fe33c911688db1a542364273817e3ec203ec07d04e603ec5dc407d97b601f413988bf163226ac5108261214205c427e855b1e8e42c454448bf84e643544ae847f09de16542ad88bea1ab09cc3708171221122fe3478695117d073e10081ce917f188c45f427397b609ca869c0bf1fcd18260b88608a04303c40924fc9984e188a7d8c3f7218d1a9626986928c1340844b2427381f601f460082730c122c8c3ac8b6f145a157c33a86ad136a0e1c7c1460981f609cc03e86a51f62156c3ac8c011f92266c30489bc9f93156c3ac8c0103d63f243b78b769f93156c60087590d1e1a547e4906582e2345a7e4c55b180218245044fb180fa3f244d446a58eb2156c6008b01162a18245954447870e1092139c27301f6110c856807d18022ea47f58261179626d45168b910abe1a943408447222e03c48328fb1152143261fb9121218d42c6103825304d6443a30ec4010b2109ce2ad80fb215a01f460090b104e626f44b2847f0d1e1a5431188c884e73fac202855b0ae2110c8568c0103d63f242d086cf0d1e187431786790d2a43248698171038a3d7c876806704e603c488b84450b0a2f3c54a8207047e08d42c884bb07c116162ad858484e709847ea812903fe09ca869c55b22a228ca864ca0f21aa2e5a7e4cfc9143542c62ad8981165640a44f950ad89da465a7e4c55b20522ec27dec1ed07121ad27bec0d3081a0f32799c16b1c3501f607c843700fa15c41d7842f1d2e10141ef407d886e03e4130914d075e4244770833d1faa01f48db4e73847e163a737c5950f0501f6068807d0251386e7af8c272229269e2cb8595134d3186630828a9ad305c47cc91148d6b1ad42914d498b2e) (ReplayFast.packedGroup 6 0x12242e485590ad60e940e7422d895a179414e822d0b9605f435b84a702b2159c1208c950dce1c1c8128ce88e0f382466d46e7836a01cc4d39197104108b60cc8195045a40122e5c5e51b961be40da807310361fd42e586e7066a1f5237cce35026a377a373c12d1c65177e1698398894b10e41e48565186a0a6c0764033806601bc1a49069006601b46108be3036e05840338d63060a3c221f8c29900a60fbc710828508a60e340a485fb0bca16fc21c8d3b079211e42398371249215942d285b506c6177c25283f1195e2f8a1f8c363008e0f241f844a5808e12a480343f180ce072c37382df094a0fc441146e780ce072c16285068cbf007c16f43f180ce358c66c83051da50a6669d83c9078a429a029ce210b7e10e469d83c908f211cc1b883c500ce159402782ab1f963e8422480531b4a392c3a640538aca1c1c0018e21055616fc21c8d3b079211e423983711f960f147d08047071a0a1422981490bf61794015806f06920b7c245855703fe475c03685fd2076014c224804f017e492403380ed05320fc432f86e7004d197e0ac8d6287e3159400182ab06e23f2c7d0834905be122c2ab81ff09fe013c14281490bfa197c1c083b907e21564373875d1d82457a373c4ff0df21b9c2cb8fe68e0f0e346498da50e0d324e21c85bf1a760f2423984791c420a14229838d029217ec2f283c524921594066812f0556013c023802706e23f2c5f08159192603b414c8be29c97011c059875d20110fbe1428453071a05242fe903b1026388432f8d3b079249241dc8e4b092e3af42bd84e107dd3af61c68e211a760f249248ebc9c970a14229838d029217f481d88131c42197c69d83c92492392c75ec0ed01a6090443e4e4b879202fc076823b01a620fc41588770ad616fc21c84530aca0ee42bf83ef0d7e129431387bd20922152710c28508a60e340a485fd0cbe40ec2df84391a760f2423c924907720bfc190881307df0fbc68c433f887216fc69d83c908e60cfc23c4e0d82b2423264acc950056014c68581371c953826015806d036a3b926e5cebd026e38da5f1c03318423824036474d84ca049a1c6c38d1a7519de20b80fe871b4924083810b071a494c2df84390aca0f2423986770f7a2f8c059874c995f0bfc033812f195e129471083051c2532be02382df0a0e009484681ca97c70d8c0238be28cef492465783c90cee372614780ec8c4318840f74677887216fc1e4810721ce1594929838d2492042c33b80470b720d8c5f1c12f05fe2f8c15591491ba532be9248caf1a760f240764caf8b7e10e48548d3b0b7e159421c9253071a0bfc9248107021619dc1b88299054609748738cae9b67122c7d04caf821604bc656c1311b91323e12e80270476091a635c1a300a52f8e6478dd1060a372a14cc2990bbd19de80e8be28bbf16e41b19068871b34ec1e4810b2492114c1dc812f071a323c6e888130cee177a1c6c5bf195a16d46578d3b0546011c9298363020e019c03190e704ee31ac1c6924f0a06401c0e54c6b86c6019c00b8c6b059a42340e58506995f492469d83c9025e494c6568363087216fc239837101520e64190813101da0a4c70646778cee0fba656c5bf087249240858d3b0792041c2b287bd21ce2f8c2dc8453077232b440985df0cee04c40978caf07de041c6d94caf851e3722656c5bf087249240858d3b020e15943de90e717c616e40988cac85db0aa41764cad995e0a3c6564813805601521b6c36d1025494e2df925188721f32927c98d00d62cd2925c00d24954936102824aa497008c16f51dd804a008c8ee52498b7e10e420492479f3e11e2922c48b099e12aa18cc0a90632017a8aac42f239a10aa726c25d085610bc1bb919504ad36ce087810b1b66439c7265065a2aa149c8325155a2aa15fa907c5bb241d18762b8861c844f088c09d8226a48715542a483dca4830ecc1ef523f84760a72490c41108e118fe31f841a923f247c28589209e8b12bc7a2492989da13dc494523da00a065a91dc06103961c2a91cc4bb20e10406053804b0201400e801864685d310cc174523782d63f3a354c4f70d51428e21b80f904c2428a880c26d0ea9429e22090a6a00718ec3aa47b7818a45da3abc44101a644023aac2030495178660980150f7a16e413280fc823f48e42ba87e7246e15d43aa80050f6e15e41fa82c70bc202fc16687570402047c7bf47578ee63ba43be47558eaa1d8a1cfc3ed073e400a3aac755058e0b343ab8ee90ec148de91b87d92472159c02580e7017e1f241f4857d0d7e19ac1e152398ae21fc291bc00508061eda885d10b0afd337666e84af19f548ce2198428a27f44fc2be522d840a09b4111521784be094a907c57124653df62208f7c8ef316fc3bc50eb8b7643aa8d2c431241d394e28192169b1f157c72946078ae616ec11f922c831704b46c740018c0e177c02980010315447e0df91a49afb35f482441bf8b3e06fc88f91a8a34b19d42e686471fc646941464ed18aba3b4291ac2f708060cb2896c55b225948ce1fe858aa46307b47ce522f818a4122916c4130b1d48ae02382dc9fcb0ffc2384df19fca41221cbc409072d2ce66f88b3907da2e225bac4ed09ee2dd2914c29304ad354603a8d50a44f018c032842ea44b0f7c8fe83dca447268484c52219f0e1554862506b84c2018c049906b2375)) (q (ReplayFast.packedGroup 6 0x14ac2938ba30f9e2ea450d8e05928605ac7e4821498df0ec417c83de8f9f286c716856b150615a45d683ff0f9e381487b47cf9d7238b42b48bad0916158c2b384c521ee15a45d682f716820be43e8856b15061f3c2b383eb170601246ab83a7134231bc2614eb987fe38b42b58a830ad22eb424589430ace43dc70284c509562ec47ec85031352058c75c8edf09ca3b52702c4bb09a20e947024e2d8ad62a0c2b48bad0916159c2928559099a0bdc5a08a1b21ee0fac5c190c505a63f8c8668b62830b06145d14d578452063c5ff8c1121323e6a0c2ca1b0ad22eb42b58a830a12250c87b8185170634ec05f8e2d1aae2ea2716c48b05a60b348628b63168218ac1c284f71c5906161f287d10ad22eb43e7852b0ace149c1f58b4105ee0f7c29f854d0aaa0ecc87d860b21fe2ea42688da3204a06144d481e923ed43fe27a85e4a1f71f443e786910c4e188c10c8ba9135240962688da30a06409468950f7928615a45d6856b150614a429385830d7e1a44313866b0c462ea424590c5077a2e0a862cd3b22b202fc8248ad49af3149438d4c0f981e094a6b7c9ad070e26620dbc31b0976437a0d9c1b71af235940d98d6e853f16ac2da829ea183081c90a50a78b7e099415050918ae608ca60ec3311839422e1fc90c68f8313fc3e050698a1614727dfcfbf235d41960d1830e9e1b05ac4a24efb8b2e25862ae89608463154c2a282309d8f099415141b79df63c340db8ec69df706ec0da8eb89aef16b46bb435986b2436c0088efaa087090c2c480e6a07b023c0c9502582aa3e6a758d0050329348602f90fb1d61347e68f812f1a41130e25f84c30aad401e2f7864305dd3fee0aa87ec9fef0c7425d90fb05f93e6e15890fe86db0d5c1b64f6ba39243dc10c4f5b879a429c8734f3d82c628b2799cb2715c609b45494f0995222c8c1368ae09e030f541eb90049dff2c2c58e83e916593bd64df89af07d2268a777c3e913d60fa406288689dcb2c2443780c513e13b4e2cc8fe69d7f26848624ebd8ac6257a758c01105f93aae02380d89cdf44940e94d019d9a3bd40cf8d00805735e40158c868843108480d4d419a823312732c451183e0272727c0b901f9392e53d8acd04da2c2a6b5c8cf117a244a69ec57107ee162a052c0a518fd1ebe0628eff1fcd1eae27891088f4f051c8004739874e3992123c26300c608ec9148246878f0f1c39c47a1870e118a377c0c51fcd09060f58240878f1bbc3d787ab0f4e1e3c0d5806500c2018c0358d6b1a7a0cd407987a080df0f1c03747998b2e16643cc467f8ab246aa20cc33509e219fc20c4c1f8b3602540328063183d38d603085ab0b5e074a710c5051f35382627c910e9bbf01ac1aa4dd983f634ba6e5c599028e46aa6e4c207222536b60318c85840e0962641c6271ebd32066418dad190206cc6424dad836a06dc6654d9d874e0fcc1ef4d6787920b82673c0631993097c12b4c83990633240dd8ce69abf14047fb4d3fa1be41dc1b54d2b819a0fe40754cf78b2a13c433a4ce989de3cca66dc023076a03f48484cd984be471a669c1d30142020a657c59509da4572652c55922e1325617a83de898f415426340ad815a036a649c8ab02d62042647c56b1a7d31fe01e805e98d705ac4074c358a6a0852610c055207a052260cc16b0d75301e2b1856109c12fae0978c1884ab03e412a4be382d62f5e27a849d0d3218bc48e8fc4813f0cb404f8a2b86ca423a41ad0570696422a411c47d1c4d20862778e6e90371134603409f8146027c19647078aee08e237cd1571c0e0bdc27044b18ada12c2373cef51c16087c79e469b985647da310c69b0c49187e1369027051117fe13685991f3914ce2998ca48bf7003c6ec45f9808e431a2f2c16b20c9177e2818c7e8b97165c2e644c18a0612aa252c3850a4512269118026880f07bc67b8cd883df07bc0d0819f1d8d07be75581a31ddd05ce2d485a5039a2faa0a7c14f005e06cc0d181ef0c3e05ca1f8c5b30b6a049a1f7c025003a005c0078261238d001600281a30c410e961d3921c871b15942cd84330b710dfe2d985b703a10d2601b921e867f0e9c8604333808e34ea198c37f20850bc62b68187245909067c0826d1ff508b62ae8674839f16ec203858a80e73c047ad84af1ed501be6958d9d021636b2036c94911be05c4463406982c6059c5154053a216148a019c0331396058c4b7403382d6059c4aa402b8342359a002c02f18d5000669d924900ce0a641f884a5000230445f6901f098100061f884390aca1e6c2df9249071a34ec1428453029217ec2f28e2107de014c14c83c908f211cc1b887bd21ce00cc2528001011e0014034806d005604b4653406980ce358c0348ccb060a3afa034c1b51c9e0c1475840058bbe05f2000c43907e215942df85b90f3649241c68d3b050a114c0a485fd0bf6179419f8e2107de014c14c83c908f211cc1b885f920761ef48738033094a0f1421785ff1b920a74116800517ae05f435b84a702b232542b382410dce1c1c67481a1000100160398005069201ba002c073053a00140238565019a08ec12081cf05be323c24b814b00d1073e8ee85671b961b9c37c407380e601b440d881f00560cd4669406980ce357c034806f80de00ac7278cca80d3195403481cf112a21640d5833305e23ac20e7c597066a0cc4459884d106a) (ReplayFast.packedGroup 6 0x461d7826704be16dc012801900460044558926a8eef28242c186bf0cd6220c1e18b5c8b032da44418f4316b910a60f6838924c106de41e8581075e16dc214845f04ce097c85790cb1f0e15e43bb81b71c9e08e23bbc3af0b6e10a486582b3009e489c2d485b50eee30f4689817913411dde2db8776907b117c133927d1079240e50e8831028e27b2261c5b10b52130c11c483d875e3e1c20283ff0d9b13d4276926e8b03117c1d7826704be16dc8578f8707ca432c07884290af2098c2d885a904d619ec13f81dd1c9e03f411a8021001a160420186cd145210140718181080e1aec3aa863d0d82160c62384ef12911aee48184ef120d16062d8825f0b6e42bc1338e4f0f3e122c3bb445f8d760f9493e826704be098c630883d1b6a117c13688511c9603143bd8405152d117e35d83ff08be20f4133927d0b0244965c681471119160622f8db5107a097c133927d0d7631841f284050b0203140a3877b1789160610188b710a2353c2c081352249117e12f826724fa1aec6308db5040620f41f283af0b6e0a2c323864b0c4e18ec34482170eaa03c48d2842b088a117c5c69281818a228a6dac9d1107a097c133927d0d7631841f2826d1b6a33c441c814707fe28926dac6bb080a28d241ec263107a27ca526cdf1249120f613186bb080a2cb413186bb04be099c93e8c6107ca36d441e8f3f149936d62b592151b6931864f083e5080a2b3463080c510c531863bd8ae69077218c5668f4315cd1aee93e84f704ce097c13186bb10764a0c2d785b7250a318242fc4ed10be28ca41dc4ed154d1aee13186bb10750f6e1ed8428907713b459546bb84be099c93e85b7107629142da928104da1aec2248c6189da3182943c4ed11691aee1d790af085203c435d83dd1f6a0f840b082b306ea3f2c92ec313095529162768a3290772744131825f04ce13dc93e9281250e16bc9448a37147620ec0a38f43148a439451c83e707124974471528984c6097c13384f724fa4a1c53d8a5310a203140a38d7d03da23da943ca6d0b6e16bc546928599b630b4224846f071e0f6a42fc85f018a2b22630ca33178622d45728a95172e08040a380c504da3182941cb5d1106282455f8a6d018a080413682170c4a189c81b864722020a2c0788147234a2da293ed27d250313d42768bcaa4f70ebc845927b074a3bf48bf90dea4ff15c41ef527d8b6e099c12f82cd058a0b4c1fc908b1dfa28141ed527b875e489c1fc908b240e49a493cc11f1e1d49de84781ca87b70ebc1ed52758a920f7a939c2cd075e15c47d88d3d07ee0b1477e84cf07b647f41ef4f5d97223d744555271823e3bc2937c8a714662ed45e48f43171d49b64ee8ac515ae21747a18adea4d703f421740b98172040a934c0cd01aa009a698c4f91a61230e2ba88c28e73159439c4cdb867a336a0e1c4f3038503de01080f69aa309946a850d5892e4352933c5bf215143a62df90e8a467114c0c24bd9a03e2f6282dc06120b50e961fc83a4a16710cc8595063a01602cc2d4901d0b4e304c0318c11025607648314a2b814628aa906c5652419484e13092129677157c59d4eeb8aba3baa07bc00d01ed164e2d485929c3713bc70d479f8b361e7a2c2c43b0b0945fe104917e86ff0dfc0be4ffd874e3fac91980fe808b01147fe429780860ab41af82de85230a4414b85b88b87151c2e140d781ae033c0c4526583ba0662815c2ab2055498e2ac868f0cea1a5435f857f0a4e1262299c3e90a65186e2cd84370c3549860a381f2a4bf0fdc8854d259a4a01f292ec1ed03e539ce2068e729a4b141469251258d7e18ec9264db7832a449424784aa9b4715bc6db8da31a26077c358475787521d5a8dec4f7237941462458da320a21312877c18f02bd429e2df843d04ca43bc853510da21a15fa92dc43d08f1408605f9020a4b30fac36952578a0a397292ac4f90b9943c62b190f0a49f0ffc1f050a9887242a21adc4d306b50f0e06283c2a4930314088522d88f23e7c0735229976603cc45b522397a2142c5e9521f8aea0f7a90acb0b018a21c27c6c4f510d507160358f8d0389359e0238d66a1db0ea41f98449185a0ab41ed450da12614327efcfdf21d947de119823503ba3ac28e4c1ed1b95111e27b8446a21f11f401650b98aba42e2885c3a7218e011c16f902985560f7a7fad029221e442c8e491f684473fd411151f7931a13544da51c987ca47248b7c5bd22dd47260fa88c9239225928f7c38723611ad60a386b4a353437433a845b2351472624b816b22be05f4625515f82d63f12887d10f2215455e0b58ec8a21f443c8a4c1ed1191443e5ed8980a217114c77a502987ce268a764c55f20513a865848de3847e101489e421f9d423b2410f8de299a3080c6684c918b2a3242884c56305ae35b287dd1ef0af91ef62df87bca1ef049c01f81248253011402081289c2317342968498816f02dc70850cd889a11c41b783e0a18b0f9c2af838909ea051421250c385e615e41d38565059e0c5418989a10cae34ac63b9005004d426627d84f117953bf6873914a9cc3430c8004e57816603fa65bc03f1df932d61f2871a9187100c4614cb3996632d465b819f1cc132d60d1819d196932ce72c8cb30342395a812c59922b93f262af8f9c9dab3c1c76f819f1a393ae6255831519f938b62968f908f9f099c0924185830a))) (q (q (ReplayFast.packedGroup 6 0x3cc1d1863e9987294c4388aab13e62c545859215074603cc20d8cc30cf931860e083e5187716dc2d784788c7f18fc9264c39946e1edc4e94b4d8af6090a589cea113e22c4c7728112838f15e4026804f012e0f7c13f81c68d0f024c4d08686947f278443180c5159921ee4e88851018a29ea41dcb1513e62c2c90a81128383097c008826720360ffc0e0812d10750dd61ba887090770ffc09a8ddc8f773f7475546878af2408c75f4685874e1ce4259921e838338c40978dd0836f0e9c7d141139c76460a008c01107fe16bc2db92070023098c12f8267002206dc089857903821a142b38687144a20ec56d468784c61a1c43d89f28d0f16dc131825f04ce0ebc00881b7022615e40e086850d0e1eec43dc1130af2098c12f82670b6e00440db856703821a1441d8a470402422c05f8464907716641018c6120491eee90489e08d0f156413e87bb10721a1c4f947bb90762aac3dd8a529077156413e868710c621443ddc5991ad11a1e0a38c3b1e551a1645b8bc5146a2cb45738a97028e157c61c439f817e422a0e0c26304be099c00881b70226159c2ba8579038228944518adb171a28fc2cc86ee8383336c66381c10b3220ec4f041c1838221c44f987bb161507060e088391eca22320e0c1471dee1b741f48e4a822706dc131825f04ce00441d785b7022610ac22281c119b6331c1d7839f144a20e44f989e1141e051c2cc887a873f1a144518adb073e2e32342c83b0b321a1c33a86850d7e1eec585919923be230c7bf8b948d0f218c446859907d2322c7b241c184c6097c1338011036e16dc089914b075e10ac0e085b10b520fe484580cd01aa49c405f8ab10d0e05645a689f31bfe2aaa5a6c26704be2d3441c8dff10c52d362ac825f169a28944f089d1028e30e62cc826d0db92d3612f8b4d15b628fc7694b4d84c6051c5a6811700ce072c0f2867f048630e20e0c445116e2f1451a8b2d15ce051c2af82030b320704630c3e521a64342343c3af0b6e0ab42d885a90b5e49ec16386869453401411b411384ce097c87381b70226278456d8db91075044e6fa855904be099c87380f104c600442cc86cf206e044c43889f30eaa31841f283f91451318643885590da217d48688b0b02624922089c0111bea156412f82670b3219d43428c6121ce11140898a25107246641f283e921a2283a089cdf501e2004472783e507f2166438881610ab2080c2e6866d0cea1afc133811321f62232727c5990022097c1338df50e2205842ac86cf206e03c43aa826b0406393c87383af07be434408988a306ea22341f484c32255044e2ac86d10bea099c3779125022619fc768c06703ca072a6fac26704be3184873844501e206dc1318011116e2f1451a8b2d15ce051c2af859903821b441f285f521a249245cc4db987f24342630c3af07ba100c6304cdb916e28d45738b99073f16641cf4c61875e097c1ee83e50022336c2c186bf1b6a0f940db825f04ce318456d83f9107531860088c609b6b15648b189e099b7098c12f8267036e004451a83e50abe22dc5e28b2d15ce2d540a385991b7131862cc871a93df254c0f68b2c93cb09b4926437584da21420dbc1b7067715c41d7844907fa0f720dbc25f04ce06dc008826306762784131825f04ce00440db833b0b5e16dc1ba8acd0676218c3d7c7af018a14c477582168f5f157c3a2c6d10ce21eba19dc5af0b6e0dd419d88390b321d14507855d144a21968e88dca8e8b27944f589e70aba1a3c34a874513c6439435289ed221e27ba3a2c22d0d0a15741c183e71da2118c087874486770dd419d445f90ca0f9c43443758ae20ebc7d88d3d07ee49cc93f8efd22160dd417b90708677157c2cc8de30d960cec38886cf0c6221c4649881110a2133c1edc2f111610cee101855f0b321bbc2d08fe70c9a48548928e4b051506de2d786cb04c6097c1338011080a06da17ec55323ed06de0db85b70b5e0bf42678cdb07b64a14222833b13e6289422f89fd11b6240c7de445f8ab623844f091c910710efe101816b1f310cee2af8f0b06760efc22f43db875e0f6a22fc94b17722f2c5a581ed19210efe1df88b510c6324c1018f98877f3c2c1df845f178625145c6816b2191117e2af81471fde455c1c489228677246c8ab8b2285fb06dc19d8cdb0ae20ebc17e83de877f157c06286d11fce19c429b8203077e2ad41f38ada873f03146fa42b58aba157c46a41b7867615c42d786a5056a1a4a008c5af08be378c0db844904ce49f427b8011073e2de2366c4ed16b50046133927d036e112400882c90d991dde45a8bc31e862e5a15ac3af20e20c941ef4011836e113c224825f04ce117c2bc927d075e16dc91385af002249c46f183df056a452c15987770aa60d0488486cc8eef437c2d78de3075e16a461e86cc856b15e42d885a91c9e03f43cf82b5001a47f4245905e8d0f15e474b83de802300440db844924fa101413386cc873f160450441459eba28b200cc4ef16ed00460db85b704ce0f94224844508be49f427b83af244e098c202801100321ddc0a2848b1c8e44220a2c68710e2228c43f88b1028a0e7a343c68714532c2c79f89f28d0f20f48cc86870d8215f42b48f85169d20f65128f3f17191dde131825f04ce49f40db8449088a28d445b877715ce41240628b988eef18b43448bc523322cb200cc77716f1) (ReplayFast.packedGroup 6 0x2e148af8930834f0504062818b0b6e02fc31f8e2b02a6069c2ac892522c61afc55d87c314e12aee2da863f02a6166400885b7017e38ac492871102c2291c0a0855922c61afc062851b01e63dfc5bf4925828203140c585b7017e18fc7158153034e24940b08c6d0c5e189c364864715761f0c1378fec8f87062c3ec87c3147e3dfc5c34abb818a29c44748ab7828e3a92492c5b50c7e2494523c4d11a2524960a080c5017e18fc2db8e2b031613dc52382c91249291e27b8a470c921b042bf856905922d62523cea509ee051c1648b56947f134451f488d9d963c6c0ce8ef2828302fc0c582670b6e05041f290c711460fa44464a3f8b6216a4729848b23cd05061338011113202fc13385b721160504446463f8022099c31f8a3f018a050444c4a3f8b6e02fc8458267111a00442db80bf21162e0c31f8153147e03cc0a382030b0637a435f86c902c217c432690971da20a3251fc18b04ce4a040c585b7017e422c5c6463f8af6062c2db80bf2116477a307d0030515146e2cc8dcb0e2216840f281610bee072c033909688c3146c23143db871230a2102c4ed0e35054e05f85b72116097c4f0825f04ce08140088153018a21640a0c3a30281054e12f82670b6e098c0e0820504be099c42b818b1586051c47e81531d4908162db826304be099c0e08011031602fc1f290c7040a2b0c5608857028e165c47e83db03da19fa1edc25f04ce062c10280bf0b6e0f9486383db09ea2b121edc25f04ce02fc2db83e5218e062c1028aad04be0b2455b420587d2216c06289da834f16dc05f908b034e097c1338a3e838f111428d8460838302fc42989d3018a422c54e41a784c6099c0c581a703823bbc008856b0afa1afc33581c7018a1b4c4f441c784ce098c3698866838300441318267034e166405f85b70382422c41d41c18b6e098c2bd818b0ab20f948638aeb187619d427b84f515ee0b2458241a7840a09b40d38cf1025e353a0d3c2630af60f9410e80bf048603a20c5c01104ce07045ea81a7038e0f6c52385af0b6e0f9405f8d3b157615ac13682050c1e226442e888d0746062c31f84451985183e05f8d3b15c609b43078c3b8d7e364a571c26d07ca16dc2d788391436283c66d844508e52aee05f8d3b146a2e6406288b6948f071c5ea83db04da08140d3801104ce291c51a82170c4a40dc914924c948f071c5ea83db0022099c261856b04da15fc35f863b249a20e40798a1a898715ac26143db838e097c0d383db15ce15ac6dd89e090f70b341638aba90ab11342394645874645021edc25f04ce02fc69d8a3e838f071c12f82670022070452385af0b6e0f941ed41a7838e07041f2801104ce097c2db85af034e291c1edc64507b611ca322c0bf1a7621ea1edc44513a2080c4288a8301e6166482486250cf240dc20e909b1fce138c54a41a797aa004413381a704da0f6c41c8a1b11c203cc322924c87b708141ed8811128603cc880863d1fc6085c91780bf1a7624e21edc26d241e21540f68fd10512324c32484cf0c6a0f6a42ac26d0c1e191c826460f840a189c31d8217249a02fc0798d3b10a9069e9078bd50382004412f85af1d8227842af8c3b21ca133c55a8ae31216061c0f681a709da2b920d3c5a121ba183c18381a698772b842af890b02d63d7c7f18d9d0b9923ae276822c8df307b447544c3840a1192114c0610395071e0e083e50b6e16bc0e383a51d4216bc0e390a9089a0e940e083e5055634ec06685791e1e0ccc1d3825f1bc6098c2d885a905ee45fc013808b0126144c13f84c30aa630ec1cc82d30df208a456fcf9f01d9203e0f6880e92c309fc91041c7838e02fc77d48559706031450d41c78022099c2d78de3038e07042298855088a2b7c4b08b831766061450d9129245d25862cc80f31b66412451a8a0f07d6258427b8a010b0a28226d9c6250c5e19e4364841b0a520e8c2bf8b9895bf166445b883910ba080c7f3858513bf13dc441485d911a0fac43f48558b5e07041f285b708e5071e2d78de3038d1e9642a90e522be21720e3c25f0f4a07041f2801104ce097c13185b70b6216a42d78ec108f2071c77b890913be157c77d80bf1b662b7c0b5821b0c5e02c277dc1c107ca16dc2d7922c9def07041f285b70b5e48b42db825f038216a42d8826707ca16bc23c8263038e36cc48589e115c236742f24db39dee15e475583b323ca36cc1ef4ef78666033485a8ed2838f0f940e34abb89ea13dc55d4d9d89ea2b82630c0e901da00e406c4bd58b52098c12f8c611c76367477285af0b6e099c00881c107ca2f5469d80bf15562cb410b86250cf221c458a80f308e6111420d852908c93b960ff820104061ed451b4ed38f6a38c44d04dd7830a11926cecdd718c207041f285450b5e16dc6ce8ea19f4211e2727d1fd19f9375e630847b1c76098c12f80111a76122c76080bf1bae2a8c58f820309da3f9a6ebc55f1bad38ee13189f29c630aac1d24bd59a7602fc1d38571241e49fc18982ab07ba47f4267868503fe2f5410b89f297ab2cac315869517aa2c8a6fac4cf1bbb2c148af890c98c3070463083e50b6e16bc2394a4d81e603145264dd19ca61cd2661c46f06220f82630c44503820044133825f04c616bc6308cc31bc621c45558b1516162cb407983eb15ea0e3c58084f71df5330e008825f088a099c1318cc299b7)) (q (ReplayFast.packedGroup 6 0x11862db85b10b521182271cde3106d07ce0f6838903e509ce2d7826304be099c0c58007030a09cc42d882f108e228413686cb099e201c44d84c383da1a5a139c5af04c6097c1338007030a165c1398837104e2094365826d099e1fdc41881ed09ea42c2139c267000e09cc4278267000e16bc131825f030a2184136855f0b2e203c7ce834d89da22ca139c5af0b6e098c12f8267000e06142cb86a50d96133c1a687fb040609ca20fd15f109109ce3ff880909ea43147f3827310050d362af8267069a21dc0f68c91114d0d362cb915e830b165c414886f0d96133c0a0c7fd1f1a455c4354103874a054c19f4007869a040c00382030b3205040c580112092189433c9037098617c42328529030a03cc7f3909b083e138c5e145f1a09218bc3648f848987062c13388a30206050400390490c5e1b247c2834d8206001c10185990282004413385b70b6216a42f8834d098618e432f868d059a1bce7f386f1858e12d2346c3a70de21bcc346883e8cbf412431685f5040616643d38fe716820b3427a8ba88c73040c0a08007069a412431685f50be2004432f87a70c71197e0a081030be2099c7888007040616647f384c3209218bc36486f70dea21cc42184f5110e28fc7bf88888c733c445c1434d8be2040c00382030b32050413186391fce3c4432f834d0dfb13d4582465f89ea2bba1a6c1030282001c8248625206e062c008826304ce080c2cc8fe70b6e16c42d483f51c560b1c93c834d0dfa1d144358b0f0f5a03cc125826b0cbd1d1627d84ef15f90d36824862d0bea189433c82030b323f9c13382630ad6404c27a886b161e2bec0799001022a115c1a6841c8dfb294427d8a4a8d1b0e9419f81c7055645fc8fe40b5880603a46308021076602d446192008c73098c2f88103000e080c2cc81411fce18e416682d309ee2ba231ccf11161517c62f8818b0fb2040c00381410022412431786c90c721a340798b3f0f96130c53e8a3f1efe2e72346c1030282001c824862f0d9217c40c587d904ce21d437e84c3108e28fc7bf889c8c73062c133868d0c72228a346c1030282001c10180111bad18e60818141000e412431282030c5a17d433c85f10b32062c7f38115168e0b3431c834d212a2e3231cc1030316099c16682c90b0117c60c58bb909ea040c00381411bfd001e2f8810304be062c0038011159e165c0a0863915ae19fc27b82d3157119fe2ac8de68c7313d493145f18206097c0c5800700222b3c2cb826710b60504561877b155a044427a84f715ae0b2455c41118ab21d12003c25f0206050400385f102220fa431c8a3b0cd315ac6dd46398be2099c12f80070282040c08883e910ae18e4563856911fa07b4110463984be001c0a0810304ce062c2f8811107d21e543cb8aad0af628fc47e90ff24d90446133825f0ef6215c0a381108be3001c12f81030282098c7888a9c82a70aac8fe40078022097c081814104c616dc2d885a9000e2a7c2cb81530be2343451b45f18022097c0a081030b5216c42db8263000e2a7c2cb815319de1e3c3c685f1154a15a48098ee52116033406a90b5154613bc55345f18b5216c42db826304be001c3c7878d08c30e9c8bf81c7a1160e94155926882a71e3c3c683a707ca0fb48638a99058e0b3415e8a9b154649a427d8ee91ad22a948bf8a36800f097c1338863020605040a38007022304441468c090c8e14ac7224111828e33bc2c186c70d121182003c1470022097c08183ed000e1e643c88153058e0b340f287930f3a13ec33f4007828e040c0a0800703ca0a3432386490c4e0442003c3e507da062c93c8147020605040038fed0c8e17c431381170436019c0b081ca82a7004412f80610f321e440e582c7059a05843c9879d09f63b22003c26b074e16dc863801104be040c0a082630b6216a432f8153022e019c31c85751d822ad416681c71e1235a40038a428c73033412f85b10b52477402281ca838f097c43d41538be63f8c088c6c11b61040e12f89e102a6062c00882670282097c2db85b5038e18e45088a0b074603cc2cc8559078219a433986710cf217dc36386d1212a106c0888115065e0d34222806714060dac346875f020604bc6c2475f87663e8c1f285828d1b03cc75583b301663e8c070812f1b8d18e60a9818b0022071c50880f30ebe098c4f587d90b6e16c42d483a7211603341fc80d50d1a18e435f87771da6364c4e447778ebe1f640c48f7f143d18e631d8639249a092c4e4853722ea3e1a346c75f0fb209ac136865f1391071e0088a1b04c605040a981c7028e38ea32fc0d5074e15e41d28ed30556154c5149268838f16642ac90011cc217cc2fb85f50cda1a34325865f13e60a2c146826d038e283c19f89d08cbf0fa48c1415384ce20e20a0c63f031605040a991111449054e31f818b0282099c0a9883d105d054e131814113e6054c0a082671072051c1378c228c7f16dc1cf41a78016197a0a0c0bf0b6e422c0a0826704c648520a0c153017e15640c580110b6e18fc7158141018a069c49287770a3603cc5be85e5125d24ce27a8a728eef050405f863f0b6e38ac06281a70eee13d44994777802202fc0a9863f0b6e38ac0a080c5034e1ddc27a8b7c8eef062c133877702d605123bbcc6d0c5e1b243bb85290afd1dde63686250cf203cc6a2841f09c61dda492c5990f87) (q (ReplayFast.packedGroup 6 0xbc2061c2030abe031c0618de3108e15b4136880705e218cc31a86270c761ae43248f5f1f02121c24284830b9218540d78288838316bc07981c1170e378c53891010c7a24c431a82f08283045405c800703160044133825f04c616c42d485af02822a845868869163607cc58181c1a45e03143224141828200441318b148283098c00381c101722c942cb81150abe05046ed8b208283098c00380b9028207045848b250b2e04542af82cd15e60e2421291730a162ca2212c4f705a62bfa0e0c0b90282098c2d785a90b62097c0f98b0a82830e8c2cb818b04c6099c08a80b904be16bc0e083e7084a1274214845f21ca050224ecaa51532378c8728a37154608042b68184885303cc526922f08ae22fc3124425800e098c59641c184c6099c00881b104be001c1dc85b70b5e07046f18b13155107060e083b91075070642981c1187210768c29182822b098c08a89f2830b13d437541158b5e16a42d8825f04ce02e408a81f3031600441318185083907ce0f98d3c830b16bc0c28de31196236446b88cd028e03cc26141858b5e378c0c2830b8b2e16644ec41f3880a378c2b883a724fe0c2c8ee8428830b07b424e81850c8e0a34144814704da27220c2c63b084a061450889c901e627920c2c1ed028e0a3432486350be243940c281f307ce283a2f8c9cb05e2289a0c2c9f901e6061224ec1ed13b6275c0a3828d0c8e08b427a89dd21ca2754230c3e703e510a618991fc884b156c27a9162883b097c1338827017220cc08a85af0fee07b46f18825083709b483682f087b709b46c382f0830b20ac0a38184861715c41d383f707b906164ea89e3098627020a7c55b104104560038a348173001c05c8a3504c6001c05c8b2d000e02e412f8ae7000e004405c8bb3030a00440c58007017204540a7830b1be21e9a185c7d90fae2e84079827308c22a2a139d1771fd227920a7c1150316001c00880b9030a097c0a78ad915a62b2c0a382730c8e0a340f6890884e70e8c33583c0829f412431685f5028603cc5d9414399362f1208ac00701720614062863f1731044e8458b8a817306142ba818b0022098c2db85af0b6a09cc2cb80b9029e044c1f2858b099e04540a180bf018a3ec43e185b704c6062c0c282730172053c2d7811307ca16d40088115028602fc7d880c50aea162c26780f30abe146c126c4f51721050e079830a822b15d41f2858b099e03cc10185970d4a050c82486250c5a19e42fa9001022a019c126891122be2c5a126c3e50b2e115c7f39117083610741d0832f0dfa497c1ee8fa506d5050e05f80c51f623772089c14f0172061413985970316098c2db85af049a044c05f80c51f6237d4365411382860f6c69e811316050f6e2678911162e05ac27a8cd08287412431685f502864002126c273030a053c07980b903160934185c30b1be2326a185c5af0d9603cc2cb84cf0abe16bc6f190490c4a3f8c81b89e50c722a12126c273030a053c07980b9031616dc2d780bf018a3ec41268de30d9629c4267893104da30645c2424d8b6e02fc7d880b9030a0314139814f01e6157c2d78147049a133c6f1851b098624ca126c5af0d95053e05c818504e6062c133825f04c616dc2d785b5029e0c2c1ed85970d96133c12643db8b2e1b2c35284cf028e157c21283db03e61aea212c8fb22be2aca185c1c11542165c3528a990712157c1858aa309ea050c212430b899e491469e8161193a2a720a7c0b904e6165c2ba825f04c616bc1f2858b099e053c551915f11f1053e2d7857507ca162c26780b904e6165c0c5825f029e0936480915f15ad053e2d7857507ca162c26780b904e6097c2cb890b0abe07b46ce91a88173061413985970aea062c12f82630b5e02e44ed89d3029e0f942c584cf119a27740f6855b09ea46a20a7c9d3028e1a944ea81f3119902e6139818501e616bc352818b04c602e44fd89e3028e130c6f189c0817309cc0c2818b0022099c12f82630b5e02e40a7824d13d9053e131825f04ce00440c5818504e602e42d7814f143a093626786ca829f098c12f82670022062c0c285af04e603cc05c84290aea0f942c584cf1206130c6f189ca817303cc2cb85a90b5e02e40a78a250ab613d4432414f8aea0f942c5855b13d60f9c27a838913ce458c2d085cd21ba0e9c93f86850cb6190434582e703fe1274185814f049902e64f9849701e616bc2ba85b70b6216a42f8865f074e0fdc7d8927f1a7a354c3428e0d097602e471c8e3f033e0374658465f8ab6165c2148a0b0746435a31cc4f50b9910a621485f181e616bc46c81470986378c46544c384da3fe44f242738022097c13185af04e62a7c4f4890f0b321b2c267915f161d09ce2d781850316004412f85b704e61a946f186cb099e17c45678a7d12762e6c13684c28be3051c2f88ad1127a29fc0f68d891afa0e7c5be45f18abe051c27a85f111fe3ef455745f18b32372c79584e384da1be2139c5af13b228442cc8de30d96271c267826d142613d42ad8f2a830b098c0088267030a219c4168007112e097c42c85af100a378c3658845099e09b42618890830b001c0c582670b5e09cc0c28de3114106162d7825f04ce001c13984e30b2e061435288610e0a1c0c51f88a909ea31ac38841858b5e098c1338007030a09cc271855f0be221f44078c91116517c62d78de304e5) (ReplayFast.packedGroup 6 0x47c02784031de21842207c56d0f12025c0468009002e3b840fd840f0b761f9c87281810e5601340258cb3030e04bc6f645b1882a16c22e4c4030772012c00a80090b630364073453389f614ca2b6c24309c5146e02784032439132e20884ca89c7391c20184cb809603b204cc099012e013c026856f0995132627690688987068c67144bf8ab6376a25ec5690ad623c225bd2231eb1083e2a985490a9e1554264820f1441127675d85891d89122677582170a6214dc6de40bb81760492242c5731ce50ed65b586ab0a3d0a962b1859d2346369a086c56523ae0f14022410b891e05542554109821204340858daa8213347c0848d5484e73a6c22d8f7082db05b4608413b85c20b742808d128157012c01d81551d7a02ac02f82730116023c88e8577027612fc15589a11aae0d9c8078ebe8277121401d80ab00be023c88e813b096e0ed407182a4890b02ac01d805f011e447409d84b7076f3a040978e0a876b02ac01d805f02aa09cc0458ebd00960f941b4413b807602ac02f808f223a05541398ffb0275096e860825b20110de63f186e10fdd0da62bc83df19fa15342aa83678db612220dac1d10b5611e2087c3b7021d064e46183b11be5043e1da8026806300c4087883481570ca4055413b82aa0da40c040ad918e07ac48c40ab807605540c08155032647c425680ad02760bfc18a84870156384c1b3806300c2363470b8e031bf6374c69b82ed006206d40868cab0ca50d9e0c981df0d620554055803b1d7a012c39a91f1097a306c8f2419380763af40aa804b032612140ca91ff012630440c084a323cd064e0aa85e7062a00ec0c084a3023904ee0aa803b06f204ec0c9809b0302036e15680da82770ab40aa803b090a065404d818101b70b241a040ad890e175c0eb83670476327a055c12f0156405409d8e868157087418a82ff02aa00ec02580ad032a47fc049809b03020afc1648735068202ac06d813b1ea1036e06d85ef0c86415c09d8f52815b0bfc25684c3200e121425e821d090e00ec75e8155009604d40c080ad180612746cf44c3825e0c54747449d857e018c39a80bb23b1121e24e812f090d127606e8e0a890f03747404485890a00ec4af4485862a0da2230ce9d1d1e12bc7354115a0e6026c08a445f983a304220cc4830a16106222bc5971bb50106020818088ab16645734429885204d4097813b1c5110a6214812d026e3752214ccad1b8110962af80c50e25107e26a861c84b7303c12d431d863a3fdc25d80251a42023c0ca437586ea218a1edceb51ac206d47614361999e15f21a6c56520cd0bc67278fb4852b0fac1f489868447088c74a845508b109ce81e805e82d325140b48bb88447115c22c41c18ae213620d7c60911c205a60b3816883170ebc1ee4185852a09f20a1c431089610b20a0c04912bd0456054839c822723b447a83e911d1031e61581a881870d848738421079902e60b58cd0802313dc367400784ce097c2db8007017204540a080c3018e2184457859904060044445908b017e41243128631206e06bc427856d04da279409a82248023030c12f8267000e031c43085990316004408a855f0282228408988972156203c8d441179f2e0cd44c941138186099c00380c7069903ce16484de818f062c00380110186050408a80b904be031c56c85b7022e2e2c07980bf022503ce5d080f30406166413981af1515045e5d080f3018a48bc31685f50285031e00380110186050408a825f028e031c08b8185219e250208bc1c101e605040a380070186097c48490cf022a050406380c5028e086c0b092190ce619342fb828d1da2045a0e0c115018e03140a08147000e0044061825f249217cc7f1866d243206169178ad2818f031c0c2825f0186001c57341858b6e02e40618141028e001c00881150b32080c0c28bab128206bc540856d030e09b411141af8206422c16680bf0de5061608a814101e6051c00380c30abe02e4261851b152e040c16686f0818f001c5cc80c38282045405c825f0b6216a42d781f30186031c0c281af03822b32111c223051507062d7826304be02e408a81410b5216c40f980c3018e06140d78de3028e03cc725860e835f051c52680c507464504062814722ee086c6f188e302d6396c87284611471061606385970282099c2d785a90b62097c05c81f3022a378c17881af030a1fe441f90e5083d06be0e08802830b08042cb83a3030a0f6c0d787a487b721e4872915f114906163ff880b21ca15b40c2880885e316bc6f1814104ce16a42d8825f017207cc08a82f10ff6200c40587f9040609b41ed856d0c66191c112812f05150bc62d78de30282099c2d485b104be02e40f982f107b6191c42881ed051209b443143db81860f9c85d80c685e3222442b81af1085070643990e522be221a063c1410022099c2d7825f0172031c42c8893100a378c42281af84da0bc431a86492099031e06185af0b5216c412f80b903e6050400880c715822dfc49781470b5e378c1ed8a6e818f030c0a08147002216bc12f8115018a378c0638d7d245e189c32384e30515031e51e88ff03da3622061c0110316099c2d785a90b62097c05c81f3028204540618b9d159e24ec4478b7b245e189431882f11bc629f2061c5af0b5216c40f98adb0b2e16bc0e08885113a0e8c0618de3108e412440386250c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd323e9c48b0aea0e9c19982c505491f2e1fc873482431f1c09047c9818a347a3e3c52f07791f0619a87c08f872f646084615858a18523dfce0911711ec62cc859512e91eb613390f08d9b13dc366477387661dca3d4c5630f3e123c31f47a789f213dc4ca47a5887a16fc7f0479d8a061e6a36acc2d1d2e1b523ccc4ed09f226da3cbc4ed09ee2dc23c4c595179d1e061d5878085430a84239810508f10c7e3cb831f1a2616cc2d584790f1211d23cbcd130b6616ac23c8473062241423cac4a306cd1e4e3078c768f2316544a8478f832a075c0e6478da3f623223c4c3d320a11e160c885128f031aec1cb477f880632523bec59915991dde06580e68eeb24dc1f4898e8ee715e4912448d8c1e1ed2119c579074e1d5a085c5530a8a08d4085823285e31234178476b8c1e009c1b383b3203a02f2085c10b23fd1d9e7208ae08ec710c42dc45e984ca17a21bbc2e906ee1d7a3b0c0e901da00e4721475f88663bf23aec04302551d5e2b285570b4e0f323a7c5f9004d1d1e84c8b6e8e8b09ec04e473d800e074a39ac43f0e6a0f3416086ba8e6b0b541d5449189261242398cc7f01cd12462a884910d760f32020c1cd00820742396c33305bd1b5622486d4838b13fc0e2472b857a1aea393c20b04691c8e27b85ca8e3f08ec20886b08e33063c52b47178b2a2f2a38ac2f707491c361d886a48a37146c597470983ca014a383c61d0c891c0e21f908a8dff11240c546fd887611e237cc2670def01fc22181268deb2d2c50084f50bca248a379c5bf1d8d1bae3758b548de316fc15346eb88522d2c53084f523191ac66d286b121d11ba62ad8e268dcb023c83e46e1a0121d3236fd1770db702fc736456d84ce15b2365cc17039904360f5910c810f02840434009801204321b4c00906d1043e004810e86cf00241b341938012064a152c0090549071e00481c6808b002402246bb801249a2343c0090d0d061600481848d6f00246e840d78012035a358c009214d1aae00490c2816f002405b418980120622352c00922351a5e0048f9a8d1b002466c46858012476232fc0092169196e0048e648ca700246d346458012471a321c0091c9918fe004914c8c7b00249094635801246e2319c009241918b60048ab08c4b00246b6461d8012465230ac00923c50e2e004838a8c1f00244d04609801246da2f8c0090eb917860048d5e835b00240d645d780121cd22e4c0091f7104160048104813b002404e40278012009a1d5c0090755060e0c1869c85130a240f2873e8b6310a438d41219f7614a48ae402d8a66149c2948121005915b6282807f03a5146e1c38b3689c70fa438d44cb8ad242da233c98d04322802214c59516a50a3e2b883dc823f098471e409789be12aa046c18718b1013e05490548013013c5ed8008809b1494297913e80130024395404b8aaa49d200bc5bf04ca0a9a004c0091c8d00562788ea28013047c02780090476132a004c4670f0a005437480090efa1e143a7856d02d61dd2004c04f087a09942df8c13012e023400480170ac616e4281850103ee1cc4042878103d2421c04c86b70efe13440d9401588ce012c0268785009e098c08385bf18260054004874f0b0a15b43b980d909ee159421c85e50b72140c3be404d89c6132a025c097011a013402581f71a6a3334233828f0852013c11d87848853013c214851b1f1e08ec3a7451b809e08ec3be44298e5a43fc3a3428f8a36041c02785bf1826158c2d885b90bc20a3c21445b1802a002421c80d90adb10443e9451b8b6a025c04681f708ce013c2df82a70f12138e11d804e893315ac029446788221f4c05f87f11b261afc31391770ed5103e2858d3087730984233438f84da482c7c0404f809e15e4271804f047e1fc41dc838f0fcd02662b48098871f1ec439581ed1efe1b243268e47009e0134144826b071e08e21dcce47009e15dc1dc84d11b850ee63f087b10e5607b439584e3009e0ee411f87b1081e1d9c0b582890c8e1a443138c350c45103e39584f50bca1daa1dcc04f1c8e01341358707071f155428d404f809e391a04cc4ed0a164432027c04f0f920b346ca8099009e025c04681fb071e01340258407059a1c5a1c7c09909c6135412140998772013c3c487b1012e0234026804b03f6026438b85b103da32cc6c986c90c9a04c41444099858e138c5a687890772012c271804f0b62102c07380bf048602641c78097011a07ec24c856c871f025c04681fb009a0e3c3b0871f0fba08042078c531fcd16c60258015001216c43e3449987721e24271804b0816039c05f82430132103c24c86e50dfe1ecc36f44998f62051c3ec85bb087211e41c085c90932464c296872322ae1d8a2e4c7b10d321a4431786ad22ee148c0f6870c8adb01340258cb30e4e2f7c38b440f89ea13dc3df43b9881e138c121804f0772172416680990ada0e3a2e4c7a90e790ee627183b9071e15b4121809989a602622b6c04f0f62156c0f687170e461d5c22b87188773138c1218c130bde047a1c7c7b103da1c7a027c40f0b921e2427187b10096013c2b6856109a613542c39043017e304c0f581ed0e1a1c8c384871f22ee388423e862b0e2a1a54016404f881e07942e483b91826013c026804b0012005c2eb832d0ada047c1c7918b0bde05ec2038ce08bdf099c28191da8baf138c20a8242823f) (ReplayFast.packedGroup 6 0x15fc35f86270402119405f918d0c3e46bc40646df8f6e24d2351c56b0ebe15fc35f86271466047c1008465017e01f48c6861f235e165c49f875f146608042b58465017e36e230fc9ab103e269c7a18db9133d186e4be8b1910da3d0c58382d315fa3adc03582cd23f22bc2299c56b0a6615fc35f8627023e1d7c519820108ca02fc30d861f0d46229c3db8d3b171d1a8e100856b08ca02fc2bf86bf0c4e3e3c40f87b70d2334ec4cf461f8c3e15ac2bf86bf0c4e435444d461b8ebe047c2998a330c3e08042b58465017e15fc35f86270c3601f434888a70f6e1c0c5c746919f1e26ac40f8f430e06267a30fc56b0afe1afc313863b0d7a18c4364864d071d186e3af811f146614cc3ac861f00fa186a30fc759191e15ac2bf86c90c9a1afc31d862710ae1ec48c645338ebe14cc58f45418afe1afc360869110d114ce3af811f0d4625f21c6c06122d9047e1c6811f0ebe15ac51982010a660b4c2328c05116914ce3af8a330402047c1c6856b0afe119435f86270a8214cc06288968a67229c2b5857f0d7e189c2998a328a8315ac519820108ca02fc3814533912620321c6c75f023e0e342b5857f0d7e189c51986df09ee15ac2bf86bf0c4e15021c6c38d0ad615fc35f86270ebe22ba1c6c38d0ebe047c2b5857f0d7e189c519853309ee1b7a299c61f0ebe047c00383f90e5e22042998b648e5f13dc1c645338ad614cc2bf86bf0a061d7c5198c8f02c2189c8bb80bf023e15ec11081e503aa0cdc792438d823e15ac2bf86bf0c4e0e342a046df91021edc5ad438d8c3e15ac299857f0ebe047c36386890af60b341c6918d0b2e10a48508b61112a051c1f691ec8c3f047c3af84b50c3715ac2bf86bf0c4e28cc8bb80bf0c3615062a0918c8c3715ac2bf86bf0d221b046dc918d10d23522299c533023e1d7c436856b1466080423280bf018a34ec58345338ebe2c642bd8533023e21b457e856b146615fc1008f4308ca1b1458380bf0cba0fe41668af107da0e0c187824300a203ba299c5330ebe2bf458f875f09f6047c436856b1466080423290b7017e0314588872f160d14ce3af8afd163e13ec2b58b190a662c1c3af856b1466080423290b7017e36e4588411f8ebe15ac2bf86bf0c4e047c36f8a32823f1d7c5bb84f7023e463460090a51e15047e3af87a10ad615fc364864d04ce15ec7f5880f0a06186c5b28b5b1466323c0b0861f22c22af408f8b608c3713dc47a880f0af6463430d90a0901f3fac3af87a10ad615fc35f8627114a203c5ad887d146613ac5b2856b0afe1b243268267191e05848b0861f11f121f63af880f16ca3fac5ad83e90ad615fc35f8627114a23ea407c75f0ad615fc35f86910d82203c5da84fb10d1203e3d0875f11ea15ac2bf86bf0c4e22947f5880f146613ec275856b0afe1b243268267191e058430f8add1c92458443e48f59fd615ac47a83e911fb445485b48f58ebe15ac2bf86bf0c4e2294519856b11e923ee5198b6516a23e542cc88f990fa392455e48f59dae3c2c7248c008f431d7c595445d8f4204cc22e48f180c2074a474c2c721d920f6268883c86b30ffc616844906b211c246bce971c1d23566e7918c871b140c003838c919b13b48df461b8a06001c2b1861a823f140c2b1811e917f2f7484081d4841b034c12f9113041a1aea45ec25f041922ce2ca90bc841b083472b8fd485d30ea48ea82e8915f34ec452d133146522860a78a908ebf16542e7c4ed23190e3e7af838f0b9e46bc3af438f918a0e3c483489b928e46bc4d8480f901e2e3a44bcb8f126a224e0b58f5e912315643dcc4ed0f71223e2ac85cc9117122c39c45cf8ad63d7c2e7819d1ab51cae268872a823f170408f422d845a2352102c595040922262ca918c82cf22f46b5816712ad0d560358354910b26ac8f6899690af3d8c42b487d973e2e940168b6086ab0e141aa487b89e613c44b542f189160bc243cc55f19ed047e2ce811e805b0fa4016487784c6473a0dbc3f3036d216e292885a8bc30b0c2f0442789a2109a288c4d10a2121d62df925a81ef008c07b45938b4e164a01bc5a90b4e00dc01c812a90e7157c8b1486f8abe447a274c59509d121ae11e909090d3156c70846538b3a194a321d2270c85219e2b8925e90cb133c6d1486383ae36da42dc59f1c5921661d68f5a8e2316643884295852a262a346cce70d1919168dd864490af0e3c56e485389ea13b4547475f84da25d21bbc3851f050a564c2829507da2672026c71b009a07e21a0c75f0682439c1bb43c58aae0ac41e2922a909f0be426648499e161c6a1c6c5c10719210e21e908701661d3205dc5b30b4a155c8eb80ba907b144450c8426907716ac2d781cc906b0dcc2ba82f720a22482419c06706a90d36275834d096920c6208882f8b7e11e2416c5bf0b0920ae19a86a8905327241f489c486e7109c28881df06e5209e8a78bc290432a1453989cb1e862122395c2f71ca6122c51185108817102c39583cc901f13ec5ad45418b2a1f8488a8c2f0f6e22d2107c541041d201e2cc8595120d200e1d191888fff165488a83e917851fc65ca83e9177d1fbe54383e914e91f9e42084f110991f8e54683e914f513f627e896f09de25c227ec4f309fa2a3a383c25d0e0d1f862ca8a948a2315d428847dd8ebe43423ecc7d9130613c44c447d989e613fc59847d78a0a)) (q (ReplayFast.packedGroup 6 0x2692397c0a3072a07a40b18c4b1d861cbc1f6918d0fb11cbe625872f231a296a397cc4b070a26c22d8c3950bbe1cbc2d8838918f21c6a397c96d130e26445a8838518f11bb61ca85590b1a260c2f591ad03d225641f6895c8bd70e148e089fa8bbf058c59d458d8b06256c362865d072a16c438d858d0a4a47040299065189d16364ae8a03070a163225ec4f714050d561fc80a30f1a0e541aa84bd0b2e1494298842908ca20a405f8c7921a20fb449d44bd8e36463447683ed11cd0d563c688d911a21bb4331835481533b2c67f81a31e35028e166811324ce494c1b883990152028c2ef84bc8a3b140c0ea44bd8226494c93383710732022c25e87d3081210e442c82e911a512f66e7811324a6499c1b88399011e029c05489c11a7602fc05183810af6137c0cc84070e5e12f42bf86bf0d8a189c33185d106aa14746dd821b123e32642f549c18226494c93383710732029c2048bf5011634ec06a80cd0cbe02fc0518381050a15ec2c186bf0c4e373c2ed89c109be270c85f87389387044c92980a3015210246b1896493833b6c6c08d1903760012469cdcf180227044e147f794020e1450447cd8f421f321aac8d3117223441aa87f6938b463453d49c3a31a29b24e0cc01231a29841c28559231a1a3c33288511bbe25ca4d8d18d14c9260e50183ed13e9243e27b84f9121e260a4d0c2d909ad26762db81d48ca715d432949978ab21e342e58942932b07e41f58428932714946d047c78f8e19d2365c18d0d950dde58589a316ba0ddc59e498f926225ca4c5c5bf0ec524f62768ca8815b24f4056498583da32920aec15d0cbe024c0ca44b3896633f24bfc0610116024c7124975803a007c24a450f8a1e11e249ec1ed1279257e5b68ba7066a2f22493c4f9124d255e62f8fd4928f056483d49418c023b1a3f7c71b0fde42da0c1c335030524f60f4897e926713e427a88c083071d040c18b6a9263364c7ff8b6a8d6b07b435a492f84da48c2454cbb71152051c590492783d24432492d00902490e2e1c58fb6924313b4623491983ca3be248bccb708f102de05b83dc9223373c38d47ef8ad215ac3f7490f87da2642484c55b1045241e27c84f51365240e19084789203044c0578a5f096d23fe04d828091f72b6c58e826d151923e66998b9689af334c0e644b789ae12da47ad18d15211cee39d8d988f470bcc1f141ab8e9606ac3d1480f9ef2203a46bc4f709ea2db2457c5bb0b1d1d8e2cd8762914f3d5468483031e9d22962ad8da8914339c474485191d09226e2858bc6863715242aa83dd06360f8a44bd1c30afd00e601c8fae91270aac39647d98fb22952107c2f9041d22160978be090fb02a41b8839890f702bc76a486985563f2a42bce9506063a3a386cd910e1a009a41ac02305c120a61c48385124d208674c812d1ca9203e599838716891f9e608901f20323cba3ecc38714b51f0621c879a8547312488282a28987130c67a8cd703423b12261ceed09863aa20f0c1e1050500ae6a0800100551e86054907e8e5f33140008c868e073ddc79885191edd1bfe495833512811b7e04d82828db7182c0d446a38af20ffc37f469187f61b5230fc59b086e43c2246c65f091913f65a789b906ee2dca174c3a905d20ab42174189a1fa062434243918ad21fc21c7c4f714d1047e27c90b68227047c54a811f0b2a13b41c8861b02260e3c27e84d11069186e38d8a7b07d62982299c449185a0ebc46b44fd89da16548e190b688d30fac79f4391823e044c2ca8d3b017e13b433f89d0827f02041c88478822f11a433f4113822604fc08b811f0af608141648118822704fc08f85950af613f4299882909de455c08944fd827e045c08f85950ab2160c35f867509de13f44e5882114e61b6c3bd413f822e0b4c1c74117871e165408f8117040a187c278811f0ab21a3c2e8857b023242dc2b487ef084e044c284851f237a07b45274117823e0e3c7f58595027e21ec85b871b0a520f94348861b017e4344166811714aa0fb453241178b2a156408b884712da1f0453e461b8ab21b442fa867f1392270c412861b12a904fe08f838f1fd604fc36f86a314ca0fb41668a548d470f9486885950ab213c436890b70d46199c29482cd022e211c53e833520de1eaa08bc5950ab213c4368866707da045c52c46df8b2a02fc27686a3a16e19fc2b489c9139a0fb439589c08d23293c1f682cd149104fe08f8feb0b2a1c6c2c184f10fce1b1c3648a4b14ca1a243269199027e3fb230fca6307d2299230dc147208d14ce8198a72871f047c45042218fc61c6a08fc75f1466323c08f81630ad60804232838f04422034062893484431d7c51982010ad6119405f8d3b0441047e3af8a33040215ac08f8465017e0e3c110881f018a1a421c7c75f1466047c2b585330afe1afc35e86c90c4e18ec318864d071e15ac1008465017e39246008b49231914ce4be856b0afe1afc3138532844308843af811f146615ac2bf86bf0c4e1b2432686bd0c6218ec1c7897d0a6746bc48b42218ebe047c2998a330ad615fc35f86630c4e3d7c03e861b0d8e1a2430f86a3235e13fc0de86df05a620343db822117111b7e49b822111011a8e4d5881f1e86051c4cf82d3059a1f641f688848c3f1d7c08f8a330ad615fc1008465017e1afc313807d231a187c8d786a30dbe1d7c08f8a330ad6) (ReplayFast.packedGroup 6 0xeb48609063187a15e48fb40cf88820994149874d0256033c12d451ba2720b1416c860f0f510ef60518689046211042b180a5077a140c3cd847598220a4c5f743bd8d1216fc11884410f9a028a118c0a308ea08c400b81f118fe0ef411d80e4877b3c2c05f871b0d9a1dec52242318af61a2400b80a308ea07c463f8fdd0d7209940f2859d040e09d41188c3d0742160c35f866b077a1b342ed851b070a2d72118c50321b21e3c26f84c1047608c235cc5030ac61e948058bf08d1b08ec01c445da3ae3aaa01cc45d07fe00e40764689814611d418fc50304c60c7a337c07d1091028e05184748c8710243b0925288eb005c3f98614879f11d41e784788c7b082487743e38e1a009c2aa82f907c5186e1d383f90af20f4230acdcf1091028e28180a28217042c25545df887a210c370458d87fe0bc225ec23b0de1126610389570aad11761ff80e887e30f941ec40eb87ca1eec11d80ea87b308ec076431f83e2423c0e942af855e40a2110d1e50bad04061928902810f140c13284410ac616740804017810e3fac00b838f063e1f84110431f810e044c2b1843d063e140c3cd8d510a9613047d68359910a2f9218fcdcf002e1f8430d90b70ace470c174c4d1063d0a4616882bf0c79040616282d9039a0a4432240178202005c2b585590afe1afc49486750b2e165449f41fd89da0fc200bc1fd010e044c00b82e91e1604042b58929216d0ba628184371aa2099c07c84bd21ee0ba416e82af0c8507f6043801700fa04042b58dcf100e42da00bc0870ac610f400b83e503fa140c089879b1aa243a443a854b06e240c4260422585b21852087c10f0afd07f60fe81010ad615fc3608996802f021c21e856b0ac615f435e8631002e140c089879b1aa2152c60884c104d611747d6820117ca04bc11240179b9e15ac2be86c10ab2005c1aacc010b99043e60086c1111d005e2b5857d0d82021c08983d9002e3c2c6e7888e82030d54087856b0b1a126404381130202140c2b185df1aa215ac2bf86bd0c620d643d2857b0cde291c8ef466f810e044c08085030ac6177c0878d510ad615fc35e863106b21e9424c83e921421afc33583e50402156433783a30d720f0423d80bf09823eb4073466f973e24c45ce458d8d9a07e485b4499821e021c08981010a06158c2ef8d510ad615f435e863106b21e9460084991a26394c05781970b1a1b3447c910d1dbe0674783458d8ad615f4362869f0d7e19ac369858d16be2dac5b0458d8ad6465a24cc57d0d7e198c2818087022635441338fad0cde1b343448a4716ba12642c6851a8d1315ec26f80af11f20c948868d1b03463b72337c57d0d7e19ac3698b631802465a1acc54b182213041358fad1ab62fbc81f8c5717d9043e08080870ad615642bf86c106b2044c0878f0b0b9a18d627684f716ed0fc627b8abc821f10dc2818d5104ce187c71a80f9097a436487b810f0c850d6604384370b36140c2b1879b022504061ac81011d8223521acc5df0ad6350c0fe857b0bbe040477a8dcf0f622d420fec0870bbe15ac2bf86bf0c4e044c8bb80bf06b2421a080c5df0ad6350c043807d022607f41f28875070216742b187a5002e43a41a18da51b9e177c2b5857f0d7a18c44d4805303ca1bcc13582771ab604043ea899b066a26f20fec563010e044c03e859d0f4a005c6e785df0e5e269c5a8401780fa10f413280f907e243dc0fe90db002e428c43a45eb85a20afc31a44bd886e307c07c82d1057e1a34304827702e911762818d51146609942b187a51316152c8cf8a1b09823eb45f9833514110f662b187a51822164c80c912286ab3fac043411987d62802043c08708ba046453d87e1071e0d5408889d086ab1f841c78559109a209442087f906aa20542e690b702c6427a1aac1130ac6098c281898b108a0e8c19a835507b2212a1aac503148e20fc1f5866f06a1046622e838f010e15ec2ac835514e229dc53183870b2a45cc3f7871b0a12109c08c438f89da0e3a1aac35508ba12f44e48c2f09c512f60628f430cfe1654544435588ba044c4268841108e13b41f483870b0612f42ed86bf04c6140c0f2866306a9117604385590ad615fc360845d0d9a44542e6445d8ad615fc35f86270bbe1edc4ef85df0ad615fc35f86270f6e1b042ac845d22ca203222ec5df0ad615fc35f86270f6e044c22e85bf0d8208042b185590432222440f82630a061d8c2e5889488bb15ac043845d0d9a23f222ec56b0afe1afc31385df0f6e277c2ef856b0afe1afc31387b71106177c2b5857f0d7e189c3db86c70d121b042ac916508ba227a2efca3309da15ac61790b68b6303148a087b688bb0fa422e458d870a1262043c2cd010d08161028a32897b373c2ac85830d7e12f42c685df12e221e44b5458d92aa22cc51944bd917622cc4794087810e140c089826313411266384835590660752051c2630399021e051858d0dda07942ac808707da10a41aa8a550fb246c21aac3ed0852243c8c6408781460e541aa858d0dda021c0f28499097a25b4532884714b6058c1c2806b1ac112f61f2856b0afe1afc31391af126e20a224cc983097a27242f584988b1b028c6e783550b1a0fe42d8472f8ad637348d7458d814616341aa46ed86aa028c1fc8dcf0dda16c4397882990520fb4214918d12d120a64b6856b1b76463405f859721a2))) (q (q (ReplayFast.packedGroup 6 0x13441b940b98b3212fa051c4450445015e100820311c500b60f481c4803300647f580a301de005c08880b900ae05ac0168b6916ba2ddc1f4847f09de11b2016c16b213200b423f846d1f2215ac3f987e2805b2f0c0168b968223028c00b8b6f0e2e2ee45c8909909c5006605180ef002e0064090894a8033005c088810d0bca426400c410d96de1c5c5dc90990e36463485b83ed152215a40868b4a8223160484c85e50e2e044445540a38146045c090c14f12a1045e07790ff014703bc00b8b6f0e2e426408b80ef002e04845b790990e2e2e448c680a315221c7c5a54121802e2dbc84c87171156045c38b811182222e4205cc191024224b405c8abe8243048449c802d1289064627d892d16d22afc5ae816b23a5048627d85e482331794496410d8e2a2f1a085c4b5216d03be5198017010f053c516407190b615647e0885b0936149c85b405792722514016892c809b16fc38e4017802e01c4043804d00ae122c16c82c50a0625fc3078a47098245644458007182222fc8f98bef18163fac619908f203d015e043848b009a140c5238071002e001c2bb81d300860b7426b81cd055601d40fd805703221332068c2670c3d02d602181d2809b02d41f28087009a122c00b8feb074a0cfc8ac80d305f611142288f0b1b9e42dc29485591a7648cc05f867f14663e5c50440b5810e373c026848b002e456442440a387d607da026c087009a028c6e7801700e215dc17487ff0af6156477f8ef5084e1424290404d8146021c6e7801700e2013405a8f0b0ab219d42e690b70d5a3f8c295837707d6119c49140b58aee158c2ce820704c201f421e82488147005c0268dcf0cde373c14d8278812f13dc4cd404d8e4a021c6e78071002e15dc2458563009a0b442688a47084e144446185a50b6a14240c781f5075e12640c981b31d820f1c4c2923a809b373c2458563009a0f9404b86d50c05025e6e78559132a42dc295885d0cea1ab41bb86ef023101362c186bf0cd60134090871b0f3e081c3be4087810e0344133850300e2005c14e80a312fe02d41f280970af6170430f80ef05a20afc30785d70cbe057a077c57907660f4205ac071021a03442818087002e02d424780ee816b028c16882bf002e01c4068850312fe183c2b180b502162fd41b380a301a2140c043826700e2005c14e82d1057e25fc307815e821b021c00b807101a236b4051826704b600842f540ef8a8a154c133878f047219ec0e640d181460b3404b808700fa03bc30a40a3810e3fac2bd809700e2021c2e080a304ce187c30185830d7e19ac600871b0f2e15a436686d3195e13dc5b040a39b9e01f4785871b0af60a5457581f10722043204bc0871fd6005c0388087012e03441188f0b1b9e028c1f28097002e1a44156844508e20c4492742ad8ab242dc2948569224e480c9194231812e01c40438dcf01460f9400b906b04c210f42ac8691180243348798745236a02fc118429d8d961e3a051c097010e028c038801701a31044133914705a20344260921b0cbe0c543bb40d185a20afc13391470c1e10442818563093e0c4c06883688147028c30a425b8a06081c16885d70cbe0346365815e814701c4043906b002e025c34880a30a060fec13090cd21e61d1403a81d2817703443ae409780e215ec12d80971e1615646e7868f216e174405d429b87fe1b5213ccc010e35096e0438261002e081c2ce8579087a158c124c2b120f248ac3ae42318cfe19d435f91a6810f021c16680870206005a0fbc55903ee1afc2be8525191507de33587c6810f021c0fb87ff072218d485b41f7802e021c1f286d50c6a07da04bc5030b1a025a043c0870d9a29143cb8f3f0ad213dc657888083f348544f9404d809a1c6c2cb8595142e362c0fc41f7980242dc2b488b1145e04445ca40ef87221dd407741f191f20fac1be40ef8ffe42da05dc56909fa2c9a043cd7922ba165461791151e7e22d2038c017010e03bc132807109160b4452385770b6618f48c082bf0ac6183c05d85d683ab063c11c4071802e021c03885030476158c201857907b206e40854071802e03bc043807104f208ec1328563080615e41ec81b900ba042c0fb8a1480e301c491f41b98aa2152c17e4071847608bc31b807082170ca425540ef810e0b3400b80a1010d02d619284c08147300448840a1847602d2043c0a1002e021c05181f118fe0fc2051c0a107ca021c051810b002e03bc301410b90ea21f487440a3810e0c7c05140eb85b20b1424640d38fba434415683408147028406980a307ca005c08582f122b1034e0518087087216fc05083e50f4211e2051c0a10af6477c00b868d010f02841f280a301d606e4043844101a621643e741b981420f9400b80ef8476034c067834901dd03ae00b80a107ca028c07587f302170e9430d8e970fb903ae11d86428147028400b80a30a06098c0ea80eb1aa201ec02f83f081d7028c05080170a06098c0ea833701d5028e2bd801701421fcc2ac80a3167227dc14a8aad0476080c124826b0539028e00b80a107ca16fc11d84bd0b6e1d8423c40a18d12099405180170af608c422080a10a0607c463f82d9058a06e4030860f021611d4445410b8ac6137c32b829b021506e628181d281431a241de82310146028400b40cf888217a2050c51b019e028489140cfa0a601f42b180cf0372) (ReplayFast.packedGroup 6 0x360a059c327062a0c8c1d980ab243a49042a480bd01ba02cc065850d000e02bc0ae818b821216a20aecbd103161bc40ae418b9faa19643738a9282bb02bc3f88702817b0c5419392410a92150c30883b3243a01741918023003600ec05580bd212608e40c5815c847321d43cd844d0e0e10820c5c0af08c2062c11c812f1bed0ad67828f73095e3d8211cc4af1941062e0978e2282bb2f443c487970fdd04267a28f4a80df10042b8818b2482062c34985ab0ae21004907806f021202ac11c4109a48a12ac168815c80df062c9078571059a100436186930b5e16ac2de8511056a03741f083df0d6e15541d7832305920d241a18d77047e11dc1bb80af1b9e30047ea85a104fa193403783750afa4134438406f84fa01bc69381091e6623ec22d8460856b062c2b88401241e08e61f082c9065a0dc431a839a831710042b884c70316131c34985af0b5615c416685bd0802109415a826b07ba490c7da83a1076612ac35b82c9062a0b446e78619208208e230cce4b0aba3004368867119460f02212c4c70d2616bc2d585bd0ae2483c20083dd24860ecc35b8fd500fa03fa15ac4c705ee1a4c2d785ab0b7a15c420082b50c32273c18a83dd1f6a0ecc25586b70bce07d468542b5884a18fc0b08571059a0ad434985bd08023b042d584c70b5e16b416483dd07420ecc35b89250f1a02fc2e68fe30cda086c1e08a0e8d6f0e3435b463f898e1a4c2d584010d71109634985bd080216ac17b84c7241e0b3431f842502c21ae67da925c8c331a4c2de8618884b3b044a884ed056a109409986dc884b1ff44678425121918fe15a8ec1015e18647ab895109da41145fe8f2b123518664e7827c898f0bd49078451062a1a4c2d683d5244e158c2b885a30802131c2f584a30bae475c07344c787aa0bd420086930b5a16ac166920f098e0b2418a82d10c32483c2289155191a039a30cc2f305ea18fc22844c7891e49720edc08f03b6131a175c41720b10aa618282a905d6204a14ad169052916a6731812f1bdd070e0e18d390c3109b6136828886b315bc2c540a58a060d6416480a517ba195a052c5a90cae02940e843598b52129c618908106b11a6e73682670dee02cc031856d058618e22fbc1470c9a17dc14689191bc909e62af859909ee00442d0903704f10a2673680bf2092189c32382888913157424442798c5e09e22edc8a70d36176a358c92b140e058c4cc46ab8d561ac465f830119811ac618183051d251aae7458cbb060e3a3234dc307060a3d32036cf491af63c740368ecc8d1b15fc3608559216e495404b406d837635ba034c06d0d1a01a48b589628d1b252403489b28d13167402f90171821083e00f820f0e1919f62ac867c8d0f15bc793467f89f21b6233ec5a1210a42da337c40501d119a6267920e8cbf19ac3138c7c8c8707a40c3869b235d048e0f481228c7b43e4704412382c6070c09191f48a83150431e45478ab6157c4fe41d58aaa151c0ea463d922607a44bd463b940231b455a463982f205dc013463790ae33120b3c1671ad627b40b1897a8c6b0f7c1f083af1fa5188626784c0816b012405a447f87aa12e21c9c47f072619f434585e28c3f09f460845818b7e158c2c046158abe1c4a301cb6b0c4245da2f5c3d707aa05622f4c5fb0fd9178620286c28bbb3fac8c8908e8bb734141808d068b27026c817458d801a20d22c0c5011f1115f640687fb100a1fd44008df90ff1153e2b988ae85d3156c17441ab83561faa2a0c1ed03d62302294c3910b99118e0a3846288332ef45d08c3708322f0225ec2d1057e12f42eb452184ce141403f844322a504260848e2f0212351c6cd451ba3fe094a27ec2c50d75127e2b182c305ae127c3b544e99ca6009c0bc85e089c715e430791f6897b11b43438194893305dc0f9449785b20eaa18fc31f0e6d11e60ac84d688eb0e9417986ba88db15e439344679792257c3a04457858a1e02208c511031e134417b85631d060da2205c81b013900e61ff86b100710fee21c81c687e32f4c8f58bd1090613a21e8c2d3002d0f1e18f8102877b13544e743ad89f244dc36c439f8abe236a1a0c8ab068228b21bbc55d06ed0e4627c84ed11890dde2af8a0e86e70b0c16b860e868303145c840a1815e488c79a40398072028492943258c0e0254049806500c610146f185a30b5a16bc2ee8dc912c10c7e1d3917f038d0c66103827510d50a9e2d585b5054d0c5e81682de828710c42258c8902850bf623e88a485d3053c7e18823146605c44db4167892e059a170c06103a10b761d5840a855b00f417042a18c4e18ec13c40f581ea032c092429b86c60d942c987a4852b011413fc0251ae909e682490210ea9096e0be80188463156c31c4223873e19a208cc4f50461043640f8f3f133d03be077801702322dba077c119002e088c077825b021a34ec05f81fa84b7005c25a422389ee005c08c88ab1722088c51642498ab2191c32489930ce9046612484f502322822124c4fb046315642a085270a4a389a050c40915bd00e61ff80a10ec200e441785b70de1088e06281fb8cfe1494298846483ef008c3b941f3892618f2005c59b18220dec22885a30b4e0f4c23c85a90b3a076413f82930542153c2a18283046a002c18c8657062e01dc25d84de83e315840f9419189ee1b5a090c55b08ad045e35583a48223)) (q (ReplayFast.packedGroup 6 0x4ea0b8c171240104ee105846d00460034010801b0d7615e492080b706f648e490082f70275037e105801b00460ecc00684031ace037c2b18bef02e2138a168c56306e61e52018c56305ee134416480bd057e0b4424180311f8e175c4ff808b073517664908b750d36438a2e4c0ff1fb505ce30081cc82a7002c0b94083874e0f7c0a983dc810302040418007186116f69328940806f2fa401b868889ff13fc925457da31e19fa2a2c8b1018a2e521cfc55b073d14f68248ada817320243fd80b91015129625288ec8a7731b456d451da2be248a28ac4b51b1e2f445e691930d16172c5d94467980212d46c780ef17a2242436786a108cd13fe010801b0e6a1632157c56323ca15e4157802689e315bc75640d3858e034a088c4ed022113a67f186c10ee20852273c1630e21132e27c8134898f10a48af44bd887a1eb225bc16107a1129647281470ff1107620e9176817b003405e44a1847e19ba192c23f064903d613080f4837315140dc44938aca1f02241c4930e3111ee245862087c715d41f14477815e12da1a8c49302bd04fe2cc892e807f00fc09f41b98a7a06e21a7c4f706a106f6278834e837706ec0de919a88c3167424585630a06394c1a486530e1a081c107445983ca47ba1e3c5ad0b460f1a212cfb10b5a34f2210c4f70cf91066278867c865f0cbc3544411843605842fb440b89f22632200c55f24aa058c6d74015890600521f8c2c309d1031e0f48163018e08620fdc4f703f50f3e0f684a480df135403743b58872219a1acc4cf06b10e8686e83810a750dde21d925686eb18743a281128693012425543458666115a191cf3b1e6e0c1467c42ef89fe1732172cd7f060a321a15ac85b0e2d05c62b18e66806700cc46588bb02e223ba14fc1af12963cf44da4277827a05a40a3816684e72ca40a78b2084a70b043a74247965a2f140a388b6821316a40848bd08473113c61242218592005a0f1c5630f39075612e827704ad06ce280859b0ac61a6c03e87a51462044a01cc23b0071068e549850b1529062e21d8e1482df340c0d08f1e82cb3374681415d8d5e1d0a0adc26b03a904d62af8fbe823b13d40b591570a623f3a088c50b03da0ed2056c16b03da13d489686da80ab043c02a80ad00e313d4038410f835e01560be81f50a82015472c8d8f015a01542a08167051a1924360857f0a4a04748d54055821e138426c854102fa07d40888055025e378202ac05502ca23040b788da80ab01540978c9680ab0bfc02a85d905fe0c4c09a812f1bf904d632884ad05dd0446087832909c1043e2a081f5021e044208ec4f9136904460fa85411ced043e0978e0281ef10ec21e80ee815b05f403489071b1e043c05681f51896044407b8ec911bd03de6258ec901ee27c2088c96322ae231a087c0ad02fa01a40fa89071b1e26cc4a48b2101ef312c2d090f501b71934064c1310191036627684f91355032e6538e33034238da039c0730a22013c06584bd0af2055c11a407380e6032e0318e51026a382a039c56300e6122c0278155107a00c45f7822080e7013c2f3911d0126055425e404f80de0b2400b8953009e00c4088923480db1a14696404f8592005c018806f009e158c2cd83af244602bc76a80cb0c02075c2bc8eb0809f0b2400b806f244600c402780af0195013e164801700de2ebc5e8807300da00c42b190531f563b545fc860110c6075c02785790b5616cc75882cd079e0ddc20040cb9e6a34740d18ede80e701bc164801700da00c472980070982140c16885d708f6122c5e8878f0196019c26b80f700e62dd44a7892b0dfe142c17284e680e7488c43d403180de01cc1648017006201b6030806d0197140c39e406d80c244e40d9874a806301cc164801700de0bfc0368323062a0b4416682bf064e184467e84ab098216ac2d985b5248e331c2228cfd16ea158c5c080cb24462de4018862506e9032e2ba90508063331c1a480dd16ea02bc911803124ca056c12983f080db01cc2018eb900de01cc164801700da14445e885a9062a02bc084406d80e60b2428183490b4a0174201801700de158c5fb8323062a0afc250806d0aea047420881df1a5a0ebc1a280cb053e0362065c5c907c101b603983230a062fdc16483490b6616ac02e801700de032c06d818d081601b206dc503002e0664932809b053e036c06cc0ad1d763c5c6b88f1906961ac2065c4bd032d02ce003851c8147028c139845880e702ac288803b062a12a40398093012a45ec28a80071a5e0e34123818b0fd101ce25484a3057e0b3416480b30156144403785630c720ad417f840300ba0c8c18a8073007602ac065856901b202ac0b0818b02ba08ec6178c8f0fc103666e782390c4a043a065cdcf02c21e240658fa908e2113404e80d903ea078c124894d164e3acc4dc40d98f4a0364074823b23861a32039d123244602ac01880dd1e9500c65c0922317a2331c0188073239a11c41d044019b9e1a3c35391731ade0eb44a786ff0e810e865e286a916f10dd620c8343870e45ca15ac0ab0a2202ba11cc1f50226090c0568f1c82bb373c26540cb9b9e2f4451787f1167502ce2b1806f0156144405980cb064e0c5401d80bd015e090c0c540cb80760c5419380bd02262f42059c56309520b3416480ab0a2201bc05940bd803600841b4403188c20ad47b38dbf0062) (q (ReplayFast.packedGroup 6 0x1f5c28284390226297c23b84910aea34ec007856523ae00ac7eb81da813f01141f982c111d234ec007800d074e0f7402e92430aea23fc10689008103003402780450a0a001c21c856506d63e9c0db404f8b3a187a022c00d0486013c7f5800f001a0e9c02283c92496028c89d80810226028404f86ea814330b400380a081a7001c47f91510732440c0da40a181fe49d47ea409f84fa297c79b83231e760c0404f8f3881033fac0068113048d01160278045001e44ea022c0451a9a013c0078e7b014239f41a58081014639e418083f91cfd028e15591348143003c0508e7911260e52050ce7b001e0e540228d4d001e0fcc73f809f055232e204fc0a7219a0e62040cb4b02322cca027c3f91fd6003c1d390d1009e0f8402e82ab05f60b7c024846680bb0f8443483dc809f434469d800f1fa61cc2022c045001a3fac1fc8cb7066e003c1d391350556487c1f0804f0892044c28a404f9fd6003c006811316aa091c35540459fd60cdc030800f001a0e9c69d83f91b72177427f85fb1456010c7e980270556383c37584dd023500ae00680070e7208440ab81cc8037001c3eb800f21e2219a007c01b057a0b3c003864507ea0e9c6b98feb01a60b1c01582cd059e003c00384d70b5607c4233402b80360af416780070c8a003c16683a7059e15947e685710ace0b1c7f583f501a63b040b082cd0056235c2ba857117a20b3417e8bcc80573b04085401d8c12096200dcfeb058e0034015801b07ea013c01580451fd60b1c07782cd001a001c02e801d0126025488980810a26154c8b791050e52381c5e887870fbe1ecc3b4405d819a0fd415e82cf001e003435d86090c660172040d151220649da02eccfd24ca057a022c2cf1fd60b1c00380811c5500ae1d388c3057a0b341678feb058e0034003802b065202840228d3b1c5636e4228809f012a1b7c695805c808b02840158321059a0b3c7f5800d008a028c36f827d24a61142051c8bd03010116066802b057a0b3400783a70aca3b8c0e08044814300ac02782cd1c02136202ec5c9004d00ae02782cd005618446dc8d3b059e3fac006800708a21b7c0c085ed0b9100ae1fa802b0d86013c15e82cd074e3fac00782c7001a001c2b283cb019a0a542a4901122d2028402e833707c2281482780a303b2074415381130211028e0068283013a420c10640a187ea03b4015c04f07ea0e9c0509275005502861668feb058e003469d8e2b1b72184404fc4511fa623fc847829306fd00ae15e82cd001e15941d389470ae2159c5ff816107ea013c1678feb001a001c0d880dd065a459c04f83e106e2035c82781050296090c0e8828509d600ac069824501420ad485b40a1a446028468e8f071e260684309402b9802114401590b712a5013e027831506260b3416382cf20563a5c15e8feb001e0fd400680070aca459c06b802102ae17ac7fe90b31faa061460090170cb2494c847837f096a028c71540df8232252a051c0bf01462a343f28a2481af0fd435d80e6809f0c5418982f71fd60b1c00680ef009e007404982291c6a066c1408d3d05263404394404f801a0b1c7f582f500360bdc7c982cf000e013c16e80818b66135a027c2f7058e0b3c0038313057a18247f580ef062a3a5c00785650042135c12c85ab1ffa34f478092231daa254a00dd0170cb249da007c3f5058e003400385a50b4e17e47f584d71822167432c87e6801b003405b804f074a0fe419f837b001e040c17c801b0b46166c0058451203e1cb41b286fc803715e41d3856502b245a42f68696801f0cfc1d2837b07f23fac00680b7009e15e41d38565058e230c17989470b46152c2cd85a700161d5c2288917203d00360408feb001a03bc1d282ab074e037c4618b81003615942bc804f016e035c23a8bd1062a0c4418988d7000e363c32b81170f6a401411d800f046e16ac135925104e6242445486dc81bf00341d283f9016e17ec92581a705561aec013803d01cd00361fc83a7058e141481682d50019035e0308975050e155a00dc3f5058e02dc0278579000e0e9c2b28e2b057a08cc07d85b30b4e0b3c00d88f10c66003a006c00711e2013c2bc83a707920f7c7c382ab23fa003400581cc801b0e9c2b287b50312035c00640b7809e02dc3da82cd07f20bc205bc3f90b4e0b342a582d9014a166c2d18503009e001c1d382331822040c05a921d04560bec7c3800b08a20b8480f8917044a05dc8d940b597de403c02f408187ee45bc0278579074e15940408de3064a08fc11a85a3200a071a007c495128e003c26b40818b5a378a027c209000e013c1fd808b012600e46ec404f81020824105804f1dc6186a040c3f9000e17e42d980b4809f38c4013401b880600342bc80e7062a0c9c920400d8046003400d80210af21aec02780811fba163406f810f01ba038409d80b6821f0ecc1058021189a05c206fc00d0036008416880a5212502061d9820b001a006c01085790e02100c3bf9241062202042f6908909460abc3cf8fa908a102062bc840324820c4c0278deb025e397a027c0210036008c35d820b001a15e40b080df01ba08fc11d80e1248202dc09d81930626013c3998081046e043c003850502a6076460a873c82a71414020408182c200340108195011e075c04081cb021d04ee2bc92410766082c2c681f702a630f206fc16101be) (ReplayFast.packedGroup 6 0x196a0f8c4290a39076e0fa8eba83af227c3db8a8883a30fa47a182048397156433a859f038f16540b88a3280930fac02441c18ab219d40b8830a834f058433a819b948a31b40fe41958ab212d433a40f38af6005c07984c081b303641f48422832729142768163021906268d086d30845056e5228e691279052e0138896827314ec512411791ba31b448240718932122c1038dad0b3a158c03883668143028401340f784c23852064c4f909cd02f63118c27027102c67f385372171002616286bb091e00242554097887602940f1404b804e1afc2ac86750b2e045a013c027009634ec05f800d0afe14ac2938097016226d42f186990c5e003410b89648163025c013804b1a7602fc2bf852b0a4a149c0588a2d09f21ba2058c4f91fcd025e013800d05a60b341e88161012e26340588a00812f009c00680bd12ca025c0b840bd804e15fc2928559016228247f583850e9220e2058c57f0a4a156427492548097009c006804b031226bc1e884f902c205c4512404b8096009c2c183ed01621c5437a40b18096009c006858307ca15fc292855905a60f440188b3502c226340ca8a008097009c2c1857f0ad22efc08c83ed178e0b345a7404987da2e32013c57f0ad214942938583004e2e548d383eb169e012c0248bc6809713d43744049844215fc2b4852502c219f42768bce804f0324003819b0b060f942bf8567034e009c637804b05f602c4281838d0092158c24580710d0a0a9460880a523e60e647d440498a7e15342a883b307aa01c402483e28163160c01380b10afe149405e824d038102f61f580bc809715fc2b3858307ca009c637819b034e03242bd9241249e487490d844d009601c4270814a817b14745a5407182f20b5c00b404b8a7e001c0a584e10a060e341b480498c7207ca013c58307ca0bdc01383b12439009e0d380c9009201c400388f105ee160c1f2857f0ace012c92080bd004e063c1a840bd81ee02ec16580ee80e3069c07b82f70b56184490d844d0202052a024c0bd02c20de40b0807102c202f417b819b0b060f94591894b243a28b427480490c92064c0ad904c817b0bdc06480070336160c1f285630a06088405e82bf071a18e20e0cb911272179450741a78b060f942bf85250af6477c01881a707d22e440dbc939036b457c50741a7977225148af8a2481932d24064857f0a4a14ac0cd858302e205842ac85cd1fc615ec0a9805521ba08840d383eb060e268c0638938834f263410c892281932d242ac857f0a4a09240cd896513e60324704419b847600e42c183e50afe15a42b3857b23be1fc417b8d730c2249041d783b10b8611440c78fc700b60f620cac4e905dd062608c8bb883030124246417382c205c633e85250a6240d20afc56308b90566268807282a731548a48980829715dc52b8785098904fe68a8194827713dc2af83428273457c0b5891c8237179c0b9410b83d6456c7e84109892e13f41e6404d88621124026410582162ecc0848b41020a046a08bca1b022e2eb409c8ba9023a250a09cc10b176604241de8b40823701bc5d4411782122d040858bb309a6273a087cea509ea05ac89686468217286c0848b41020a2ea416481051752005c0b08b63180210645d8410982162ecc0848119175104260858bb30212160c35f8627021e045c0b08f5f1435045e087894302162ecc08485830d7e189c00b8a1b235e046a087ca831286042c5d981090b061afc3138139021e286c00b83d117063cfc44c869b13521fcc08b4139962a250c0858bb30212160c364864d1d4a04c4826411b87a226a45c1869b1e7e2262087c16102162ecc08485830d7e189c50d8c6d0fe62b52085c405021e046c2dd83590215046e4a1916f162a043c0f681091436046c79884cf0215046e0878ba30712250c8b7810905fe045463c8f6f22be133c5d4410f821e042a08bd1f515a9043e4a18bad022e2e8c209860722de2a0c0878b14822f250c0848389022e26a427c81e90a461ab45ed840503ea31946318674822f0e242298bad1286042417f8bdb080a2c540f681171e5a164c22891e1150618047f94117962a114c08482ff072a045434d8899028e39d2084c10917660fac1f68b83174634ec50d80bf02322ea416981fb16c50426084810b820a2ea2084c94307ca45bc58a81091506042c5c183e7174616ec1ac8bad021f04445d8410b92860f940848a8322de2c543e88571074e3fac169889916c6286c27b83850abe04fc35a8ad51746468c1a241098ac20f943e886070ae608fc0708ba30b1e0f9c2d185ad063e2e0a082ca1b1286457c29685311c09040e15982bb099903ee6728d0f095e3472079c0f309b103862b9813881af01fc84340d3940e20dc03589628163472c50040a18d7e1564898409f8ab602c2040c3fd22dd018630b876e808b14f4512402b87e600ac23881b7005710e40158007001a0fcc169800f21da013c1628503066634ec7f583a70aca3e9c72b804523fa0f5c245847923ae0e34013404582262e045ba8007008a034c12b8a5f16aa0184347866516f22ecc5e98079866a0d3a030cc7518e60c0463840458226018419b818504ae297c2ed8b5480570114474850507e6003c015829706ae0ce47ec83e0805700340078feb008a23a469d8081013e395c1f9800706660b0403081851992113403c809d009e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c417f86fb087a02ec08082e31ab209fc0e48e5f000a39da0ddc1bb10de466a0ddc1bf1bca17cc2fa8fe30c96086c0dd828c84bf13b42ca88f48103140c12f820702ee46cc3f9829c80bb020402e8bcc810316545cc855d0d3622dc2768a350b4218bc3f987b7152d017651a84ef0b2a0204794805c855f141421d81748553001c07142a7902216c41d182a586760412150c16711ca244c467878b12290a6e2d9899c852b31b40b0856c8413165410440f781ee0f1a036c0f700d9083e07b820e852703dc23f428781ee1482141c0f71d6109ce07b87a484b303dc692424d81ee495a124c0f70f79091e07b8e0c847b03dc710423781ee48f2115c0f723c908a607b879e842303dc8eb41c581ee17c20d6c0f71cb905ee07b81ac82eb03dc3cd416d81ee40120abc0f71a5904be07b82b6821303dc15840ff81ee12e2071c0f70b71029e07b8556806718543f2803280bb345c5e9403b9692012a009ce4902090006053801302860004621803b00a6044c07f817b00be098c69780911fa60eac08480e300b9042625383b681ff029c02984331dc60fe408440a782860004055803b1fd60584029857b0042055c0bb868900be023c05383a908660fe41158487218d029e60080ff05a605d46e78171187e42da009c143000200ec029857b00be029c92984a70451000602982d30286014c01684a700020e54009812f060e11aa097c4a701af38740978e948027014c0a184a700020e5401685830d8a1974009830905ce18dc0978e1c8027050c0b082110b061afc3138e6901ae1f841c790b68003044c07b84090872014c0a184a7058a128c254816d1fd600b40e285bf24ce494c3de8d3b1eda215406180130732115c80b815718220f147e5882119be0b941828001198908ae07b917d02f6137c0ab86a482db0b64029414380a60f44029801702861a6c016816d00fa01247858b490e3507862118674831319ac2ac81890ce905b607b811304ca005c22185010f7a1e944c585430a96041414d82230ef221d4608845f07a6078432c88f902da1332111c3eb0ba649620bfc02d07d6108c4e2414380a6005c1698053005a050c0bf859507d6067e2c188eb0d7d05fe53d802d00a61d7c0a1ca33172e387c2bf86bd0c621b1432e86bf0c4e044c00b83eb1e7e213440691af0402043404b889f0712323c187819f044d04de53b8935172623e425840ef886a041206bc52b0ad608544e8405380a6044a067c87315c1014e029813680f32a4414f8c8e80a705fc08c802d00a601e406780ef02c2035c1f68c8f1509035e0778161023239a454840cf80f20464029817f019e10fc1118a90819f04647ae407980a605fc08c802d15222ee41f68f850d7e189c03c807f019e2e4473686f9217602fc082904901f22b8203cc02d17723e1435f866b0c4e0fb42b5801902c20d8470c8ae1017e3fac7248b9124b20412023c0f70b7e098c28280d71c4201fc37c8047181a1d92029c1c30b7e05fc08c802d152215ac2bf86bf0c4e014c5b782050ece035a029c119152215ac2bf86bf0cc62f2c276843d1b4a16fc131838500a60794379826b05422b8403c810501f221dc0a18374838716fc131817f02322a44100856b191e11940b080bf0682070c077422984860eda112c2c505b2183a10bc3850059082627680b0840b03dc1bb41fd93be19d20f8c2d301dd0736007802c838b05e40bb85030926207422b41c39f160e5a0bfc119145904de08c8a91053e042e6478a2c81ef03dc0858c0717d63112085c53f118503de2b1856109b203dc2b080af244631ea07bc0af18f603dc5e785630232226a07bc50b0ac604645e54061887a0182016c923140200b407b82090852483c5a784cf0215038620680e08217457c5a5402d841200b411f8209026e042c26785e0826f2d2c49184c7140100b61048bdb15ea28045a3813710fe070c0fe8a610402042c0168209085205fc92241c389ea13dc2058b4b0d362cd209bc13709da2d4a09bc55f085219d43238ab71245042e5a780f794022d4c27680f714c210a4330869f16d6248a07bcb5301ee12b40168209085228042af892306fa13b43dc85a10d5a18bc28f81e503da2bd41318319039a058431d40f781ee26340f58285095a10a4057837d12460eb40fa8c6881ef2bd45ed820880c3167407b402d9402018457a85b30b6a16940f88b4b0b5643c44c68205005a16cc2da85a503e22d2c2d590f1131a07ac2808b3516a6157c21481c3038a3d7c55a887f1fc6042c391813581f20412016c5b30b6a16940f88b4b0b5643c44c68501166a2d4c2af842914c2248c0b18217005a081c43f8135146214dc08287ab026e382209ac5b521f23daa030c0610a062d2c1128923098e28ca030c923044a018427584290452297409a8988845328cc112c2250a0216d42d585a50b6643c4491820922de13ac2148a01131a2cd42af81e90ede0ff45a34225924601845a58a0119d22982040c6950cc1018649182250a06151c5a585b50412141411e85ab09d610a40408229166201845a1422984120c6455a83bf1401089649182090632085e5a98a01156a048c4c6408181020822108d1c1144908265aa820916a5083625b8c8e8413156421484ed0f7242dc35f856b004e2982102c163124507f60f88b4a83f716fc60884bc83e703e421b81d510ee) (ReplayFast.packedGroup 6 0xbe0e390b6804f008453d814b0d8a1a7c35e86310d7e00848e18057112204dc5c98535030e089a010c0210fe600ba010c0210052009c35f86270032012c035805907ca01241f4802d02722b6c0228031042648bc1dd889d0ea6227a035c019005e009c35f802100963c2c313855903c219d428186cd0f722b243e28c6d2092058405f823b00d615dc6898373093e063c11a406b805e01cc00c405980ae006401780270d7e00840258f3f1e16189c2ac80590a021dec33a885f18da47d40b0806b04c60b5c478807100e703cc11d81b880e3029401386bf0cd6122c2bb822b06e6145c0bd40598ab207f2010c02f047600a401386bf003201c41f280490ffe00b40ac802100b210dc60f83af00e61a6c00b863905e64872039c55901b219d202cc019005201c4024802d02b202843ff80270d7e189c2ac805905ae005c0b0817900e5016600c802900e21ffc024802d02b2028403c82bf00b101e6024802d004e1afc3138559044205840bb807382720fa40f0405980e200640148049005a05640108073027e3f1c2288579063608d2010c02100b101c601386bf0032156404b8c0100e2028404c8c0100f1028601782650052006403e82070102146c3144071805200640ac80a100e201f2050c02d020a009c35f866b0c4e02840b0925915d9028660080270d7e006400b869b0311025e017801904aa3c2c01386bf0ab2025c04ccb490ce9025e12a8f0b00f3009c35f86270ab21a6c026c1a7002d012e5228db4805f15ec014811300321704026850300f200bc01386bf0ab2012c33a8435035a3c2a03cc04d005200645228097022613b403c886d16323d0c05b8b0a812f00a42768bc309da044c01386c90c9a015c7528019009a01e40a388b480f313dc276869b16ed01ae2ac87b90219013608980270d7e189c02b8559169201aa017c02700f21afa014c04d00320b4c00c80291692013402b8559005e1afc313806b8cea014e2988595137a0864617402f804e15fc2c182c90a4a05fa014c04d0032025c08980b5009a006404b8113004e1afc014869b0ab24a1c522802f0f722e5a026c019002e0584029804d004e1afc313809900d601c42998f0b033632d2035c01900a610c42cd809903c6013401386c50ba2005c0b0805700d613dc348802d079e0e1459584c9164d02666e7804d004e1afc00c8079802e05840e5404d80a6013408940538032005c0b08c0100a601e427b8421231a274203cca6d0b9e2dda035c0270d7e189c5bb8a0916e631b404c8abf03da1fcc5804053804e1afc2ac80530f722dda029c4f70095011e2858926805f006423482c9005900a616380b70001006608c802900321c5c14f867d145900a685680198032009c35f811911222f2a00cc0190052070c089402982322ee4023802907da0732014c119008e1c5c38d8747058e0034029401980d604645e5802900062ee400c80df02320282014c119145a2f2c035802f00f24484570401982322f2c2768a2d00d600640138255019e1afa00cc453023228b40358a9100f2364c35f862700320a5457080f9022e446200cc11900d600640b08028822f08e40f940df8232097a035c57b00aa01ac089811900ae037c050c105179613b405040df8226009c364864d0d7e189c08c8b23145a413414a826b07722b82035c113004e1afc08c87170329015e02b85590f22254446484f3116642dc35f856b004e23da02bc057001e01aa02bc05712721e444a883e9033d01ae006800080af037c02b82d3022d015e03588110252015c01386bf0ab21ee449a41298252015c013865f0d7d04a63c88057004e1afc522822c80d704644a5894500ae009c360855900d6000c3c8852880d701ac34d811780ae009c3608559022e0414391892c822f2514351805680d7251402b80270d7e189c03580170f1a058408b848b0252056c11481ff042a2382094c78d214a012a08bc94500d61e3400b843d00ae009c3608559022e04a407c8354822f005c0b08057004e1afc313811702923b9a0adc057004e070435f412984c204a47d9406b859200b403582d303660414111893880d7201c2ac8057004e1b0429440578226015c4a285bf07222384035858502e60062035c15b0285015e0358113128a037c403809700320584470855900ae085431789290b4101ae0358113128a1674157801902b62382035c11302ea25140d8825d0b3a160400c88e1125a3db446488f7102201ac106850d0f9224e20bac113128a23840ba81b180a620b412d41758b7e0d7400c815b82c2323c47b4149804e1b142e888c9081e25420a2c0d902b5042e0f68938820345a44bf40fb84de0a2c096824a81a32e540c38938816b1a8c025405984164802023c119028900be51689b50246252a014c10b152100165658dff1419000e00280030532011c16d4005800616fc21e850303c61a6c06882490bbe07ec03a807b000a1b7c1cc83ff1f51001611d80b4800716fc416871f087a0bfc14c8453036209940838285000a05242fe903b01f6000c37d8c2100b205d40f18029005e0404171802504fe0a8c6b281c903dd03ee0838453050a00140a485fd0caa1c7c21e883105fe16fc21e8f9f06da04041888d0f1a220bb425685bd015e03ea002c43d106216fc0028f9f02023312002c5bf105a0a6421e8265050a000c0ba81e3020e)) (q (ReplayFast.packedGroup 6 0xea02ac0550b2e0174130802900f2157c7a385a10062081c0f5864d137500ae00a807d0056012400a850680571674139802a809316ac00a804880bb00540174055826a16740ba805500ca022c049809520d6064c139865a80ab05d402a8171031d015601d859d04e609840ba8015024e43dc7ea80f50c12023c0c480848077005403e402b802a0152012c19b2155005602380150076000c03a813501e2009409c807b22061cfc015805c80f7005403a82510076000c09a859d20d609ec2bc807b0006141403f873f02120e2c2c982ea80f700ec001802b004a04e400a813501e2017203ac03b000600ac90b8015026a05dc0128015026a04e403a80470ab613bc2e54075804a00a400a81ff026a03c409c855b1fc6011c10a87ab02c215b4039401584c2095c37c803b002a10f413090f6802b00ec012800300ea0364198809d20d6098400e8c851faa0a042a4855303ba00a44278015008d01d637c803b000610f4130812700ea321447f807b07323f9203dc03b087a098487b807b000641ac7ea81850a921e8a03dc3b10076000c8358261228a01ec00e409d804a072408b8139008e037c341403b807601cc03580250272156c04e80f902ea037c0b8832f031d03e601d806b008e01cc19a80250272165c039855b0d51027609a80f10076009409c80471fd6017603981b100b100ee12c85c11fd6017402340258d36011c01485950abe0274012806b105601ca012c0470b2a027434d803b004a41ac07c80730052157c3688681020603c48e287d300b1040e01d809d008e00942ca80290abe168432680790132413413585cb1fc610f46ae87cf226600c207cc09d0052011c34d803b002b04dc07c80730b2a193c00a40f584c21f6a04ec02520d609842ce813502ea041487885c1030243dc0938075013a441c7ea8257003a15542a4833103b207740c7810301f2090c0868f1e804b000c012813502ea04140ea887702fe196a012c0030d3600940e88072804b1a6c02381c7004a3fac34d844501ea011a0bbc3a300b103d60398059017741d484e81bc804b3fac34d817721b21a6c0018177023e0e54012804704c203d405d862d00e60cd47b481331d2105de0bc81370a06291c0bb872b04c209d46e4829082f31fcc0e5402580061a6c0bc84ad01f202bc0128395023e12b426f8f72804b05e413081cb04ea372401282908397011c34d80730132060c01841798b3a04dc0e58179039907461c3806a82f31cac0bc81770d36122c253820f20c1073609b8003008e1a6c281803b04c2291c08f8073204e06f433386b30a45072e2d6904a820b05d409a82610326041403282b921ee00720c9c13502ea064a0e4c1350df1071e19a807283870cd402341c1822601e40798e08837f2dac04c41bb8052031402641b9826a098409241b3827205ac01440978e92025a0d8c3a3072500b6186802c835b0c0401641ab860600b20d3c3050059067e1c4802c833b0c1c016419b87ce00b20cac41708a104162158104832710b4082418f885e04120c4c33d02090606225810482ff113c082417b889204120bac437020905ce219810482e30ebc08241698b360412097c12f0525020625385e8804b1264040401f803e00920b3c19d1a95056e2ba8c6e82b32f6c192414ba2961142036c06d050500fe01f850e829310fc12940d38abe034c5fd4145927223dc15388e0827b05a40b38f2b0279050e5128adb02d21c4209fc3830059009601287ca800b051c0dd40018002001209cc00117990176000805c81a70004069413780022f42034c00100d104a600081aa823f00044074119800244ba08bc00111ad044e0008454821b00044f740f98002488a079c00114bd037e0008b8081b3000449040cf80021da205bc0010e0902d60008a6a814300045b340998002254a04bc001135901e60008b2c80e700045bc407180022b9a035c001178901660008b9880af0004565405380022182026c001116d012e0008b748093000486a835d1799011e0008bd2808b03c43e7403b80021762018c001152d00be00089be8053000451a40278b3a081c053402183da294a00cc19724ca0fba00bc1ed12cd00060108feb0002008400c80b70042005c00c81f100423b8c2cd80010032424c8068180802f005c01d8000802f000401080b7003100060108001001e009c8e1801900420004163801702c2373c01740278032008400082c7008a005a010c019005200840138031009216540238a45144a444438d40478032008401380310092140c023816109da05c2024c503008e058470f8a330afe1afc3138171191e086c53b838f018a1a6c4264047948e050a018c0190042009c0148031008e050c5198161028a05c2018c5950032009c010802909da00c4023c221008b20f40aa8510806315ec8ef871a804f008401480451e1600c401387990fdd009e0188047005200642ac869b004e052c35f87b9115a07445dd4031808e011478580210052006402b80310d36009c0a586bf119a209c5194031a386012401889bc80933c2c8e1811e808f011400c814b0d7e3c2c2ac86270099011601091c300320114023869b002e0584017838f191e2912023c02902961afc3138027004215643dc8a33229e075a022c0210052015c0a586bf00fa1564022867501b2064c0a240458c4e014a018c047131d) (q (ReplayFast.packedGroup 6 0x9c11d8c9f18fe0392013c059004e00a400881bb0911009e0088027005601e402c80730aba00cc01780df1c1209ac01c807104c243ca01cc0390067043400b8071005237fc05f826700ba044c87086650256049403380f114f2011c0ae84e506a500ae01480330406331c0158113002221cc3678647206e03ec03c4039813200bc0238123005100ce038802b809200ea013c027002a0032013c029004e157c0e0802e804f01e4079807100520174013802b051202d2015c26700ba09e2013c26704da09e4039401f8b32066c22381330321007602081551075006e02387b90d3a06fc09b40178052002400a804d00b21ebc008c4ed008d003e19a80ba801b00a4006807d0abe011c015803b0a0216cc2d5859500120ffc02c807308e60044222817b0cf2200a006c02f0052002406f80990802002e0dd80588013002403a800b001e00240068d3b05a6047c1ca80d6801f002c84584a7001e0b4c0048072801f006c00b8009001a002c0b985971a760b4c08f84f7001e28942af805721ba079414d400f8012003400581730b2e110469d82d3023e0e5400780290536157c22c400f8b2e034c007401b8012110402640178b6e11042d982d305b2135c392400f83861aa2005c2d30012002c05f804b01be00a43f28030801b0fd41d38d730012003c1638119026e0b3409c84d908fa002409c855b00d205f424d8c511f8100261d383f70ae200342128027001a109400484db074e0fdc90f800d1a760fdc8c88395001210947d885a7010205cc2db85ad0b660e9c8b782ab062e00f4021834d0e7a165c0fa829f1f86150424e8ec3033a332a006c00d00120fdc8b7800b002e00742dd8439076a093430f801a803b0e9c1fb801f243e0fdc8b78009002e007c08080cd01aa0e9c7be857105f20f7400e81c5018500761d3857107ee0f748b78009002e007c08082f905f60354003800d0016007413e8c11048e00cc74b8505052e074a019c19502e6052a00fc3a7001a15c41fb8033003e4892019c00d001215c41fb84db0b1616b4885401787ee45bc0fa8009002e0e7c0be80cd01aa0e9c7be800d0ae20fdc8b7800b007e00cc2c585ab0b5a24cc1ee83df22160dec1558f750a72071413e88071b8a04f47674033807e005c004817d019a03541d38f7d001a15c41fb916f001600e401984db0d12171402f832b0966056c1ef808b011e45440a6806d038a371445088c9094a09dc3a88e9e807300fc1d383f70ae205cc1ee83df06f60652019c3f701da002400683a71efa136c01f80cd01aa15c41fb910b07ba0f7c0ad837b00c600cc0e2835f01fa052a019c3f7001200341d38f7d09b6056c01f857107ba0f7c1bd80630b0e005c499839f02fa03548b7800b0f8603fc0418609100e371409e80330072358a031c06300ca052a01fc017019a03541d38f7d001a02fc004857107ee45bc2dd81cf08720ed401f9247003e1bf426d87c306c6062c13481c50e1e1c84679870a802f00240be80cd074e3df42b883f722de005c2dd81cf0872491c854844d02f60f7c0fa8677247232cc14f812d0195005e004817d019a0e9c006857107ee002c03f829f002e022406e8be700f6162c20385ad02ae05b48858093029101ee00683a70ae20fdc03f8009053e005c04483df02fa0a3c1bd80dd17ce04bc0ff84db0976130c0428cb300f6116c0ce80c714490226004817d03d23aea03fc3f722de07d200bc00902fa0354006857107ee45bc00583a700fe037402f83df0d863aec8a8831d043e005a03fc00902fa0334006857107ee002c1d38be700fe01ec042815702da024c0a486e4810b00342b883f7074e101c666858707ba0f7c1bd812f01070dec1d38f7d001a00241fb916f01460f2c1ab836301c6052c127826880ff00240be800d07ee45bc03f84c3033a32cc665845b12f101fe5f383a70ae20fdc005823702ae05b4049815b0d7501ee1d3800d001215c41fb8cd51d8606841ef8ed91d4e12ec26d4039990206741ed4033918222ec45c8e1b118900362b883f7074e00340138d3c801b003c004857102fa0fdc8b781f5074e03541638759017e002c2d185af057a003401c858701ba35cc11b8407073e19143c882a1006609ac3df40398b46003c004857102fa0fdc8b781f5074e0b1c3ac800b06b61b0c11b8329199a1e44174894a801b15c41fb83a7001a1b0c013c31307bd00362dd85a3001e00242b8817d07ee45bc0fa83a71efa0b1c3ac800b0b0e03746b98237080e0e7c4038dc50542050c79580b8801315c41fb916f001a0d64267848b0b56168c2d78425001212ac1c6917c801b0b342b883f70105002e03d800b001a133c39b400d81c2002e00583f900f600e419f83a506f63fac3f980c304760b4c16280e9140a0f2c0a5400b80f60b6400680cd001500362bc83a707f201fc03d82f1004e3fac0068233044a02dc0948d22801715e41d383f900fe01ec1788027074a0cfc0068feb05a60224042800b18221f0c8f98c7e810b0fe403f807b05e20e9c2bc80a703fe037c05f82d3001a03ac39d8fe7019d01fe166807b80ea056424283a501c20c4c07b4075808e053c09c4057812e0282029c053018a015a02ec44300e613dc21e844100b205d42ae8079088601cc2cb809903a232f202ac2170a4500ee014803b00ba058c04c403b80ba13e42ce805504e6) (ReplayFast.packedGroup 6 0x214006403980ba003201ac015103100ce045800c8043165c1d18021006600342ae808b013e08c425f84f50baa19b47e286e90782149c29a8151090200d406089d10072089c2e3860502ce034c86e843b0fed00ce5168021801a022c01980c50746020c24485b1228613dc5338a4109f208144b7400f8b2e006a006c031000a003c00680ed019a018c04c80b5000e16ac02b85a9004228bc5f18bc68043061c01f802080af416c737403f845e4844053402193a20474548401d945e457c5e3400d801e003401480c701c1003e002800f00fa0324048806700ae020c0148009003a07b40cf807522f2066c7cf80a8803b003c048806700fa015c0418009005203240028f1b18ba066c010400f800a003c02180cb003a07b478d80591e2a00fc06f4059835a069c8bc8f9f19d50076065800f145e010c002805f178e07b427a8c5d22ad003e065808f00be003c002801d0b52061c02c809700a202b4040805700b620ec00285a9030e0144056809304fe1e4a04bc097000a007405780f4812f0c4c047c01d00b2026c0478005016603ac072917901c60e7200ec05903be02ac00e800d01e1007600e80968157016405585e701aa20ec04b40ab83be026c04780810186063402b85ab0b5e00741ce80f122f2035407480ab0f1d00762d785ab00be007400740f19e3e03dc78d405981e603c40cc911d0102030c02c80af01aa3c7c78d8ebb053e017c07bc0290012066c47c40f3800a16a40c380f300b202040058f1c81e703dc19480b2815b274454880ad009502ce00284db17ba03e44468009001a02cc01380f301aa067c7fa84f918b6437207ccc4122f2003406e40f7815e001490291e90b5205bc07a80f70626037e06f836f0a7103de28c8fa122f103d62d4816f02ca12bc6cb400f82fa0a7c00740f380c6035462e40f183324474040883b00ad03b60338090815348140a080a881d748141a3888c81d3039467f81ab0a723d02072c19d035a14e467d40e38106025a070c19f22f1037e8bc819d19d503760cf802880c3020c83b91fd08dd00860da8b908017002c010400180c2000206dc669000103661ac800081af13c400040d58016054a069c3a10001033e23d8000819b002c2c940cb8d860002064c6870001031e00581148187153c00040bb801607e205cc00b071902de2f78000816b107c00040a7801619ea051c865000102860058f08813b002c79940998dc6000204bd13d0001025681c8000812334a4000408b847e0002044c58b000102162c38000810716ec00040818ae6000203fc571000101f62b7800080f7002c5554079801621c203bc00b149501d60058b0a80e7002c57c40718016205a037c00b04f901b600589f280d7002c58c4069899e0002033c4d300010196005896680c7002c0fa405f89aa000202ec589000101662c8800080af163c000405380162602027c00b12f901360058a4e8097002c529404980162c8a023c00b1655010e0058b2680831054000403f80020aac7d6809120e2133c00482ac807b01bc000403b802a221a015d20f0001003e005815303b5001601588e1000a003c4a5803389ea1eba007c00111c20014062800f128a01bc0cd820912a100160058001102223842af891b0f2200142d7800704c223247048de31b890016000895111c21e44276800500de252c2af8782800b0004005891b001e251400288110f2223842af895109da1684320819b041202fc09284a101e223dc4f2890b004a04d2017c00b02fa0a7c0a981f51d8900160028033102100160058001006216b400284f1129a238406285b70b66003c4a2891b0abe43944a58fdf09ea00bc0d78161125a17dc75780ee800b002c47080c50b6e16cc00789451236066c01d892d01de165c8c180050ce6232431784108077066c09f83c31fe2118a019c00f128a110c0ba892d006613dc0124033800205d401885ad09e243944a68121129500c62028000801f00ec4a58033125a2384018800f1fd624e2007c0010076252c019892d11c200c44a8905d21d60e04222800f02f500ee000806f005600042dd803906b22534019892d09ee00ec3c890e08077085c2e884c912a100e61fe800080670004005860711ee23842dd891b0012051482e836306ca0184027890b04fa371411e88c902a607d4120875b233900c6408802b005f13ec3d7402b801224e2014c009004f002c00f802700522e3458e8a250abe122405f802b16d200bc0018944805f165c2cc817503722b6a015c02b0b2a2f0a015c00b163a1a6c4d780290abe168406d8e08805313e427b89af0d362da2013ca2517723c345eb401f944a228c0048015018a12242768bc2802f13dc02a400389ee000a00ac0151722007c49c8a0f14f60004005806f161607b40138017171a006c2cb82711f91009e2768b96803f0004037823f080a1a1c0fb8c60802b00545c6801b0b2e06da00dc2a5000100560058b0b028e005200bc19f0d690056507810f127100463218850801b01dc000400b97b60002001c2171979000600480290016003400180530001003600b800c80170914001800b0001000e017801500e2026401980bf005e005408980270006157c008871102c206cc34d85031aa20164015806b00e600c409d85090036109c00f4033805e0054000c01109120002017c00d005e026406480708057)))) (q (q (ReplayFast.packedGroup 5 0x99c34d811b0032061c01b80b721e205d42cb803d030e002c01c855f000600241ca802901ba2d740cd8f0280330074002855f03da00cc0108a94802f00cc00c4015804e007400880050066006401e81070abe07b400a86470d5a2adc00b8021152a106c5bb801f040a2b92010c4ed0041005600481070cbe005200cc005004601445484011800a00ac01680190066004400e402d8012007400c802b02c60054062821b0c56183401984ad005a079c7bd8163034615f2016c01d005600cc321804a805700cc0048019006a00740158071018a0194301804e805700cc4b9811113790066019802700c6001401184ad003a157c06a802b007a00b44b98053030e106c4bb835d0032266c6298002805b001400e80d50abe190c27c8021152900ae4da86431521009e01f800a8047007408e8004803b0014005801d145a01b40348a2f006627440888a32804316542859170803b053c519401b80ce002a009c0210035002e0058a33010e0024005800500da07b451984ed00662744507855d022228bc2ff89e1185e1db4018848b01b216ac2d780a306920aac304863d08c22592005c0130016008c00e80050066009c0318e53189200ac04687888057008c06d802c804f00140f68c668027002400e852f0b32167c2cb800b00ea01ec2d8848900f202fc0094023803a16542968005017a2f2a00ec009000a008c00e915f17210076002915f003a001401580230016132c0198bb9009226d40f68fd11e8e362413580a1096a22ac1f78e6d211a15b200ec0050056008c013801d0016157c0198161053e05ac5dc804903da3624455856d096a2dbc3678fc90fca000c33c80a1017e010406b80130b5a2f2c02291c4804f008c0058005004e05ac024805182222f2a013c005030e0804641860b034a07b491b8048804700ac01e805d1ca600cc0168197001600c401380a500fe01740058031005a394c0198197004e1a6c1788022804f002401380dd072a3dbc782819b01a1008e004805d09820584281800b006202242d6802d0abe057c7af862f0b42008c0048503011216bc05c802707e203741ca8f6f03361b32011c0e700123f740118bdd068e34fc31a402d8012140c0058031000a00cc03e848b01b2033c05185a30b5e058417382ab017218e41088f5f0c56183432e803d004e039c02881a9005a066c02d405d8056018c06a80311e6200f4004800b000a009c004819b0996268a005c00b00661f82005c033001613b454a400b80660014015915f15222a34005855f0066001402591ef197a29b4164819e80b70024085807480b302c42978531230d015e0cf821700e5003604a800c807f) (ReplayFast.packedGroup 4 0x1e001843b002602940038020802f004c00580690022005a001c0330026002c0348039003a00142af80110086005c549802903da066c0cf8d891162006400f8b73072a31e400140198026002c03480110052067c00b819b008600140f68039013a01bc79180c71ea9004e00e8005002614b405e87168027009401380050026007400c855f03da000c015817d00c60a7c4da8e5902623822015c0bf1cda2dba012c027000a004c00e80190abe000c20089b5004a2dba013c01d22be0012004c0090a89009601382868047009c9234021804e43c200fc02706b9005e0048b9480270054004803b00260074455801716dd004e00a88ab0012005401d801f0336004c5dc401f8012005401d801d018a01640058039003e00bc01380c5083a05a402c84eb01de0aa200fc03310a500660248015803a2f8c0024011802a008c0248033004e004400c801f0f5a00360068c10803f0024002803d002a004400c869b003e01dc03a84f7087a05d4012804c803f009c004800b00721a6c281803d04ce01d4256821d030e046c01b80b70f5a015c1ca81751e06066c039818300d5006600480050032005400e80bb0c06011a00cc0150066012a00bc4f70f5d005600a8033002e214400b8005002a044445a4017804e007400880050066005c281803d095a)) (q (ReplayFast.packedGroup 2 0x1e0198013001601a40088a92800b004c00e8005000207b40058069002246bc5b9862b0ba20152000c013000a07b40198003001601a401c80110a0210ec0038063058601840048001013a01bc00c4009800e000c009800b00d2007400280111372002400784008033000c00580391e463c840d3802319d9) (q (ReplayFast.packedGroup 1 0x2c03480110086004c0058069002200043cb80110026002c034800d0006001405b8017003a1ebc4584005800e0004009800b00d200443d380051371) (ReplayFast.packedGroup 0 0x1003600440018015178d000e01e80018026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31136 : (runProg 6 (evenMask 217) (s31136,get4 s31136 0) p31136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h15 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h117 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31136 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4910 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2276 107),Z6151,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3489,(R Z7244 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z294,(R Z5008 u117 117),Z294,Z294⟩,⟨(R (R Z1604 u79 79) u127 127),Z5486,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2515 57),Z6717,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3739,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z649 u79 79),(R Z5108 u84 84),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1823,(R (R Z5607 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4108 u117 117),(R Z7621 u52 52),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5246 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,(R Z5764 u117 117),Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7032 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1360,(R (R Z5399 u90 90) u117 117),Z1360,Z1360⟩,⟨Z2325,Z6244,Z2325,Z2325⟩,⟨Z3547,(R (R Z7288 u52 52) u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1655 u80 80),Z5514,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u98 Z2592 98),(R Z6760 u75 75),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3801,(R Z7491 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5134 u84 84) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u98 Z1856 98),Z5641,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6886 u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨(R Z4168 u84 84),Z7698,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨Z976,Z5275,Z976,Z976⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7070 u80 80) u85 85),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1439 76),Z5425,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R Z6328 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3596,(R Z7332 u85 85),Z3596,Z3596⟩⟩,⟨⟨Z447,(R Z5067 u84 84),Z447,Z447⟩,⟨(R u98 Z1743 98),Z5543,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2658,(R Z6789 u80 80),Z2658,Z2658⟩,⟨Z3860,Z7516,Z3860,Z3860⟩⟩,⟨⟨(R u15 Z761 15),(R Z5170 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u117 117),(R (R Z5686 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6922 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4224,(R Z7750 u28 28),Z4224,Z4224⟩⟩,⟨⟨Z1095,(R Z5315 u90 90),Z1095,Z1095⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z5848 u117 117),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7173 u75 75) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4977,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1536 126),(R (R Z5453 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6515,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3671,(R Z7412 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u98 Z1762 98),(R (R Z5576 u63 63) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6813,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4052 u84 84),(R Z7567 u85 85),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z864,(R (R Z5204 u90 90) u117 117),Z864,Z864⟩,⟨(R u98 Z1961 98),(R Z5728 u117 117),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6954,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4290 u90 90),(R Z7825 u52 52),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z5964 u75 75),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3357,(R Z7204 u75 75),Z3357,Z3357⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4915 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),(R Z6180 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,(R (R Z7254 u28 28) u75 75),Z3505,Z3505⟩⟩,⟨⟨Z298,Z5016,Z298,Z298⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2530,(R Z6731 u75 75),Z2530,Z2530⟩,⟨Z3762,(R Z7460 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z653,(R Z5113 u84 84),Z653,Z653⟩,⟨(R (R Z1839 u34 34) u52 52),Z5615,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2825,Z6852,Z2825,Z2825⟩,⟨(R Z4122 u84 84),(R Z7636 u85 85),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5254 u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u56 Z2047 56),(R Z5770 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3117,(R Z7046 u75 75),Z3117,Z3117⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4939 u90 90),Z35,Z35⟩,⟨Z1369,(R (R Z5404 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2342,(R Z6255 u28 28),Z2342,Z2342⟩,⟨Z3566,(R Z7298 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z370 71),Z5045,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),Z5519,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2605 98),Z6766,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3823,Z7497,Z3823,Z3823⟩⟩,⟨⟨Z703,(R (R Z5144 u84 84) u117 117),Z703,Z703⟩,⟨(R u98 Z1860 98),(R Z5648 u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4184 u84 84),Z7714,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5291 u63 63) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),(R Z7076 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4960,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1469 u30 30),Z5431,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2428 107),Z6352,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3616,Z7349,Z3616,Z3616⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u98 Z1750 98),(R Z5547 u117 117),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2663,(R Z6794 u85 85),Z2663,Z2663⟩,⟨Z3864,(R Z7522 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5181 u84 84),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1924,(R Z5694 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6928,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4240 u117 117),(R (R Z7761 u28 28) u52 52),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z1118,(R Z5320 u90 90),Z1118,Z1118⟩,⟨(R u98 Z2177 98),(R Z5858 u117 117),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3321,(R Z7179 u75 75),Z3321,Z3321⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z266,Z4984,Z266,Z266⟩,⟨(R Z1547 u90 90),(R Z5460 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2488,Z6529,Z2488,Z2488⟩,⟨Z3707,(R Z7419 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R Z5092 u84 84),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨Z1768,Z5587,Z1768,Z1768⟩,⟨Z2741,(R (R Z6827 u52 52) u85 85),Z2741,Z2741⟩,⟨Z4062,Z7581,Z4062,Z4062⟩⟩,⟨⟨Z878,Z5210,Z878,Z878⟩,⟨(R u98 Z1969 98),(R (R Z5737 u63 63) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z3020 57),(R (R Z6972 u28 28) u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4308 u90 90),Z7834,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩,⟨⟨(R u56 Z1195 56),(R Z5344 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3378,(R Z7211 u75 75),Z3378,Z3378⟩,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1282 u90 90),(R Z5390 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2286 76),(R Z6200 u75 75),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3517,(R Z7274 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z322 71),Z5030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1634,(R (R Z5498 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R (R Z6749 u75 75) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R Z7474 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5120 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1845 98),(R Z5628 u117 117),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6872 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4136 u84 84),(R Z7668 u85 85),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z961,Z5261,Z961,Z961⟩,⟨Z2071,(R (R Z5778 u63 63) u127 127),Z2071,Z2071⟩,⟨Z3121,Z7055,Z3121,Z3121⟩,Z4376⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4946 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1389,(R (R Z5413 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6276,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R Z7303 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5050 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5525,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2635 u52 52),Z6775,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,(R Z7505 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5150 u84 84),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1876,(R Z5659 u117 117),Z1876,Z1876⟩,⟨(R u57 Z2944 57),(R Z6910 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4194,(R Z7728 u52 52),Z4194,Z4194⟩⟩,⟨⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3206 126),Z7102,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4965 u63 63) u127 127),Z141,Z141⟩,⟨Z1485,Z5437,Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6395 u52 52),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3642,(R (R Z7360 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5076 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u98 Z1754 98),Z5560,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2695,Z6799,Z2695,Z2695⟩,⟨Z3874,Z7547,Z3874,Z3874⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1948 u46 46),(R Z5703 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2961 121),(R Z6939 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4256 u90 90),(R Z7780 u52 52),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩,⟨⟨(R Z1126 u85 85),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u107 Z2217 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3335,(R Z7184 u75 75),Z3335,Z3335⟩,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4990 u63 63) u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u15 Z1559 15),Z5466,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R Z2502 u80 80),Z6573,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3713,(R Z7435 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z599,(R Z5097 u84 84),Z599,Z599⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5594 u117 117),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u62 Z2780 62),Z6833,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4074,Z7587,Z4074,Z4074⟩⟩,⟨⟨Z882,(R Z5218 u117 117),Z882,Z882⟩,⟨(R u71 Z2012 71),(R Z5743 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6982 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4324,(R Z7846 u52 52),Z4324,Z4324⟩⟩,⟨⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R (R Z2265 u12 12) u43 43),Z6004,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3452,(R Z7220 u75 75),Z3452,Z3452⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4927,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u46 46),(R (R Z6226 u52 52) u75 75),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3530,(R Z7283 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5035 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨(R (R Z2581 u34 34) u52 52),(R (R Z6754 u28 28) u75 75),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3783,(R (R Z7484 u52 52) u80 80),Z3783,Z3783⟩⟩,⟨⟨Z683,(R Z5125 u84 84),Z683,Z683⟩,⟨Z1851,(R Z5634 u117 117),Z1851,Z1851⟩,⟨(R u56 Z2888 56),(R Z6879 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4158 u84 84),(R Z7692 u28 28),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩,⟨⟨(R Z968 u84 84),Z5266,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2079 u120 120),(R (R Z5788 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7059,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1393 u75 75),Z5419,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2386 126),(R (R Z6311 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3589,Z7316,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5057 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),Z5535,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R (R Z6783 u28 28) u80 80),Z2647,Z2647⟩,⟨Z3835,(R (R Z7510 u52 52) u85 85),Z3835,Z3835⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1898,(R Z5668 u117 117),Z1898,Z1898⟩,⟨(R u57 Z2948 57),Z6918,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4204,(R Z7736 u28 28),Z4204,Z4204⟩⟩,⟨⟨Z1083,(R (R Z5306 u63 63) u127 127),Z1083,Z1083⟩,⟨Z2136,(R (R Z5842 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3210 126),Z7167,(R u126 Z3210 126),(R u126 Z3210 126)⟩,Z4516⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z4971,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R Z1498 u85 85),Z5446,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2463,(R Z6443 u52 52),Z2463,Z2463⟩,⟨Z3651,(R Z7400 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5081 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u98 Z1758 98),Z5570,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6804 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3878,(R Z7559 u52 52),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z847 65),(R Z5196 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z5712,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6944 u52 52) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4272 u90 90),(R Z7796 u52 52),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨(R u71 Z1163 71),(R Z5332 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2236 107),Z5956,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3351,(R (R Z7196 u75 75) u80 80),Z3351,Z3351⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,Z4997,Z289,Z289⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R Z2506 u80 80),Z6675,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3733,(R (R Z7446 u28 28) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z635,(R Z5102 u84 84),Z635,Z635⟩,⟨(R u107 Z1805 107),Z5601,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6839 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z4092,Z7613,Z4092,Z4092⟩⟩,⟨⟨Z909,Z5240,Z909,Z909⟩,⟨(R u71 Z2019 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6990 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4340⟩,⟨⟨(R Z1232 u120 120),(R Z5355 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6028,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3469,(R (R Z7232 u75 75) u85 85),Z3469,Z3469⟩,(R Z4906 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4911 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6164 u52 52),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3498,(R (R Z7246 u52 52) u75 75),Z3498,Z3498⟩⟩,⟨⟨Z295,(R (R Z5011 u63 63) u127 127),Z295,Z295⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5487 u63 63) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6719 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7454 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z650,(R Z5109 u84 84),Z650,Z650⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R Z6847 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4114,Z7623,Z4114,Z4114⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5247,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2041,(R (R Z5767 u63 63) u127 127),Z2041,Z2041⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7036 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4936 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z6245 u85 85),Z2334,Z2334⟩,⟨Z3550,(R (R Z7292 u52 52) u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5041 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1656 u80 80),Z5515,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u98 Z2596 98),(R (R Z6762 u52 52) u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3803,Z7492,Z3803,Z3803⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u98 Z1857 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6889 u85 85),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨(R Z4170 u84 84),Z7701,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨Z982,(R (R Z5276 u63 63) u127 127),Z982,Z982⟩,⟨(R u57 Z2089 57),(R (R Z5822 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4416⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4956,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5426,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z6340 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R (R Z7333 u28 28) u85 85),Z3613,Z3613⟩⟩,⟨⟨Z450,(R Z5068 u84 84),Z450,Z450⟩,⟨(R u98 Z1744 98),Z5544,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2659,(R Z6790 u80 80),Z2659,Z2659⟩,⟨Z3861,Z7517,Z3861,Z3861⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1921 u117 117),(R Z5689 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2954 121),Z6923,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4226,(R Z7751 u28 28),Z4226,Z4226⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5316 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2162 u34 34) u46 46),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3317,(R Z7174 u75 75),Z3317,Z3317⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4978 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1541 126),Z5454,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6517,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3672,(R (R Z7413 u28 28) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z592 76),(R Z5088 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u98 Z1763 98),(R (R Z5580 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2729,Z6814,Z2729,Z2729⟩,⟨Z4056,(R Z7572 u85 85),Z4056,Z4056⟩⟩,⟨⟨Z875,(R Z5206 u90 90),Z875,Z875⟩,⟨(R u98 Z1962 98),(R (R Z5731 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6955,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4294 u90 90),Z7827,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩,⟨⟨(R Z1177 u85 85),(R Z5340 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5968,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3372,(R (R Z7205 u28 28) u75 75),Z3372,Z3372⟩,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4916 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1277 121),(R Z5375 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2283 76),(R Z6184 u75 75),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3509,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z318 71),Z5019,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6733 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R Z7469 u80 80),Z3763,Z3763⟩⟩,⟨⟨Z654,(R (R (R Z5114 u63 63) u84 84) u127 127),Z654,Z654⟩,⟨(R (R Z1841 u34 34) u52 52),(R (R Z5616 u63 63) u127 127),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨(R u56 Z2826 56),(R Z6854 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4124 u84 84),(R Z7639 u85 85),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5256,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2058,Z5772,Z2058,Z2058⟩,⟨Z3118,(R Z7048 u75 75),Z3118,Z3118⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4940 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨Z2344,(R Z6256 u28 28),Z2344,Z2344⟩,⟨Z3568,(R Z7300 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z387,(R (R Z5046 u63 63) u127 127),Z387,Z387⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5520 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2608,Z6768,Z2608,Z2608⟩,⟨Z3826,(R Z7499 u52 52),Z3826,Z3826⟩⟩,⟨⟨(R Z704 u80 80),(R Z5146 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1863,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1863,Z1863⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),Z7715,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z7077 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1470 u30 30),Z5432,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,Z6359,Z2429,Z2429⟩,⟨Z3618,(R Z7351 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5073 u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u98 Z1751 98),Z5549,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2664,Z6795,Z2664,Z2664⟩,⟨Z3866,(R Z7527 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z811,(R (R (R Z5182 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1928,(R (R Z5697 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R (R Z6934 u80 80) u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4248,(R (R Z7768 u28 28) u52 52),Z4248,Z4248⟩⟩,⟨⟨(R Z1123 u85 85),(R Z5321 u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u98 Z2180 98),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3326,(R Z7181 u75 75),Z3326,Z3326⟩,Z4624⟩⟩,⟨⟨⟨Z267,Z4985,Z267,Z267⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2491,(R Z6536 u28 28),Z2491,Z2491⟩,⟨Z3708,(R (R Z7421 u52 52) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5094 u84 84),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5588,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩,⟨Z4064,Z7582,Z4064,Z4064⟩⟩,⟨⟨Z879,Z5211,Z879,Z879⟩,⟨Z1974,(R Z5739 u117 117),Z1974,Z1974⟩,⟨(R u57 Z3022 57),(R Z6976 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7842 u52 52),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R u56 Z1197 56),(R Z5345 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2256,(R Z5984 u85 85),Z2256,Z2256⟩,⟨Z3413,(R (R Z7213 u52 52) u75 75),Z3413,Z3413⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4921 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1296,(R Z5391 u90 90),Z1296,Z1296⟩,⟨(R u76 Z2287 76),(R Z6206 u75 75),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,(R (R Z7276 u52 52) u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z325 71),Z5031,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1637,(R (R Z5502 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6750 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7479 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5121 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1847 98),Z5630,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6874,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4138 u84 84),(R (R Z7687 u52 52) u85 85),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R Z964 u84 84),Z5262,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2074,(R Z5779 u117 117),Z2074,Z2074⟩,⟨Z3124,(R Z7056 u85 85),Z3124,Z3124⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4947 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1390 u75 75),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2380 126),Z6292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7307,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z418 65),(R Z5052 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,(R Z6779 u80 80),Z2642,Z2642⟩,⟨Z3831,(R Z7506 u85 85),Z3831,Z3831⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5151 u84 84),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1877,Z5661,Z1877,Z1877⟩,⟨(R u57 Z2945 57),(R Z6912 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4196,Z7729,Z4196,Z4196⟩⟩,⟨⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5837 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7133 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4474⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z4966,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1495 u85 85),(R (R Z5442 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2454,Z6407,Z2454,Z2454⟩,⟨Z3644,Z7378,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5077 u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u98 Z1755 98),Z5564,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2700,Z6800,Z2700,Z2700⟩,⟨Z3875,(R Z7550 u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 Z2962 121),(R Z6940 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4260 u90 90),(R Z7785 u52 52),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩,⟨⟨(R Z1127 u85 85),(R Z5327 u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u107 Z2220 107),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3337,(R (R Z7186 u52 52) u75 75),Z3337,Z3337⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z4992,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u15 Z1565 15),Z5467,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2503 u80 80),Z6581,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3715,(R Z7437 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z609,(R (R Z5098 u84 84) u117 117),Z609,Z609⟩,⟨(R u107 Z1793 107),Z5596,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2781 62),Z6834,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4076,(R Z7593 u28 28),Z4076,Z4076⟩⟩,⟨⟨Z885,(R (R Z5221 u63 63) u127 127),Z885,Z885⟩,⟨(R u71 Z2013 71),(R (R Z5746 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z6983,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4326,(R Z7848 u52 52),Z4326,Z4326⟩⟩,⟨⟨(R Z1229 u84 84),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2269 107),Z6008,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3454,(R Z7222 u75 75),Z3454,Z3454⟩,(R (R Z4732 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4929,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z6228 u52 52) u75 75),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3531,(R Z7284 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z332 71),Z5036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1650,Z5510,Z1650,Z1650⟩,⟨(R Z2582 u52 52),(R Z6757 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3784,(R (R Z7486 u52 52) u80 80),Z3784,Z3784⟩⟩,⟨⟨Z684,(R (R (R Z5126 u63 63) u84 84) u127 127),Z684,Z684⟩,⟨Z1852,Z5636,Z1852,Z1852⟩,⟨(R u56 Z2894 56),Z6880,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z4160 u84 84),(R Z7693 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨Z969,(R (R Z5267 u63 63) u127 127),Z969,Z969⟩,⟨(R Z2080 u120 120),Z5817,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7063,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4952,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1426 76),Z5421,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2388 126),(R Z6315 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3591,Z7321,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z431 65),(R Z5058 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z5536,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z6786 u80 80),Z2649,Z2649⟩,⟨Z3854,(R Z7512 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5165 u84 84),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨(R u121 Z2950 121),Z6919,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4212,(R Z7737 u28 28),Z4212,Z4212⟩⟩,⟨⟨Z1088,(R Z5308 u117 117),Z1088,Z1088⟩,⟨Z2140,(R Z5843 u117 117),Z2140,Z2140⟩,⟨(R u126 Z3302 126),(R Z7168 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4524⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4972,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1499 u85 85),Z5447,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2472,(R Z6493 u28 28),Z2472,Z2472⟩,⟨Z3653,(R Z7404 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R (R Z5082 u84 84) u90 90),(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨(R u98 Z1759 98),(R (R Z5571 u63 63) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6806 u85 85),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3879,(R Z7562 u52 52),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1955 98),(R Z5713 u117 117),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4276 u90 90),(R Z7821 u52 52),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨(R u71 Z1165 71),(R Z5333 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5961 u75 75),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨Z3352,(R (R Z7197 u75 75) u80 80),Z3352,Z3352⟩,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z4998 u117 117),Z290,Z290⟩,⟨Z1590,(R (R Z5472 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2507,(R Z6710 u52 52),Z2507,Z2507⟩,⟨Z3735,(R (R Z7447 u28 28) u80 80),Z3735,Z3735⟩⟩,⟨⟨Z644,(R Z5103 u84 84),Z644,Z644⟩,⟨(R u107 Z1808 107),Z5602,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2789 62),(R Z6841 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4094,Z7614,Z4094,Z4094⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z5761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R (R Z6999 u28 28) u52 52),Z3071,Z3071⟩,Z4344⟩,⟨⟨(R (R Z1233 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2273 107),Z6081,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3470,(R (R (R Z7236 u52 52) u75 75) u85 85),Z3470,Z3470⟩,(R Z4907 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4913 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6172 u75 75),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3500,(R (R Z7250 u28 28) u75 75),Z3500,Z3500⟩⟩,⟨⟨Z296,Z5014,Z296,Z296⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6720,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3759,(R Z7456 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R Z651 u79 79),(R Z5110 u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z6849,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4116,(R Z7625 u52 52),Z4116,Z4116⟩⟩,⟨⟨Z917,Z5248,Z917,Z917⟩,⟨(R u56 Z2042 56),Z5768,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3114,(R Z7037 u75 75),Z3114,Z3114⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4937 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6248 u85 85),Z2336,Z2336⟩,⟨Z3563,(R Z7294 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z366 71),Z5042,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1657 u80 80),Z5516,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u98 Z2598 98),(R Z6764 u80 80),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3805,Z7494,Z3805,Z3805⟩⟩,⟨⟨(R Z701 u80 80),(R Z5138 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u98 Z1858 98),Z5645,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u57 Z2938 57),(R Z6891 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7703 u52 52),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5285,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2102 57),(R Z5824 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),(R Z7073 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2401,(R (R Z6342 u52 52) u80 80),Z2401,Z2401⟩,⟨Z3614,(R Z7339 u85 85),Z3614,Z3614⟩⟩,⟨⟨Z459,(R (R Z5069 u84 84) u117 117),Z459,Z459⟩,⟨(R u98 Z1746 98),Z5545,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2660,(R (R Z6791 u52 52) u80 80),Z2660,Z2660⟩,⟨Z3862,Z7518,Z3862,Z3862⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u117 117),Z5691,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4228,(R (R Z7752 u28 28) u52 52),Z4228,Z4228⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5317 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u98 Z2171 98),(R (R Z5852 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3318,(R (R Z7176 u75 75) u85 85),Z3318,Z3318⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4979,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1542 126),Z5457,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,Z6519,Z2482,Z2482⟩,⟨Z3675,(R Z7416 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z5089 u84 84),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R u98 Z1764 98),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2735,(R Z6816 u52 52),Z2735,Z2735⟩,⟨(R Z4058 u90 90),(R (R Z7576 u52 52) u85 85),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z876,(R (R (R Z5207 u63 63) u90 90) u127 127),Z876,Z876⟩,⟨(R u98 Z1963 98),(R Z5734 u117 117),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6957 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7828 u52 52),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨Z1182,(R Z5341 u90 90),Z1182,Z1182⟩,⟨Z2242,(R Z5972 u80 80),Z2242,Z2242⟩,⟨Z3373,(R Z7208 u75 75),Z3373,Z3373⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4917 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R Z5380 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2284 76),(R (R Z6188 u75 75) u85 85),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3512,(R (R Z7263 u52 52) u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5020 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5493 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,(R Z7470 u80 80),Z3764,Z3764⟩⟩,⟨⟨Z657,(R Z5117 u84 84),Z657,Z657⟩,⟨(R (R Z1842 u34 34) u52 52),Z5625,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6864,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z7641 u52 52) u85 85),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨Z954,(R (R Z5257 u63 63) u127 127),Z954,Z954⟩,⟨Z2061,(R (R Z5773 u63 63) u127 127),Z2061,Z2061⟩,⟨Z3119,(R (R Z7051 u52 52) u75 75),Z3119,Z3119⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4944 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1376,Z1376⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨Z3569,(R Z7301 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5522,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2613,(R Z6769 u28 28),Z2613,Z2613⟩,⟨Z3827,(R (R Z7502 u28 28) u85 85),Z3827,Z3827⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1869,(R (R Z5652 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u57 Z2942 57),(R Z6901 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4190 u90 90),Z7723,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5296,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2119 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7078 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4962 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1472 u30 30),Z5433,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2432 107),(R Z6364 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3619,(R Z7358 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5074 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u98 Z1752 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩,⟨Z3868,(R (R Z7529 u28 28) u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1934,(R Z5698 u117 117),Z1934,Z1934⟩,⟨(R u121 Z2959 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4250 u63 63) u127 127),Z7777,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨(R Z1124 u85 85),(R Z5322 u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2185,(R (R Z5862 u63 63) u127 127),Z2185,Z2185⟩,⟨Z3327,(R Z7182 u75 75),Z3327,Z3327⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4987 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1554,(R (R Z5463 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2497,(R Z6552 u28 28),Z2497,Z2497⟩,⟨Z3710,(R (R (R Z7424 u28 28) u80 80) u85 85),Z3710,Z3710⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R Z5095 u84 84),(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5591,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6830,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z4068,Z7584,Z4068,Z4068⟩⟩,⟨⟨Z880,Z5215,Z880,Z880⟩,⟨(R u71 Z2007 71),Z5741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z6978 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4312 u63 63) u90 90) u127 127),Z7843,(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R u56 Z1200 56),(R Z5346 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2259,Z5988,Z2259,Z2259⟩,⟨Z3415,(R Z7216 u75 75),Z3415,Z3415⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4922,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),(R Z6212 u75 75),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3521,(R Z7278 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z326 71),(R Z5032 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1639,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1639,Z1639⟩,⟨(R Z2556 u117 117),(R Z6751 u75 75),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,(R (R Z7481 u52 52) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5122 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1848 98),(R (R Z5631 u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6876 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4146 u84 84),(R Z7690 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R Z966 u84 84),Z5263,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u120 120),(R (R Z5782 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7057,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4948 u90 90) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1391 u75 75),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2382 126),(R Z6300 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3575,(R Z7308 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6780 u80 80),Z2645,Z2645⟩,⟨Z3832,(R Z7507 u85 85),Z3832,Z3832⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5153 u84 84) u117 117),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1879,(R (R Z5662 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6913 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4200,(R Z7732 u52 52),Z4200,Z4200⟩⟩,⟨⟨Z1079,(R (R Z5302 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5839 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z7153,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4967,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨Z2459,Z6408,Z2459,Z2459⟩,⟨Z3645,(R Z7393 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5078 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u98 Z1756 98),(R (R Z5565 u63 63) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2706,Z6801,Z2706,Z2706⟩,⟨Z3876,(R Z7555 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z840 65),(R Z5193 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5707 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z2963 121),(R Z6941 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4266 u90 90),Z7787,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z1128,(R Z5328 u90 90),Z1128,Z1128⟩,⟨(R u107 Z2226 107),Z5890,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3339,(R (R Z7193 u75 75) u80 80),Z3339,Z3339⟩,Z4666⟩⟩,⟨⟨⟨Z287,Z4995,Z287,Z287⟩,⟨Z1580,Z5468,Z1580,Z1580⟩,⟨(R Z2504 u80 80),Z6585,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3727,(R Z7440 u80 80),Z3727,Z3727⟩⟩,⟨⟨Z631,(R Z5100 u84 84),Z631,Z631⟩,⟨(R u107 Z1796 107),(R (R Z5597 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6835,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z4082,(R (R Z7595 u28 28) u52 52),Z4082,Z4082⟩⟩,⟨⟨Z887,(R Z5231 u117 117),Z887,Z887⟩,⟨(R u71 Z2016 71),(R Z5748 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6985,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4328,(R Z7849 u52 52),Z4328,Z4328⟩⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R Z5352 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2270 107),Z6016,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3456,(R Z7223 u75 75),Z3456,Z3456⟩,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R Z5397 u90 90),Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R Z6232 u75 75),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3534,(R (R Z7285 u52 52) u75 75),Z3534,Z3534⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5037,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1653 u80 80),Z5511,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z6758 u75 75),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3786,(R (R Z7488 u52 52) u80 80),Z3786,Z3786⟩⟩,⟨⟨Z686,(R Z5128 u84 84),Z686,Z686⟩,⟨Z1854,(R (R Z5637 u63 63) u127 127),Z1854,Z1854⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6883 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨(R Z4162 u84 84),(R (R Z7695 u28 28) u52 52),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z971,Z5270,Z971,Z971⟩,⟨(R Z2081 u120 120),Z5818,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7064,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4400⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4953,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1427,Z5423,Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z6316 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z436 u75 75),(R Z5060 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u98 Z1740 98),(R Z5538 u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2652,(R Z6787 u80 80),Z2652,Z2652⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5166 u84 84),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1902,(R (R Z5671 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2951 121),(R Z6920 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4214,(R (R Z7739 u28 28) u52 52),Z4214,Z4214⟩⟩,⟨⟨Z1089,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1089,Z1089⟩,⟨(R (R Z2157 u34 34) u46 46),Z5845,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u126 Z3303 126),(R Z7170 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4973,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u126 Z1530 126),(R Z5450 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6495 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3656,(R Z7406 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5083 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u98 Z1760 98),(R Z5573 u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2716 u84 84),(R Z6808 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3881,Z7563,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z853 65),(R Z5201 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1956 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6950,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4284 u90 90),Z7823,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩,⟨⟨(R u71 Z1172 71),(R Z5334 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5962 u75 75),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3353,(R (R Z7198 u75 75) u80 80),Z3353,Z3353⟩,Z4674⟩⟩,⟨⟨⟨Z291,Z5000,Z291,Z291⟩,⟨(R (R Z1602 u79 79) u127 127),Z5481,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6714 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,(R (R Z7448 u28 28) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z646 u79 79),(R Z5105 u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1814,(R Z5604 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2790 62),(R Z6843 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4096,Z7615,Z4096,Z4096⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5243 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7017,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4346⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2274 107),Z6083,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3471,(R Z7241 u75 75),Z3471,Z3471⟩,(R Z4908 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4914 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2280,(R (R Z6176 u75 75) u80 80),Z2280,Z2280⟩,⟨Z3503,(R (R Z7252 u28 28) u75 75),Z3503,Z3503⟩⟩,⟨⟨Z297,Z5015,Z297,Z297⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨(R u57 Z2522 57),(R Z6729 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3760,(R (R Z7459 u52 52) u80 80),Z3760,Z3760⟩⟩,⟨⟨Z652,(R (R Z5111 u84 84) u117 117),Z652,Z652⟩,⟨Z1836,(R Z5613 u117 117),Z1836,Z1836⟩,⟨(R (R Z2821 u117 117) u120 120),Z6851,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7632 u52 52),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z926,Z5251,Z926,Z926⟩,⟨(R u56 Z2044 56),Z5769,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,(R (R Z7038 u75 75) u80 80),Z3115,Z3115⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4938 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),(R Z5403 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z6252,Z2339,Z2339⟩,⟨Z3564,(R (R Z7295 u80 80) u85 85),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z367 71),(R Z5043 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1658 u80 80),(R Z5517 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u98 Z2602 98),Z6765,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3806,Z7496,Z3806,Z3806⟩⟩,⟨⟨(R Z702 u80 80),(R Z5141 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u98 Z1859 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4182 u84 84),Z7713,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5288 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5826,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3198 126),(R Z7075 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4428⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4959,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1461,(R (R Z5430 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u15 Z2405 15),(R Z6348 u80 80),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3615,Z7346,Z3615,Z3615⟩⟩,⟨⟨Z460,(R Z5071 u84 84),Z460,Z460⟩,⟨(R u98 Z1749 98),Z5546,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2661,(R Z6792 u80 80),Z2661,Z2661⟩,⟨Z3863,(R Z7520 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z774,(R (R Z5179 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1923 u117 117),(R (R Z5692 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),Z6927,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4230,(R Z7760 u28 28),Z4230,Z4230⟩⟩,⟨⟨Z1114,(R Z5319 u90 90),Z1114,Z1114⟩,⟨(R u98 Z2173 98),(R (R Z5856 u63 63) u127 127),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3319,(R (R Z7178 u28 28) u75 75),Z3319,Z3319⟩,Z4582⟩⟩,⟨⟨⟨Z247,Z4983,Z247,Z247⟩,⟨(R u126 Z1546 126),Z5458,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,(R Z6527 u52 52),Z2485,Z2485⟩,⟨Z3677,(R Z7418 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z5090 u84 84),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1765,(R (R Z5586 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2740,(R Z6818 u85 85),Z2740,Z2740⟩,⟨(R Z4060 u90 90),(R Z7578 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z877,Z5209,Z877,Z877⟩,⟨(R u98 Z1968 98),Z5736,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3018,(R Z6969 u52 52),Z3018,Z3018⟩,⟨(R Z4306 u90 90),(R Z7832 u52 52),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩,⟨⟨Z1193,(R Z5342 u90 90),Z1193,Z1193⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨Z3375,(R Z7210 u75 75),Z3375,Z3375⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4919 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,(R (R Z6195 u28 28) u75 75),Z2285,Z2285⟩,⟨Z3515,(R Z7273 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z321 71),Z5029,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1633,(R Z5495 u117 117),Z1633,Z1633⟩,⟨(R u121 Z2542 121),(R Z6748 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3765,(R (R Z7472 u52 52) u80 80),Z3765,Z3765⟩⟩,⟨⟨Z663,(R Z5119 u84 84),Z663,Z663⟩,⟨(R (R Z1844 u34 34) u52 52),Z5626,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6867 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7654 u85 85),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z958,Z5258,Z958,Z958⟩,⟨Z2067,(R Z5775 u117 117),Z2067,Z2067⟩,⟨Z3120,Z7054,Z3120,Z3120⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4945 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1388 u75 75),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2346,Z6272,Z2346,Z2346⟩,⟨Z3570,(R Z7302 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z392 1),Z5049,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5524,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2632,Z6770,Z2632,Z2632⟩,⟨Z3829,(R Z7503 u85 85),Z3829,Z3829⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5149 u84 84),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u57 Z2943 57),(R (R Z6902 u75 75) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4192 u90 90),Z7727,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5297 u63 63) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),Z7090,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1479,Z5436,Z1479,Z1479⟩,⟨(R u107 Z2438 107),Z6383,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3620,(R Z7359 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z473,(R (R Z5075 u84 84) u90 90),Z473,Z473⟩,⟨(R u98 Z1753 98),Z5559,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2694,Z6797,Z2694,Z2694⟩,⟨Z3873,(R Z7537 u52 52),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5188 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5701 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u121 Z2960 121),(R Z6937 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4254 u90 90),Z7778,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨(R Z1125 u85 85),(R (R Z5323 u90 90) u117 117),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u107 Z2216 107),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3333,(R Z7183 u75 75),Z3333,Z3333⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4989,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u15 Z1556 15),Z5465,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2501,(R (R Z6564 u28 28) u52 52),Z2501,Z2501⟩,⟨Z3712,(R (R Z7427 u80 80) u85 85),Z3712,Z3712⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5096 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5592,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u62 Z2777 62),Z6832,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4072,(R Z7586 u52 52),Z4072,Z4072⟩⟩,⟨⟨Z881,Z5216,Z881,Z881⟩,⟨(R u71 Z2010 71),(R (R Z5742 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R (R Z6980 u52 52) u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4316,(R Z7844 u52 52),Z4316,Z4316⟩⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z5347 u90 90),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5992 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3430,(R (R Z7217 u28 28) u75 75),Z3430,Z3430⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4924,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5393 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,(R Z6224 u75 75),Z2295,Z2295⟩,⟨Z3524,(R (R Z7281 u52 52) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z328 71),Z5034,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1641,(R (R Z5508 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2560,(R Z6753 u75 75),Z2560,Z2560⟩,⟨Z3782,(R Z7483 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5123 u84 84) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R (R Z2877 u117 117) u127 127),Z6877,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4150 u84 84),(R Z7691 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5264 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2078,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4950 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1392 u75 75),Z5418,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2384 126),(R (R Z6304 u80 80) u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),Z5532,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z6782 u80 80),Z2646,Z2646⟩,⟨Z3833,(R Z7508 u85 85),Z3833,Z3833⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5155 u84 84),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5665,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z2947 57),(R (R Z6915 u52 52) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4202,(R Z7734 u28 28),Z4202,Z4202⟩⟩,⟨⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7165 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4969,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1497 u85 85),Z5444,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2461,(R Z6412 u28 28),Z2461,Z2461⟩,⟨Z3649,(R Z7398 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z484,(R (R Z5080 u84 84) u90 90),Z484,Z484⟩,⟨(R u98 Z1757 98),Z5566,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2713 u120 120),Z6802,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3877,Z7557,Z3877,Z3877⟩⟩,⟨⟨(R u65 Z845 65),(R Z5195 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1951 98),Z5710,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2964 121),(R Z6942 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4270 u90 90),Z7795,(R Z4270 u90 90),(R Z4270 u90 90)⟩⟩,⟨⟨(R u71 Z1161 71),(R Z5330 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2232 107),Z5902,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,(R (R Z7195 u75 75) u80 80),Z3341,Z3341⟩,Z4668⟩⟩,⟨⟨⟨Z288,Z4996,Z288,Z288⟩,⟨Z1581,(R Z5469 u117 117),Z1581,Z1581⟩,⟨(R Z2505 u80 80),Z6674,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3729,(R (R Z7442 u52 52) u80 80),Z3729,Z3729⟩⟩,⟨⟨Z632,(R (R (R Z5101 u63 63) u84 84) u127 127),Z632,Z632⟩,⟨(R u107 Z1799 107),Z5598,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6837 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z4084,(R Z7603 u52 52),Z4084,Z4084⟩⟩,⟨⟨Z897,(R (R Z5234 u63 63) u127 127),Z897,Z897⟩,⟨(R u71 Z2018 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6988,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4332,(R Z7851 u52 52),Z4332,Z4332⟩⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2271 107),(R Z6024 u52 52),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3458,(R (R Z7225 u52 52) u75 75),Z3458,Z3458⟩,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4933 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨(R Z2320 u46 46),(R Z6236 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3546,(R Z7287 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z361 71),(R Z5038 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1654,Z5513,Z1654,Z1654⟩,⟨(R u98 Z2589 98),(R Z6759 u75 75),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3789,(R Z7489 u85 85),Z3789,Z3789⟩⟩,⟨⟨Z695,(R Z5133 u84 84),Z695,Z695⟩,⟨(R u98 Z1855 98),(R Z5639 u117 117),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6884 u75 75),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R Z4166 u84 84),(R Z7696 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨Z973,(R Z5273 u117 117),Z973,Z973⟩,⟨(R Z2082 u120 120),(R Z5819 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),(R Z7066 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4954,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1430 76),Z5424,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2391 126),(R Z6322 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3595,Z7328,Z3595,Z3595⟩⟩,⟨⟨Z440,(R Z5066 u84 84),Z440,Z440⟩,⟨(R u98 Z1741 98),(R (R Z5541 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2655,(R Z6788 u80 80),Z2655,Z2655⟩,⟨Z3859,Z7515,Z3859,Z3859⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5168 u84 84) u117 117),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1919,Z5680,Z1919,Z1919⟩,⟨(R u121 Z2952 121),Z6921,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4216,(R Z7749 u28 28),Z4216,Z4216⟩⟩,⟨⟨Z1092,(R (R Z5312 u63 63) u127 127),Z1092,Z1092⟩,⟨(R Z2159 u46 46),(R (R Z5846 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3306 126),(R Z7172 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4530⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4975 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u126 Z1535 126),Z5452,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6496 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3661,(R (R Z7409 u52 52) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5086 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u98 Z1761 98),Z5575,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6811,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4050 u84 84),(R Z7566 u52 52),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R Z859 u85 85),(R Z5202 u90 90),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u98 Z1957 98),Z5727,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6953,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4288 u90 90),Z7824,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩,⟨⟨(R u71 Z1174 71),(R Z5338 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5963 u75 75),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3355,(R (R Z7203 u75 75) u85 85),Z3355,Z3355⟩,Z4688⟩⟩,⟨⟨⟨Z293,(R (R Z5001 u63 63) u127 127),Z293,Z293⟩,⟨(R (R Z1603 u79 79) u127 127),Z5482,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6716 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,(R (R Z7449 u28 28) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R Z647 u79 79),(R Z5107 u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u62 Z2792 62),(R Z6844 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4102,(R Z7616 u52 52),Z4102,Z4102⟩⟩,⟨⟨(R Z913 u84 84),Z5245,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z5763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7020 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4350⟩,⟨⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6108,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3472,(R Z7243 u75 75),Z3472,Z3472⟩,(R Z4909 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31136 ok31136)
