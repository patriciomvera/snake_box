import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228217940) (lf 90117) (lf 90117)) (node (lf 10994466657705893576714) (lf 94563771973676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 9372063002007264231514) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7453250302382673575962) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 954848888546885656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 16643981388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832853205) (lf 1103496271203270726) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 891802890870964260) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 119852807929880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953518256) (lf 1035927976699150390) (lf 12953518256) (lf 12953518256)) (node (lf 13208400242012121219142) (lf 1044942875085275148) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391821) (lf 8191327243009885143088) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 589864) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 136347495727176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361574202983892762670) (lf 8191327227616722354196) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506547))) (node (node (node (lf 1204359) (lf 1008906378532012043) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 8855446056262632734764) (lf 3020251149) (lf 3020251149)) (node (lf 53332287348821) (lf 1103472078054785036) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933528) (lf 882796790993436704) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9961593105864873607178) (lf 864785690750451736) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3691405347) (lf 16107044950) (lf 3691405347) (lf 3691405347)) (node (lf 69825364418639) (lf 828743704692031500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 828759099599880230) (lf 3440925) (lf 3440925))) (node (node (lf 100066162565254) (lf 1144042956669141016) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235342531) (lf 954868679756578880) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 828747003763834900) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 936859785516154954) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972919787536) (lf 1008911876090232872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436465223) (lf 131948912230476) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 7969732112650693017622) (lf 202317723713616) (lf 202317723713616)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 128652189450312) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769417) (lf 134701180551200) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114775774) (lf 130854232637472) (lf 17114775774) (lf 17114775774))) (node (node (lf 270353) (lf 819224) (lf 270353) (lf 270353)) (node (lf 828762948696850582) (lf 15435874404) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457315920) (lf 7305604284502109274124) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 7969876236634862157862) (lf 3260715) (lf 3260715))) (node (node (lf 10671595675) (lf 123155772080156) (lf 10671595675) (lf 10671595675)) (node (lf 116561454579844) (lf 8486511185782886891584) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098570) (lf 7305649324896429572116) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3440993) (lf 972891874627551294) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101553901350691461298454544) (lf 1117009263874195540) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 936849887629803542) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 123154362794008))) (node (node (node (lf 4899282969) (lf 1053962166686400523) (lf 4899282969) (lf 4899282969)) (node (lf 11879702699) (lf 14630469704) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 1103496269324222506) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 126450682888216) (lf 10403094675) (lf 10403094675)) (node (lf 1392794) (lf 864791189785149494) (lf 1392794) (lf 1392794)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 882806693846089776) (lf 3227973) (lf 3227973))) (node (node (lf 86322065875085) (lf 85768618557468) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457193447558) (lf 1008922871206674504) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177963) (lf 936849887495585812) (lf 16175177963) (lf 16175177963)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 10847144912193109426215) (lf 819749695953223724) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14698569875) (lf 139646433263702) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795)) (lf 9060319272)))) (node (node (node (node (lf 155659) (lf 1138788) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 1080958476085723180) (lf 129204227498147) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 8855473106447699329120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1044942876024799258) (lf 17114783975) (lf 17114783975))) (node (node (lf 95118293049477) (lf 85768618082328) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 123159530176596) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803997) (lf 1103496271471706186) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 1044942876695887908) (lf 3277077) (lf 3277077))) (node (node (lf 116558702747780) (lf 136347495612440) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953518256) (lf 8634058111277509328950) (lf 12953518256) (lf 12953518256)) (node (lf 128108608643271) (lf 8191264172823892541452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))) (node (node (lf 14966579355) (lf 14630469672) (lf 14966579355) (lf 14966579355)) (node (lf 128656485138570) (lf 1144040757645852744) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203907735783) (lf 693636810148102166) (lf 140203907735783) (lf 140203907735783)) (lf 3424633))) (node (node (node (lf 1335435) (lf 105557948629003) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 9372026947921477763116) (lf 3020201997) (lf 3020201997)) (node (lf 53332287348809) (lf 1103492968776024076) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007277) (lf 127554489204768) (lf 2007277) (lf 2007277))) (node (node (lf 1433745) (lf 981879282806915096) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 14630551642) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 7453151215494289850380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 101166210334758) (lf 3277089) (lf 3277089))) (node (node (lf 2214797335) (lf 864776894657396764) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 1144019866924712000) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 738671705165398036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 127557308973136) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 1144019866924613672) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1080987063388209228) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107241) (lf 828753600967917590) (lf 132507192107241) (lf 132507192107241)) (lf 9060401163))) (node (node (node (lf 10000375941) (lf 6711509003) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 12885606464) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103971162662587912732344344) (lf 134702523777060) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 936856480001851424) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 16643981336) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675685179542) (lf 17046683748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585320401054597152) (lf 738667307118886924) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 1044943976341749798) (lf 3244337) (lf 3244337))) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 1080969471202197568) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 7231871355800711905300) (lf 131407546245323) (lf 131407546245323)) (node (lf 3375461) (lf 1044943978355015748) (lf 3375461) (lf 3375461))) (node (node (lf 10773096719422698307588) (lf 11543429164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16107839632) (lf 1117009263874310228) (lf 16107839632) (lf 16107839632)) (node (lf 974931) (lf 1071957876451164182) (lf 974931) (lf 974931)) (lf 131950455947288))) (node (node (node (lf 1188989886728962064) (lf 1080987063388209163) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 16040452267) (lf 15704342600) (lf 16040452267) (lf 16040452267)) (node (lf 122610379350171) (lf 16443179070) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 828755800930730020) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 139646433034264) (lf 12013723795) (lf 12013723795)) (node (lf 368669) (lf 981884780365283382) (lf 368669) (lf 368669)) (node (lf 15772475619) (lf 7231916387398939181068) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 127555698294832) (lf 3260743) (lf 3260743))) (node (node (lf 120956816408724) (lf 8486511165991677591580) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933703852103) (lf 123151745466440) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391))) (node (node (lf 127005875298467) (lf 7822284272944942678060) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522516036) (lf 1080992560946430038) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 1044953870872805398) (lf 2040053) (lf 2040053)) (lf 136348502523944)))) (node (node (node (node (lf 548883) (lf 16107266160) (lf 548883) (lf 548883)) (node (lf 15771984035) (lf 8634031084182186917932) (lf 15771984035) (lf 15771984035)) (node (lf 52232775720983) (lf 9372026976508780085344) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 1044953871141240858) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 774704907479523466) (lf 94560953106456) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132504104607889) (lf 131955623329876) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701915) (lf 134705745428568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 1044943976207532068) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856673923090) (lf 123152013983768) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 5033746499) (lf 9371999931821271629878) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 7231799298206673846292) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 999906881764573252) (lf 3375445) (lf 3375445))) (node (node (lf 35736342732825) (lf 15704342568) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388921869) (lf 1144046255204073544) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 82467533094934) (lf 140203773485231) (lf 140203773485231)) (lf 3539321))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 116560447045686) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106505241) (lf 134702523645972) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 127555160375328) (lf 2089087) (lf 2089087))) (node (node (lf 1433735) (lf 12214255640) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 136354072559706) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373598) (lf 1044916486805815308) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211559) (lf 936849888703545382) (lf 3211559) (lf 3211559))) (node (node (lf 5972893717) (lf 8264916049926136627228) (lf 5972893717) (lf 5972893717)) (node (lf 46734412161093) (lf 8634031095177303195712) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108036326) (lf 101165002129428) (lf 16108036326) (lf 16108036326)) (node (lf 3490139) (lf 1071975470918910040) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 136347495530536) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 139646433263692) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 7969759134248457289750) (lf 132507192074417) (lf 132507192074417)) (lf 1105944))) (node (node (node (lf 13221666949) (lf 116557292945492) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 15034163412) (lf 1103500666968145956) (lf 15034163412) (lf 15034163412)) (node (lf 3318163) (lf 936857579513495584) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 1035933474257109016) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 139653412798566) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961617) (lf 891789696731185164) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522871) (lf 1044957170481479718) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 12027664488512367419458) (lf 116553870311496) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407411962027) (lf 1044926382947483668) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506533) (lf 8191291225207982391364) (lf 3506533) (lf 3506533))) (node (node (lf 11074289796) (lf 126455380754476) (lf 11074289796) (lf 11074289796)) (node (lf 5839167571) (lf 1080983764853276758) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 7969876227838769135638) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 10470121500))) (node (node (node (lf 352267) (lf 131948912345099) (lf 352267) (lf 352267)) (node (lf 35737416622121) (lf 14227767372) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245001371) (lf 16443572408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7674638258362913259556) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 126450682920984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 1080963973643829302) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442787) (lf 882806691430170636) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 7674728336952530599984) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 94562832187432) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 139646433149000) (lf 5436416069) (lf 5436416069)) (node (lf 62129856897071) (lf 1044942875622146068) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408241) (lf 8191327257303536304202) (lf 3408241) (lf 3408241))) (node (node (lf 1035927981531652230) (lf 9371810775139363586092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237843) (lf 1008926170010091610) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 101165404782618) (lf 8121147495) (lf 8121147495)) (lf 12214255627)))) (node (node (node (node (lf 1138821) (lf 100064618414134) (lf 1138821) (lf 1138821)) (node (lf 3288703019) (lf 1080958476085805100) (lf 3288703019) (lf 3288703019)) (node (lf 65426780905495) (lf 9372063010803357253738) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 972867685371379744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647185) (lf 123151745089560) (lf 647185) (lf 647185)) (node (lf 8855301943827497320592) (lf 15033172054) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701903) (lf 6051198665889813790732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 8191327236412815376420) (lf 3162395) (lf 3162395))) (node (node (lf 100615985488019) (lf 139646433263640) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 981890277923422272) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1044917586854330388) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 972886383511928902) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293657) (lf 100061329932328) (lf 53330676293657) (lf 53330676293657)) (node (lf 1495239061920104460) (lf 1117009263874179148) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144046262788374702) (lf 127553415413782) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3359103))) (node (node (node (lf 172037) (lf 9060319304) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 12214632502) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 134702523662358) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563509310) (lf 114361557975072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 139277) (lf 14227767320) (lf 139277) (lf 139277)) (node (lf 101717107859607) (lf 128657893703776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 1071957877524906022) (lf 3457321) (lf 3457321))) (node (node (lf 10404098780955983101962) (lf 10469605404) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042021381) (lf 105559827857472) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 972858889278324756) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 127556502716478) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 1144034160575987752) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192781) (lf 1144042956669141068) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 101165136592918) (lf 132507057660081) (lf 132507057660081)) (lf 9060286488))) (node (node (node (lf 1630343) (lf 6711590923) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 139650862661696) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007636) (lf 1103490771497566246) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 972891874627551264) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 116553870278680) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 139654083887216) (lf 16644571321) (lf 16644571321)) (node (lf 123709958062288) (lf 828752500785184780) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309887) (lf 882806693443436586) (lf 3309887) (lf 3309887))) (node (node (lf 18143888187405) (lf 1144000075715379228) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 128649974612040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071986469458690218) (lf 1044931880505704468) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3457383) (lf 1044953873959813188) (lf 3457383) (lf 3457383))) (node (node (lf 56627600613411) (lf 139649520484396) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698586323) (lf 1080987063388209238) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219)) (lf 100064618266664))) (node (node (node (lf 1400971) (lf 774704900767711256) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 819276) (lf 62126769446957) (lf 62126769446957)) (node (lf 999920078253801626) (lf 1103496271069052996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 891813892295540772) (lf 3211535) (lf 3211535))) (node (node (lf 83418980732527781374738436) (lf 116554944118808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592305) (lf 8634031089679745056822) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 127555697999884) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7969885249331675054128) (lf 3244363) (lf 3244363))) (node (node (lf 6375612447) (lf 1053936877918584872) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 1144034160575987784) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 1044943975133790228) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506545) (lf 1044957173300052048) (lf 3506545) (lf 3506545))) (node (node (lf 3288670247) (lf 1008900880974020652) (lf 3288670247) (lf 3288670247)) (node (lf 121510330785941) (lf 1144034160576069722) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 909811792090497050) (lf 8523800663) (lf 8523800663)) (lf 589835))))) (node (node (node (node (node (lf 155653) (lf 704523) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1008900880974053420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1053965465221365856) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 7453277323980437848090) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000833945388945089052676) (lf 85767678558232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 17046683724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832853149) (lf 1103500669249847366) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 127554355183652) (lf 3178773) (lf 3178773))) (node (node (lf 116558702747794) (lf 123151745466392) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953518256) (lf 1080963973643943990) (lf 12953518256) (lf 12953518256)) (node (lf 13208400242012121219110) (lf 7674737324360576057356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440973) (lf 107764488110142) (lf 3440973) (lf 3440973))) (node (node (lf 6375596055) (lf 622632) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 139646433263688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 1044953870738587668) (lf 132507192090855) (lf 132507192090855)) (lf 3252619))) (node (node (node (lf 1335431) (lf 1053942375476805643) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 9371954890327439704108) (lf 3288703013) (lf 3288703013)) (node (lf 48934106603593) (lf 134702523580428) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521933496) (lf 891803990382395424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187979) (lf 94562832187416) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 16643981398) (lf 1499315) (lf 1499315)) (node (lf 105785658228184424664121374) (lf 666609714825691148) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 7305703377987562766374) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 1117024657037197336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 1008911876090331200) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 7231817312605183361044) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539287) (lf 972888582535184458) (lf 3539287) (lf 3539287))) (node (node (lf 1335331) (lf 105559827677224) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 123152013983820) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 8191093041535610290198) (lf 202317723713584) (lf 202317723713584)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 131950455947336) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 12885491776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287234073) (lf 16443179040) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114710238) (lf 108856349278240) (lf 17114710238) (lf 17114710238))) (node (node (lf 401425) (lf 15435874328) (lf 401425) (lf 401425)) (node (lf 1107986675685277862) (lf 15704342628) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585320401457315872) (lf 7453178237092054122508) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 8191237165519779430438) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 10469802012) (lf 120407194837147) (lf 120407194837147)) (node (lf 13222035588) (lf 9150593972437638709312) (lf 13222035588) (lf 13222035588)) (node (lf 1630363545429098538) (lf 7674584206371291693076) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473761) (lf 7674737355146901635140) (lf 3473761) (lf 3473761))) (node (node (lf 1351717) (lf 11543314476) (lf 1351717) (lf 1351717)) (node (lf 132506252353681) (lf 9150566961834990714964) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 972878684648833046) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 123151744958475))) (node (node (node (lf 1188972293469110276) (lf 1080983764853276683) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11879702695) (lf 15033172040) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 134705745051690) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 128649974579224) (lf 12013707411) (lf 12013707411)) (node (lf 11946770586) (lf 864791190724673590) (lf 11946770586) (lf 11946770586)) (node (lf 6778806339) (lf 7453250294686092181516) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 891813893100847152) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230797) (lf 1144000075715493916) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 1080980466318344264) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 972878684514615316) (lf 15906726061) (lf 15906726061)) (node (lf 3506539) (lf 8191291226307494019142) (lf 3506539) (lf 3506539))) (node (node (lf 10847144912193109418018) (lf 8264961094718503436332) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981901281160872082) (lf 1080990361923141718) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763)) (lf 9060401192)))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 286731) (lf 286731)) (node (lf 15772000427) (lf 1116987273641558060) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 9371981940512506298464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 7674737332057157451802) (lf 17114783927) (lf 17114783927))) (node (node (lf 6346382602072256233604) (lf 1035913683047514136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 14227898452) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008927827197329564) (lf 1103500669920936016) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 139646433148952) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 8781559983183671934988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 909834889216999492) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 128657491845258) (lf 1080992560946430024) (lf 128657491845258) (lf 128657491845258)) (node (lf 140203907735727) (lf 738672804677025814) (lf 140203907735727) (lf 140203907735727)) (lf 3449251))) (node (node (node (lf 1597579) (lf 105558217064459) (lf 1597579) (lf 1597579)) (node (lf 11068262641749675245580) (lf 105565330604086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769431) (lf 1103496267310956556) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007261) (lf 891806189405683744) (lf 2007261) (lf 2007261))) (node (node (lf 1302667) (lf 1008900880973791256) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 126458467762266) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 7674512144379207122956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 882806693175001126) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233367) (lf 1008892084880736284) (lf 48930482233367) (lf 48930482233367)) (node (lf 42336097181763) (lf 954868679890862144) (lf 42336097181763) (lf 42336097181763)) (node (lf 136905372803303) (lf 747678904554356756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 1071971072872398928) (lf 3391835) (lf 3391835))) (node (node (lf 3422871587) (lf 5100863528) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 1117015860944044108) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107217) (lf 7305658333195195957270) (lf 132507192107217) (lf 132507192107217)) (lf 123154362793995))) (node (node (node (lf 11074117765) (lf 128649974611979) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 103972048137830297584074776) (lf 1103489671851704356) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227907) (lf 972885277557686304) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 17046683672) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 128658296356966) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025212121) (lf 747674506507845644) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 7969930279830390702118) (lf 3309873) (lf 3309873))) (node (node (lf 14698143899) (lf 136349911810076) (lf 14698143899) (lf 14698143899)) (node (lf 47834058006599) (lf 8855473088855513284672) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245291) (lf 7305658332095684329492) (lf 131407546245291) (lf 131407546245291)) (node (lf 3391845) (lf 8781541999571487998020) (lf 3391845) (lf 3391845))) (node (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 131956429430928) (lf 9371999948313946046548) (lf 131956429430928) (lf 131956429430928)) (node (lf 811091) (lf 972859988790198294) (lf 811091) (lf 811091)) (lf 136348502523928))) (node (node (node (lf 1138699) (lf 1117015861950873696) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 16107044936) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 134703463465030) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 1044928583044513828) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 116553870311448) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 1008906378532159542) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 7305703363693911605260) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 1071957878195994672) (lf 3293511) (lf 3293511))) (node (node (lf 120956816408716) (lf 9371954881531346681884) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436416071) (lf 6711590984) (lf 5436416071) (lf 5436416071)) (node (lf 62129856929895) (lf 7674728321559367811092) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 1044953874094030918) (lf 3309935) (lf 3309935))) (node (node (lf 819750800901554310) (lf 864785692227010604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522515988) (lf 1117021358502264918) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007253) (lf 1044957169407737878) (lf 2007253) (lf 2007253)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 9371900847131911159852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 9372063005305799114848) (lf 48934106488855) (lf 48934106488855)) (node (lf 25233924214) (lf 747687700647411744) (lf 25233924214) (lf 25233924214))) (node (node (lf 774704907278172292) (lf 327704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544912) (lf 136353669906516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690001999) (lf 5534689831825006821388) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 8191264186018032074788) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044749778962) (lf 1035951066443415576) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 6644359235) (lf 9372026953419035902006) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 7305586274501646270484) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 127556503666756) (lf 3391829) (lf 3391829))) (node (node (lf 53328528777241) (lf 16107044904) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 1008922871206674508) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 891795194289324054) (lf 140203773452463) (lf 140203773452463)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1053947873035026443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 12214517814) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882073) (lf 1103489670777962516) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826438225983) (lf 12348538912) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 12885426200) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 139652607492186) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479582) (lf 8781316788803793485836) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 972878685722574886) (lf 3227943) (lf 3227943))) (node (node (lf 5972959257) (lf 100066027552796) (lf 5972959257) (lf 5972959257)) (node (lf 55530505183301) (lf 8855392024062220468288) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644907238) (lf 882786895388737556) (lf 16644907238) (lf 16644907238)) (node (lf 3162463) (lf 130857454469230) (lf 3162463) (lf 3162463))) (node (node (lf 12013838499) (lf 123151745466408) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1080990361923141708) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 7231916392896497319958) (lf 132507191877809) (lf 132507191877809)) (lf 1138712))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007636) (lf 134705745002532) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326211) (lf 972886377069330464) (lf 3326211) (lf 3326211))) (node (node (lf 114361021636748) (lf 1080969471201902616) (lf 114361021636748) (lf 114361021636748)) (node (lf 136352328261814) (lf 136355146301546) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764496) (lf 909804095509102604) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162431) (lf 1071984265803972646) (lf 3162431) (lf 3162431))) (node (node (lf 18143888236565) (lf 864776897073512476) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106405347394) (lf 5771984968) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407411765419) (lf 7231916391796985692180) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359079) (lf 1044949475913236548) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 128654404042796) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 1117012562409111638) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 8191237156723686408214) (lf 2023669) (lf 2023669)) (lf 954848888546885643))) (node (node (node (lf 614411) (lf 1080992560946429963) (lf 614411) (lf 614411)) (node (lf 62125695688745) (lf 704588) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 134706147819630) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 131948912148504) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 1144014369366540342) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1053968771877191842) (lf 891813890684928012) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490121) (lf 7969876242132420296752) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 94563771711528) (lf 2214846491) (lf 2214846491)) (node (lf 5973286981) (lf 1008926169741606984) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574799) (lf 7674737328758622568468) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441009) (lf 1044953874362466378) (lf 3441009) (lf 3441009))) (node (node (lf 8486322024707295297670) (lf 94563100852268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307530437) (lf 8486511200076538052698) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 84666556350490) (lf 8121147479) (lf 8121147479)) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 100060390408203) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1144008871808516140) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 1103463281961631756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 127554354970656) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385055) (lf 131948911853592) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 819286) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 69825498701855) (lf 6124985642184786214924) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 1044957170347261988) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 1053968763756265496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1008911876090298432) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 693635708623208468) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 999907981276201030) (lf 3359063) (lf 3359063))) (node (node (lf 87045020344130017658339344) (lf 1008906378532012072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1495237412451287052) (lf 1144030862041055308) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144046262788341934) (lf 6125057705276382412822) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3383707))) (node (node (node (lf 303109) (lf 9060401224) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 128655075131446) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426865737) (lf 1103489670912180246) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884026638398) (lf 118759604551712) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214731789) (lf 704536) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018337) (lf 6125012663782550487052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 127554489401382) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 1053947873035206720) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801099) (lf 127553281196052) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342687) (lf 936857579513495614) (lf 3342687) (lf 3342687))) (node (node (lf 15235080355) (lf 1144037459110920232) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192777) (lf 1117024657037197388) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 882806692101259286) (lf 132506789224625) (lf 132506789224625)) (lf 4832034827))) (node (node (node (lf 2751668229) (lf 128649974693899) (lf 2751668229) (lf 2751668229)) (node (lf 4228243495) (lf 622664) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 127557308121120) (lf 3547567) (lf 3547567))) (node (node (lf 3422724115) (lf 5771952152) (lf 3422724115) (lf 3422724115)) (node (lf 12013887643) (lf 139654620758136) (lf 12013887643) (lf 12013887643)) (node (lf 123709823844560) (lf 1044925282898968588) (lf 123709823844560) (lf 123709823844560)) (node (lf 3350935) (lf 127555698245674) (lf 3350935) (lf 3350935))) (node (node (lf 2214830101) (lf 1053928081825824796) (lf 2214830101) (lf 2214830101)) (node (lf 13356253318) (lf 136347495530568) (lf 13356253318) (lf 13356253318)) (node (lf 1071986469458493610) (lf 101165002375188) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359083) (lf 8781623064364780814404) (lf 3359083) (lf 3359083))) (node (node (lf 56628540153895) (lf 819749695013699628) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 1117015860944044118) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651)) (lf 100059182333963))) (node (node (node (lf 1663115) (lf 10469212184) (lf 1663115) (lf 1663115)) (node (lf 62126769446953) (lf 15435874380) (lf 62126769446953) (lf 62126769446953)) (node (lf 990912328639266970) (lf 1103500669115629636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 936849888569327652) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 1035944469373550616) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592289) (lf 981884780365398070) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 891789696731430924) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293515) (lf 1044943977012838448) (lf 3293515) (lf 3293515))) (node (node (lf 2080595991) (lf 1144008871808172072) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 1053965465221333064) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 7969903248337021779988) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359091) (lf 1044957173836922968) (lf 3359091) (lf 3359091))) (node (node (lf 3288670245) (lf 94564711465004) (lf 3288670245) (lf 3288670245)) (node (lf 117112149942421) (lf 9371981937213971415130) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 936833390257373210) (lf 8523800631) (lf 8523800631)) (lf 1105996))))) (node (node (node (node (node (lf 286725) (lf 14630469643) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 94564711497772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406084) (lf 1080987063388242016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 981870486713761816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 14227783764) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305045) (lf 1103503967784779846) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157))) (node (node (lf 116558232961156) (lf 6711590936) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581240) (lf 1116992771199778870) (lf 1581240) (lf 1581240)) (node (lf 13208400238163494748198) (lf 7969885229540465754124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457357) (lf 108863999754302) (lf 3457357) (lf 3457357))) (node (node (lf 6375858207) (lf 14227767336) (lf 6375858207) (lf 6375858207)) (node (lf 129207314768067) (lf 1053968763756265544) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 1044957169273520148) (lf 140203907735787) (lf 140203907735787)) (lf 3375481))) (node (node (node (lf 1597575) (lf 1080963973643681803) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1080958476085919788) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 1103489670241091596) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 936839987327189024) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 94563100622872) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 17046683734) (lf 12282388643) (lf 12282388643)) (node (lf 105785658223678075989245982) (lf 7231790286609372577804) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 7969786164642314584102) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768341) (lf 1144050653250650136) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 1053947873035124800) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 7674539170375017906196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178841) (lf 972891881070067792) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 1035933474257109032) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 1035951066443415628) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792661942320) (lf 1044925283570057238) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9059893259))) (node (node (node (lf 4630683653) (lf 119852807847947) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 12885524544) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 134703328296992) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271902) (lf 891820483057057824) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 663569) (lf 15704342552) (lf 663569) (lf 663569)) (node (lf 1107986675685277846) (lf 16107044964) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457250336) (lf 7674539165976971395084) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440941) (lf 7674737338654227218470) (lf 3440941) (lf 3440941))) (node (node (lf 10537361555) (lf 126454307012636) (lf 10537361555) (lf 10537361555)) (node (lf 116561454579844) (lf 9371954901322555981888) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545428901930) (lf 7969732111551181389844) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490145) (lf 7969885260326791331908) (lf 3490145) (lf 3490145))) (node (node (lf 55528088969251) (lf 11543347244) (lf 55528088969251) (lf 55528088969251)) (node (lf 16107962577) (lf 1008922871475208276) (lf 16107962577) (lf 16107962577)) (node (lf 1085497268139327664) (lf 999900282413105174) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 9060515864))) (node (node (node (lf 1188989885655154692) (lf 1144034160575987723) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 16040468655) (lf 819272) (lf 16040468655) (lf 16040468655)) (node (lf 1558295504352788506) (lf 1103489672657010736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 7969741127546529169444) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 131948912115736) (lf 14161191059) (lf 14161191059)) (node (lf 532525) (lf 9371810780636921724982) (lf 532525) (lf 532525)) (node (lf 6778806307) (lf 1044928581433901068) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 936849889374634032) (lf 3211591) (lf 3211591))) (node (node (lf 121506572181645) (lf 8265123215508996046876) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 1117009263874179144) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 936830091722735636) (lf 16175177901) (lf 16175177901)) (node (lf 3162479) (lf 1044949476047454278) (lf 3162479) (lf 3162479))) (node (node (lf 100617059360931) (lf 864785691287486508) (lf 100617059360931) (lf 100617059360931)) (node (lf 1744981) (lf 1117019159478976598) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1044949472826228758) (lf 1728691) (lf 1728691)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 15704342539) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 1144008871808434220) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834291348) (lf 9371999954911015813216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 1044943975536443418) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 1053928081825431576) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 134705745363024) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7969885242734605287460) (lf 3211543) (lf 3211543))) (node (node (lf 47832447000599) (lf 1008926169741606936) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 1144014369366769718) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 675621310113693716) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 936856486981271620) (lf 3244369) (lf 3244369))) (node (node (lf 35736342749213) (lf 819240) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053962173196812426) (lf 1144042956669141064) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773485287) (lf 747680004065984534) (lf 140203773485287) (lf 140203773485287)) (lf 3473785))) (node (node (node (lf 1335443) (lf 954868679756480523) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 12214403126) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348761) (lf 1103503963892465676) (lf 53332287348761) (lf 53332287348761)) (node (lf 1941725) (lf 882802288551657504) (lf 1941725) (lf 1941725))) (node (node (lf 1433739) (lf 1080958476085461016) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 128657491050586) (lf 1499191) (lf 1499191)) (node (lf 140202699612319) (lf 7969660049559096819724) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 891813892429758502) (lf 3195173) (lf 3195173))) (node (node (lf 5972893719) (lf 94568469331996) (lf 5972893719) (lf 5972893719)) (node (lf 55530505150531) (lf 8265096213702441074752) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355549880550) (lf 765693303332274196) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440987) (lf 999917876880851032) (lf 3440987) (lf 3440987))) (node (node (lf 6644097059) (lf 128649974579240) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 1144037459110920268) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 7969741119849947774998) (lf 132507192107185) (lf 132507192107185)) (lf 85770966892568))) (node (node (node (lf 13221601413) (lf 131948912148491) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930389) (lf 1103490771363348516) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 999906875724562464) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 105558888153112) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 131956831289446) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212113) (lf 101164465258508) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 1044949473899970598) (lf 3359031) (lf 3359031))) (node (node (lf 14698111123) (lf 139648446742556) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 8855491103254022799424) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 7674593213570546450452) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424613) (lf 1044946177378304068) (lf 3424613) (lf 3424613))) (node (node (lf 11544076450) (lf 123156845821996) (lf 11544076450) (lf 11544076450)) (node (lf 131956429430928) (lf 119853479051350) (lf 131956429430928) (lf 131956429430928)) (node (lf 811059) (lf 7305793441184017317910) (lf 811059) (lf 811059)) (lf 10470088732))) (node (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 16643981384) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 134704134553680) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 5771984920) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 1035927976699035702) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 891809487940730928) (lf 3342663) (lf 3342663))) (node (node (lf 990878240020267148) (lf 9371999917527620468764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286983) (lf 128649974693960) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574827) (lf 7969876226739257507860) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342703) (lf 1044957172628963398) (lf 3342703) (lf 3342703))) (node (node (lf 1035923583015338118) (lf 8265006130714777223212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531270608053633044) (lf 1144042956669141078) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 738675003700281370) (lf 2023543) (lf 2023543)) (lf 954857684640038923)))) (node (node (node (node (lf 9518817198302440800260) (lf 16643981323) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1417261) (lf 94564711579692) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 1117021358502264932) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 792723697592205344) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253969) (lf 105557411561496) (lf 253969) (lf 253969)) (node (lf 1080969475564880044) (lf 139652204838996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701911) (lf 5682263784414951669772) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 7969930278730879074340) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044239291973655) (lf 1080987063388209176) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 13356277955) (lf 105558217130048) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7674521155976508391444) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424597) (lf 1071964475802632260) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293661) (lf 16643981352) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388872717) (lf 1053958868151468108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 936831191234117654) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1080969471201902603) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 119858981978166) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287332425) (lf 1103490770289606676) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640414) (lf 107764488110112) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 783713206245867654) (lf 589848) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 101717107957927) (lf 15033204832) (lf 101717107957927) (lf 101717107957927)) (node (lf 139653010940062) (lf 7305586270103599759372) (lf 139653010940062) (lf 139653010940062)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421454868) (lf 105563585773596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355549880550) (lf 891794094777696276) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244383) (lf 891820483057057854) (lf 3244383) (lf 3244383))) (node (node (lf 15235063971) (lf 128649974693928) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 1080992560946430028) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 7305703369191469744150) (lf 132507057856721) (lf 132507057856721)) (lf 100064618266648))) (node (node (node (lf 1237127) (lf 123154362794070) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 134702523793446) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 127556636950560) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1144019866924613656) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 139653681234026) (lf 16644513974) (lf 16644513974)) (node (lf 123709958095064) (lf 936825693675978764) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244351) (lf 828759099868315690) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236557) (lf 8486367050803601473564) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504451858498) (lf 119852807848008) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 129207851638955) (lf 7305703368091958116372) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408231) (lf 8781587035567761784900) (lf 3408231) (lf 3408231))) (node (node (lf 11544076420) (lf 131952938975276) (lf 11544076420) (lf 11544076420)) (node (lf 6107619411) (lf 123152013983830) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1044942875756363798) (lf 2007267) (lf 2007267)) (lf 1105960))) (node (node (node (lf 1155211) (lf 1144046255204073483) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 14630469708) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253867210) (lf 1103490773510832196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 1044931881579446308) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 116554004594712) (lf 46731190542357) (lf 46731190542357)) (node (lf 96114251527134608588390430) (lf 1008906378532192310) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719848542276) (lf 909828289194442764) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 1044942877501194288) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 1008900880973791272) (lf 2214846487) (lf 2214846487)) (node (lf 5973352521) (lf 1053962166686400584) (lf 5973352521) (lf 5973352521)) (node (lf 69826572574767) (lf 7969885233938512265236) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457393) (lf 8191327260602071187536) (lf 3457393) (lf 3457393))) (node (node (lf 26940786663461) (lf 94563771940908) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530389) (lf 9150593986731289870426) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 882790193923620890) (lf 8121147447) (lf 8121147447)) (lf 12885426187)))) (node (node (node (node (lf 1335429) (lf 100060658843659) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 1008900881242652716) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215151126) (lf 1103466580496564236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 792724797103849504) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647199) (lf 136347495235608) (lf 647199) (lf 647199)) (node (lf 1080969475564863632) (lf 15435874390) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825364451415) (lf 6272559594774731063308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 1071984265669754916) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 1117019159478976536) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 1053947873035092032) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6051225691885624573972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 127556637884486) (lf 3408215) (lf 3408215))) (node (node (lf 87046200935750735069642768) (lf 1035927976698888232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495239061920055308) (lf 6711590988) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 6493992586751244533782) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 565253) (lf 123154362794056) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 131953610063926) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972287513) (lf 1103490770423824406) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271902) (lf 122058139484192) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288473613) (lf 14630469656) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 136354475212896) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 828747003226963980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179))) (node (node (lf 10404368998033204142090) (lf 10469687324) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 97926681079912863791333380) (lf 1080969471202082880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 6125057704176870785044) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 972886377069330494) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 1144046255204073512) (lf 12013887651) (lf 12013887651)) (node (lf 101553310987325458780586000) (lf 1008922871206690900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 891813891356016662) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 9060319256))) (node (node (node (lf 4899151877) (lf 139646433148939) (lf 4899151877) (lf 4899151877)) (node (lf 7449468967) (lf 14227767368) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1103500667102363686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 999917870841004064) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 123151745351704) (lf 1812127763) (lf 1812127763)) (node (lf 1458346) (lf 864791188845625398) (lf 1458346) (lf 1458346)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7453367404769078444074) (lf 3547567) (lf 3547567))) (node (node (lf 2214830093) (lf 1144000075715411996) (lf 2214830093) (lf 2214830093)) (node (lf 126457193447558) (lf 139646433067080) (lf 126457193447558) (lf 126457193447558)) (node (lf 1062978719843958954) (lf 882806691967041556) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391851) (lf 1044957172494745668) (lf 3391851) (lf 3391851))) (node (node (lf 10846928735012546469922) (lf 819749695282135084) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14295916691) (lf 1144037459110920278) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1044943975268007958) (lf 2023635) (lf 2023635)) (lf 9060286504))) (node (node (node (lf 1155085) (lf 819740897712504856) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 15704342604) (lf 62125695639569) (lf 62125695639569)) (node (lf 999919527894007962) (lf 134705745264708) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 972878685588357156) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 1053958868151468056) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 1008906378532274230) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 909804095509348364) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969930285327948841008) (lf 3342667) (lf 3342667))) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 1117015860944044104) (lf 58829979639883) (lf 58829979639883)) (node (lf 110620845065368920025317422) (lf 7969930269934786052116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391859) (lf 1071984269562069086) (lf 3391859) (lf 3391859))) (node (node (lf 1333091880732508196) (lf 1144008871808401452) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510599237829) (lf 9150639022727563657306) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 972862187813208090) (lf 7986798679) (lf 7986798679)) (lf 622603))))) (node (node (node (node (node (lf 548869) (lf 819211) (lf 548869) (lf 548869)) (node (lf 11611234467) (lf 1053936877918847020) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834406036) (lf 1144037459110953056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 936833390257618970) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 1008892084880637976) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 119860995244116) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101304989) (lf 134705745281094) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 7969876235535350530084) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 128649974693912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581232) (lf 981884781036519478) (lf 1581232) (lf 1581232)) (node (lf 131407277777123) (lf 1044943974596919308) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 118759604551742) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 704552) (lf 10671579287) (lf 10671579287)) (node (lf 119860392116362) (lf 1080990361923141704) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192090799) (lf 693636808134836246) (lf 132507192090799) (lf 132507192090799)) (lf 3408249))) (node (node (node (lf 1204363) (lf 105562176553024) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 8855473077860397006892) (lf 3288702989) (lf 3288702989)) (node (lf 48934106603545) (lf 1103490769752735756) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121530463204868280) (lf 972868784883023904) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302673) (lf 94563771711512) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862875) (lf 7305577262904345001996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 1044931881713664038) (lf 3244321) (lf 3244321))) (node (node (lf 1677910037) (lf 10469310492) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 1080969471202000960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 7969687075554907602964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 999913478834339920) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 1053947873035026472) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 1053965465221333068) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 6494001593950499291158) (lf 202317723467824) (lf 202317723467824)) (lf 9060024331))) (node (node (node (lf 4630814725) (lf 123151745384459) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 116561118134336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426767385) (lf 134703462531104) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 909834881834975264) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 16107044888) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 16643981412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738332016672) (lf 7969687071156861091852) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 128653330300956) (lf 120407060603027) (lf 120407060603027)) (node (lf 14228693124) (lf 1053947873035321408) (lf 14228693124) (lf 14228693124)) (node (lf 1630361895557480490) (lf 828753600833699860) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 15034097808) (lf 9150593983432754987092) (lf 15034097808) (lf 15034097808)) (node (lf 974947) (lf 127555698081814) (lf 974947) (lf 974947)) (lf 126452897726488))) (node (node (node (lf 1188989886728896516) (lf 1053965465221333003) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 1103500667773452336) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 1044926384021225508) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 136347495497752) (lf 10403111059) (lf 10403111059)) (node (lf 532509) (lf 100060658991158) (lf 532509) (lf 532509)) (node (lf 7181492323) (lf 828759097855049740) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 972878686393663536) (lf 3227975) (lf 3227975))) (node (node (lf 86321998758028) (lf 9371927859933582409756) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528773) (lf 1144030862041055304) (lf 4899528773) (lf 4899528773)) (node (lf 131957302050988) (lf 972858889278570516) (lf 131957302050988) (lf 131957302050988)) (node (lf 3244399) (lf 8781587036667273412678) (lf 3244399) (lf 3244399))) (node (node (lf 127005338427555) (lf 864785691555921964) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933972254741) (lf 1144040757645852758) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019663920054450) (lf 8191327228716233981974) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 128652189450280)))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 954857684774584364) (lf 15772016811) (lf 15772016811)) (node (lf 52232775721031) (lf 9150666047623862812768) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 1044949473094664218) (lf 2039929) (lf 2039929))) (node (node (lf 774698310208405636) (lf 1144000075715018776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 128657088397396) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690034775) (lf 1103512764549021776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 8191246171619522560036) (lf 3227927) (lf 3227927))) (node (node (lf 47832446984211) (lf 1144034160575987736) (lf 47832446984211) (lf 47832446984211)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 828744804740546580) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 972885284000301124) (lf 3342673) (lf 3342673))) (node (node (lf 53328528793625) (lf 15435874344) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535388921925) (lf 1117024657037197384) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 101165136347158) (lf 131407411994799) (lf 131407411994799)) (lf 3506553))) (node (node (node (lf 1597587) (lf 981890277923356683) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 12214435894) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 134705744805900) (lf 66526426882121) (lf 66526426882121)) (node (lf 16376496348) (lf 891809487940616224) (lf 16376496348) (lf 16376496348))) (node (node (lf 1302663) (lf 1144008871808172056) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 131956025983066) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010940122) (lf 8191020978444014092300) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 2214797333) (lf 7084324429206577840156) (lf 2214797333) (lf 2214797333)) (node (lf 55531042021443) (lf 8486457142587358347328) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549880550) (lf 792714901499150356) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473755) (lf 127557845844056) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 123151745384488) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 136347495727180) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 7231889371298733047830) (lf 132507192074449) (lf 132507192074449)) (lf 9060024344))) (node (node (node (lf 11074183301) (lf 139646433067019) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 12885721152) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007636) (lf 1103496268921569316) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 127556502716448) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 105559827677208) (lf 14026940557) (lf 14026940557)) (node (lf 12886417590) (lf 136354877866086) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179345) (lf 882782497342226444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 8191327237512327004198) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 864776895194464284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687883331) (lf 9372026958916594040896) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 7969741118750436147220) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457381) (lf 7969930296323065118788) (lf 3457381) (lf 3457381))) (node (node (lf 94569074278532) (lf 11543543852) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1035947767908483158) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987)) (lf 10469212171))) (node (node (node (lf 221195) (lf 1144037459110920203) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 17046683720) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610245066907) (lf 134704671424600) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 123151745384472) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672815) (lf 1053942375476953142) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 1044931879968833548) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 7305793455477668479024) (lf 3408201) (lf 3408201))) (node (node (lf 120956816359564) (lf 11543085096) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933703852101) (lf 136347495612488) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 8191237155624174780436) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375473) (lf 1044949476315889738) (lf 3375473) (lf 3375473))) (node (node (lf 1035927981061849222) (lf 8486367059599694495788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522401300) (lf 1144050653250650198) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523817079) (lf 747682203089240090) (lf 8523817079) (lf 8523817079)) (lf 94563771711499)))) (node (node (node (node (lf 1106053) (lf 17046683659) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1053936877918928940) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 1144046255204073572) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924184) (lf 891802890870751264) (lf 25233924184) (lf 25233924184))) (node (node (lf 385041) (lf 4832165912) (lf 385041) (lf 385041)) (node (lf 1080961229026328720) (lf 14630469718) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332690001951) (lf 666609712812425228) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522841) (lf 1044949473765752868) (lf 3522841) (lf 3522841))) (node (node (lf 10256777044239291965458) (lf 1144037459110920216) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13624713411) (lf 954868679756546112) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7969669061156398088212) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 936857586492899398) (lf 3473749) (lf 3473749))) (node (node (lf 53328528744465) (lf 17046683688) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495239061920104516) (lf 1080980466318344268) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913796782) (lf 972859988789952534) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3416479))) (node (node (node (lf 106501) (lf 1144019866924613643) (lf 106501) (lf 106501)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 1103496267847827476) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 108863999754272) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187857) (lf 622616) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 126458870415456) (lf 101717107957911) (lf 101717107957911)) (node (lf 139652943790238) (lf 7969669056758351577100) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309863) (lf 127555698212902) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 10469572636) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644964585) (lf 936830091722489876) (lf 16644964585) (lf 16644964585)) (node (lf 3277151) (lf 999906875724562494) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 131948912230440) (lf 11476983971) (lf 11476983971)) (node (lf 62127843418185) (lf 1117021358502264908) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 7969786155846221561878) (lf 132507057856689) (lf 132507057856689)) (lf 105562176487448))) (node (node (node (lf 1368199) (lf 123151745466379) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (node (lf 16644833497) (lf 1103489671985922086) (lf 16644833497) (lf 16644833497)) (node (lf 3482023) (lf 972888576092618784) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 5100863512) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 136355548954736) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709958095056) (lf 972854491231813644) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 1044931881982099498) (lf 3277119) (lf 3277119))) (node (node (lf 15944730714125) (lf 9371810766343270563868) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854519879) (lf 123151745384520) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1071986469458690250) (lf 7969786154746709934100) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3424615) (lf 8191327254005001420868) (lf 3424615) (lf 3424615))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1035951066443415638) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 7674737329858134196246) (lf 2007251) (lf 2007251)) (lf 327691))) (node (node (node (lf 1269899) (lf 85764591550488) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 15033172044) (lf 62125695672361) (lf 62125695672361)) (node (lf 999920078253867162) (lf 1103492972534120516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 882806693040783396) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 1008922871206674456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 1080963973643862070) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 936849886958714892) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 7674737344151785357360) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 1035922479140667432) (lf 4228128799) (lf 4228128799)) (node (lf 12101460473106039095364) (lf 1080983764853276744) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324327) (lf 8191246162823429537812) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 1044953874765119568) (lf 3482023) (lf 3482023))) (node (node (lf 2751782949) (lf 981879282807144492) (lf 2751782949) (lf 2751782949)) (node (lf 121510330785989) (lf 9371954915616207143002) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 891797393312579610) (lf 8523800679) (lf 8523800679)) (lf 1105992)))) (node (node (node (node (lf 1597573) (lf 954863182198259723) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8486511174787770613804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 134699569905676) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 101166210138144) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647215) (lf 11543085080) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 15704342614) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 6493920523659648335884) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 100065692762246) (lf 1144040757645852696) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161600707) (lf 1116998268757803072) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 6125012668180596998164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 1071965575314260038) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972919820304) (lf 105558888153128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436465227) (lf 128649974693964) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7231862349700968775702) (lf 62129856716849) (lf 62129856716849)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 128649974579211) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 136351656640566) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865689) (lf 134702523695130) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114775790) (lf 15570763808) (lf 17114775790) (lf 17114775790))) (node (node (lf 5435957261) (lf 15033171992) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287299617) (lf 7231817308207136849932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7674728331454972461094) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033136959498) (lf 119857237147676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14228693186) (lf 1008911876358930496) (lf 14228693186) (lf 14228693186)) (node (lf 58830516477995) (lf 7231862348601457147924) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408225) (lf 127556636950590) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 100067101294636) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 1053958868151484500) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 909828289865531414) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9060401176))) (node (node (node (lf 4899282961) (lf 1008926169741606923) (lf 4899282961) (lf 4899282961)) (node (lf 7449600047) (lf 704584) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 1103489672254357546) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 127558247759904) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 6711476248) (lf 10134659219) (lf 10134659219)) (node (lf 1458330) (lf 7822284278442500816950) (lf 1458330) (lf 1458330)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7674737340853250474026) (lf 3195205) (lf 3195205))) (node (node (lf 10477894764999764770828) (lf 1008892084881113116) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15436669062) (lf 116554004594760) (lf 15436669062) (lf 15436669062)) (node (lf 1071985919098699946) (lf 891813891221798932) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441003) (lf 1044946177512521798) (lf 3441003) (lf 3441003))) (node (node (lf 10847144907794660253730) (lf 7822239236948668891180) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14698569923) (lf 128649974808662) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 7969903249436533407766) (lf 2023603) (lf 2023603)) (lf 9328721960))) (node (node (node (lf 42334217805837) (lf 85767007469592) (lf 42334217805837) (lf 42334217805837)) (node (lf 91880723694654925561987088) (lf 16107044940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305051) (lf 1103512763743715396) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 127555698196516) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 1117009263874179096) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477601) (lf 100062269718582) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 7305793435686459179020) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 1044949474571059248) (lf 3375437) (lf 3375437))) (node (node (lf 6375596059) (lf 12885426216) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1144037459110920264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 1044949472692011028) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424627)) (node (node (lf 1400875) (lf 954857684640301100) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 9371999951612480929882) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647)) (lf 14227767307))))))
set_option maxRecDepth 524288 in
private def p31753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101e2f5840682430154090412380aa048a045c0750115024603a8090823f015408f411d80aa0472206c5eb081910262f58408880b17ac202440b8bd6102a311c5e90c4518962f486249f1701dc7c5414f80ee053a1afc05906bd3f7e3028fdea1870c741ad4f8380ae3e0a35dc6bb04054306099819c8237015408d50bf80de03640a98138a17b13bc019504b8186412a046c075011941b612880c705fa09fa34fc17d055e41b2102c06f04090d8602c8360840b04fc34f8204a177158c12246c18b0a190a34fc6c10d3d1b6639c86d88dfb1b6c37e50b98cd61a663c98698a16f01b405e82250082020285ac077031242ca0adc15b033919f60d781d0814319f405050b381a202d232ac65501091a263b48688a1630bf40cd50af80e24132856c6e30cbd19460398651213142ae02b851706bd42a683281a0a1170c448455033a0660282807c255201d429e37286f78f2a1bda852c07904c202d21c5c07b071519de05086770f26197c03380052109428e14780b4a073028481c8112871b01ec1c650a180ae098c05a509f86e20ef235bc2af0d6d424e849838ca13b00dc042509b8cc61afa84cc39f0622425e1b583528cf719ec05050958e120efa849c025016919ee33d90918cc6019a340c6810141423e2008458a11b04a4089508b8a7a0e0a7d3c4bd1f4d4226331870ca0cf04a483350878cee0282842c1d503bd1df63cb877d0ba1420e2dd829aa10307dc01d80628d93198c364507f825203040fc824f0d6d0a0e17e8282a03f12f41e046b7a07e1ce435b81dd001e001480f503f8cce1a4c81f5033a066078236bc7690dad41f62dd8296a047028481181a08d871ce4361507b80aa062c08e46e18f061b8283cc1b104891bb636d86ec8cab19540505077846641d60d881ca8cf319e40504fa781420f047d38676a0e709942de507181720204032906f8cc619ba836c0dd022141ae1ea848f08c141a62478c06a017015c80546b987a60fa2100c071040107f682b81fd0d721e32833c0c102ea066c08890658d1e1a9a360c7690d81418e14681caa0c31c3c36d8674a0bf1b0c39c8672a0bb033411c8292a06f01d40668239206d416e4628a8f01ea251a82cc26303d51ae63bb86b88cb3196438c500b84c6402a82bc5ef0c253ece3ce872b8f2e1caa290c5690a411e263c587888cff19fc05047218e421d1c3d147138f2e1c4a35dc6bb1f6609fa31cc5f9092a18e23ccc79b0f323fe2342c6850f2a19822bdc67d0d6a02842bd81e2a0ab1e4c35d5053835213fc0f146b38f061aca828c6a70cc71e0c331504b83f2412a827c129033541360509039022d412e01c80628cdb1e5433650499f1e1d2280ac5d1202a1d2281bc04b01151af63ca86bca06740dc35946af82e6055405080830cab19dc3c9866a8ca31bb405086550d01191e35786b70c8e194432f86eb20651b9e33d80a08c9b028433b867b0c8e193432f86e7206740cc0335047861a02841a9867b208b1e0c37350438352077a820c311082e0d6281fc0630006044281ec07b016940ee81c80a0a06b40d4050468f8f061a3a81cc68f206f1e0c33d50358cfa144c08846cb8ca21b2a819c00706a540c62bb89d08d171e4c345502f80760304094902d80c64036050900d0cbd40ae3b4869ea037406c35750298f261aba34dc7950d351b8e3c986e2a04f1a8c0ce5025818e066c0509023a01a1a8a810c0a70525046e06f811a8d231a443b486b4a03f0444031901d8d16406e3c9865ea0331a9480bc7950d0940563cd877aa027194435b50118f3a1d763cb875c83ab1adc05086510cfd07360e6801d03a9403e0d481dca01b1e4c33b500b835e07aa804c40102091dd63d085a30caf195c3ba5007891a135a802c01f0062072a7c9c5ef1f25400e2c4863e8da311041dd8fc68cb7196c3685001837206ec2f34fff87d61c6430a86598cb21e3a32ec65d0f313ff60c984c29ff717c43084ff98bde18e232ec65d0f0a18527fbc5fd069a106a7fac6070bd20b343124fdf8bd23f7a7f9c5ef0c293fc613d85a29fdf1c541f54fed8096073a7f5c5fb0c711b363cd86cc9fd3130438987970e7d3f9e1ea84609fcb0f4c1f5477f8efe174238ac78b0e293f8e301863e9fc31c44394c79b0e513f7e29586209fbb11842e8872d0f161dfa7edc41b1fb31c4438dc79b0e353f5e16f82e10552084a7e8cfd10bcd3f561838fd385220a2405a4fd1805a00bc27941bf837e09a41094fcf8c0210b47e6c10d08393f2e13382129f9318d42d087990f361dba7e3c6111f8b13047e1c7890f161d027e0c5fb05d60ac27dfc4231f7b0f441f44fbb803600bc1a04fb9836606c41714fb7863a0e1a7dac0ff005a07427d9c7930d8d1b4e3c986d28a271da4348435d86ba142628485130bcd3ec60d981b50bcd0d6e02c835a9f5f180c2574fad81ca0f8a399c7930e65189e2f486269f5717a430186249f530ef43718fa78f261c227d2c2650b350e1e03d83869f4713343174fa180f60c5c1c34f9f80b20c541ae4f9d8bea111430a4f9b86f615127ccc61309ee3e5e3c3874b8f2e1d2a7cac37b08c93e4e30986371f231e147c7c79b0f313e362f984330c293e2e077814e9f1317d430a4f8787b60f740194f8584f2169a7c1c1b704ce07ca7c0c48f07aa117a7bfc429076a3dfa5d5c3b707762eaa7bfc34d06ed) (ReplayFast.packedGroup 6 0x9123c8c01900520742159c5f50565196e11d829685670acc30a865b0f21484e2488460998b05640a98cc499af055c66b521184ce06dc0f6520fa03a0442906c2632405482e026808ea413171c2e5841aa40f1cac39f84c2a40b01c4126867ea40706bc0f65201896a47fe05383caa14f0e9c1888359214e0e0a8fec0d1079547ee03983a90e8d47e602491f7819a08bc04751f58a72084a8f9c5f70c6d47c62dd83c88f331e643c251ef89c23e628f6c3d308c147ae7cb861289f3138427c51e987220e3c65251e78b46479632b878ca26b44d41a851e3995a04b46494fb39f6611828f0c3870abd477e1678624a3bb00dc1c88082a3b711741bf51d9809e04128ebc1a90102417c100413982f6037409c506fa0de0202867c045219d1a161b983e70d0a01928eac0d701ba3252342c68501f1426e84d8200a3a7014c0e851d180a600ca8e7c4eb0c1a179a8e6c24d034e085c10151cb830e039c091503b82ea40ec08a51c98a86471e0ff82dca38b1cc43d1872f0ec215b42a091c38b8e18d28e0c23d019a023a14ec62d02d10a5614e80a9052946fe15182dca37b46dc24a871123773e3c31a51b989be13da8dbc3d108420faa8dac7530e9146ce3a287a2a3631c543cf51af890a18ba084c4850809040e084801b020546b62b68636a3570f6420251a9889a465a8d3c5610c5d469606783caa3470c741b051a189ea467e3a6875ea33b158c317519b80a20d0a1a3d18507350cfe19f801f068d4666382839aa32f12041ec8406a32b1c4c3a584f50b960fa28c9c337073546461ec840aa31f46142a2518d8e2a0fa28c5c7610a8d462610582e28a8b15b42a251878bb218ba8c2c75b0dfd460e39f84c0a30312442314fef80de01cc23283d31fde1cb28bfc6df0e1545f63c38614a2f7120c8bcc14908ed45de0cc84c8a2eb0f6423a50a3850e428a8b9c5d30c5d45c62c580b50786135a8b7c58b016945b61468306a2d7082c2ac516984160b728b3c7050e5d459614685c0a2c701cc0368398a2c301cc0389154a2bf1e243af439987720e628aed06b22b71cb48acc7890c29455e1e180b4a2ab13842a3446587a611928a9c6eb208a404c8a8c6e70016077a8a7c07307561d1a874c19b21d202028a6c04d0119452e02781d0a2930d4c8568066a28f0564040514584a20bf4179514389d2155a8a0c25105fa44fe33f913d8db20bca89dc0bd0726010c0424655817a0e4c0218654a273121c0b75137807a0d9c1a99135a15a0192899d1311df20dcc777513186ce0db47794e4799a60e54723512f80360232896c46f1f1544ae04090e9033944a60c082af0221449e05f8043072a0212892c4d10c5d42f627890bca24718c425b51218092023288fc5eb0c5d447603a816ca2371224317511986420c7c2f35117855e1a7c34881dca22b08f4047511387a6117a882c0cd2209406e0d2908120360772841c0d1210544460aa819aa21f0e8c3a3510d862a0d6a885c03706e20e54884c065220f41bc04151058472012c04751038316048a880c5610b0a156a87fc2650b620a5a87ec5b90c5d43ee11d862ea1f30a8c17150f78aca091a87ac59b0b3213a42ae50f3861a0d42878c563048d43be0298340a1db0474875c02f06b543a633686a4a1cf0c6c1a250e58ac21572871d051033941fe33186870d1e41fc0325087806e02e484350e18b3a14c286fc3950105437601881d0a1b716d431750d980620d0a86bc7470d02197c3768067000e0d4286ad0710c5d434e2f4862ea0cb12ec208819d20ca044a868c417022d409e3a39026a12b1d1c84a50cf87ce03e2327c6890c9d433601181caa19708fc31750c99f62074a863c30d06a543162b18242a13f1c241de509d8e52117a84bc31506854236067808ea1170c541a250878102417c10146bb80e2085c0d386baa0ff03e4211811286370c6c18c85e6a0e3012c11f808ea08305fc3a3502f8e8a130280fc1051f6b12240b5479b87a60cc41f442c98c3e14d2160c2c10bbe0b2235dc24d0d75195603686548af709742bd46af81761aba1aec05906b919461d386508f2f05d48174795818a427a3c9c3a3203d0a0e12882828f1701cc8454783875241023c0c06d20e11dfe0278fb48ef70164859477782ea42323b6c17520fd1dae1d090968ed301b484e413980de04e2042c06d0109080e0388202827701bc09d413f80de04fa040c06d01010e060398380827b01bc09e437f80e60dfa041c06d01050e0e03983828ecb1e2c3bf47578f161d5a38fc78b0e3d1b3e3c586ce8e9b1e2c3a647018f2e1c02325c7830c951a1e3c186868e8f1e4c84346f58f261d9236ec7930de91a5e36e86968e8b1d1c3a247318e8e1cc238cc7470e311c1e3a387068de71d1c37947618eee1d823acc7770eb11c163bb87048de31ddc378474f8eee1d3a329c79b0ca51d6e3cd875a8ea71e6c3a946db8db61db239dc6db0e751c3e36d870e8e731ce43b547378ed21cda393c7690e4d1aa63b486a88c931e5432446df8f2a1b7a356c7950d5917463c085d08ca71dec2e840158ca60052327c64f0029192e32580148c93192400a50bf82e642fa82cc05720b106fe03c81be9f9701e47e5409380ea024a047c075011d07ae02b81ea871301ec1c441f380ae07ca0f7c05703dd07b602b81ec83e3015c0f8421380f2084a310c5e90c41)) (q (ReplayFast.packedGroup 6 0x30ca971cdbb25c304a471a52df9e260d9c78e52dd9e2e4b6e1b38f0c9bef009400b8344998333046fb815719a133060ac815319814b6630b86591f7d4b5e1b8837506d6186402c84570fba3d1296ac1291c8934d602c80551b26049c69a52d38bde18d2968c1f70f5d4b36157825b20754b2e22084430f954ade30c8458a56b0fcc22752ad8c32115a421c0250f6d209e188837e9033120431747dd804a005c1a147bd8e8a130a3dbc561071118663db87dd108618641b5861f00b2015c75692ad0f5e4a9c95546198fba210c30c861f00ae01543de82a3058d1ef63de87dd1086187c02b8055104e206470f8d8f055e38ca421c8430fed44de00980052291210e42187b700b201541b58ddd02523952421c7b710861ee241cc6030c451ef641c87b910721f043de87b69bd7137c27a4d5f851a0c22421c7c10f7b0ed43de48398fba015c02a8deb0c3e0b0441c483d80b20dac1b88d689077015496348398fba37ac30f87b7226e20e41b5837100b201546de8f09024e10046af48398fba44dc6f5861f0f6e17a40578055002e008c41e8819107604346e284b1090218bc41c83b9108616dc0e892b6a26f11443ee4ecd86d60dc47844ea38c0e0b343114deb8f6e1fdc6f5836b00b201540308ecd1bb937ae3db86231bd60dac95a47dd9d464b243ee87b9002e008c96681f703a24b42751d2c90f6e016402b801700460dac9658ec70f5e07dc75147b580b2015c1b592cb1d8e44dc7ef87b4a597016402a836b1bb204a472951378f820eec3e44ea383a23a326cdc4131b35398e186913690ab398c0fd8ea28fab1f54210843510751f5641e842310a91ede3d887b7002e008c0e892cb25924b440fb87d4a5a30154967cda102523862965d2cb259b015c02a8e279b5a04a471352c9a5924b2e9658855088620ea965c42d086220f2964c7c10f7210a43df4deb815e37aa3e3c6df06751ed63d787c70f693df609687be9bd7180c25a47b78f6e3df46f552c7a58e04a40978d0ea58f34c40938d8ea58b078c3488116a583008400b81049efb02bc25a4deb8f623df430f8dea9cbf0ffc3174deb9cbe37aa71ec1291c793df69588f269cbf04a472f4deb80aa37aa768ced11eda13fc7be51bba3761cf295ac0591e353bfe81787a29dcb120c718c14902d1209e41e87b90332209a3ecc129025e34523dbcee50c3e01543db82cd1c624ac43ec8de49d9b0b343ec4e319dca187c00b80232562074495a47c783b61f1a3dbc5e9014a1f5471887b725821f040ca87ad078e1ee405880a500b2015c0128017256a3b347b281f906ce3bfc7a98293047618bc961c48906814b060cc92c09c63029472d8e3107991ede41380610f6d38c67188e5aa583018441e4e319c624afe2d98fe29c63015c71852bd845a0a4a95dc4830c5d4ae615182caa56b015c76681f71d2d3b9677292b4a5470abc3da4ee58c06188c2f480a51dca14ac1e392a2a56f1f74959d2af25654ab602c80551b7a04a471b52a380b23c5c95690fb8f8e1ee41a687be9dcb02c405780a500ae01541e68f271b823ac425892a309021f640fc81f71dca39ec87d82968fb31ebc3f1810d0fb14ad602c8057004a005c011834503a24ac478b8eb11e1a39ec1b381f70fb94ace02b8ea103f63982958c0a5078d4abe0fc81f71cd94ab602a8dc1025238e2955c05903ee39e2954c1f91dc54a9e00b802303a1497692e9182a54b1c6c39e523f814a48fa951c05700aa0b02950c46b070d4a7e33286e906d60d440038064a28b05dc8a246478c8e077a94ec5e10bca070294dc2a305bd4a660c3811ca52f0c341b28350a52b12242025091877a42443865293803e009401580311f0e1022948c39f071e0dfc19d86e10df14a3e28b92029c6338c40fc8e28a51b182c31f528b84a602f43735289a00207aa943c3810afa1ce437d528588ba04fa941c17b01ba045a940c3250bcd49fe05280a3062e0144019527d88e23eda5f4c25503c5153e2a78bd1864a0e22581c5f30bda2c0c5e88be3894e1902581c5f30b9217b42fa85f117c62c0c31f85690b1a0a8c5f482dd05be07fc09b8ba11f2a3e6e7cd927b8ec21cba93cc11d059549de460894301ea2a2a93ac05703da00a405a52738f0e1d2c27a52718c063f8c2d48620a4df1624936c6090c7949ae30385310c4149a619a926789c213d2932c48709ad498e3058640a4c30ccc27a51c5892247142e585c924bf15048088634a38b12448e29250a4bb10d492dc335232949663b885a6a4af18b40b581690092023a92ac7070ea1494e27091a1a3421502928c49108bd3c7e13685a29e2b3c541b38f1ea49f3aac1b38eaca49b1d343b9524b83b63ada924c71b0839400e304900299c308946705247838e13ea1f5c0f307d549161db85a0a48701ec03b848308f149063028622a47f16bc1e6523d866e17462e8923b8e320fa291cc075004e006403b9237820a05b2690cd311a420554650523580ea006403c8029242d48ce03a8079051a4852918c62d048948a603a8077245148be6948155193148b60e3922b89c213da914c48702d5489e1bd845ea44b01ec03b8481243d20063e887b301ea2002911c601021a109c07a841d1fb20faa910c37b0a8d407e03a8027003201dc80f8166a43f0f6423d521d8c5a05aa90dc03700c5486628385e6a42f074412352158aca) (ReplayFast.packedGroup 6 0x1ea26a4c0551a22105c6a447a99a2a0dac1b387dd0356029402c805700aa4b746dd8eab07921ea42dd8ee09a930eb4052805700aa4b946b58d111a924ac41e4818309a216ec9048d331aa63294094806d1ed534561b381ab0fba01546ea84171c9e04a43df4d138ade1402428c56f05d647ca3f1d2ad06ed1f561fe83408a4f149c0128021002e1f5424384850682214408387e2990b17cc30a48518042005c083805906da0dcc6b447d5a5621f523f1c0591aea0d9c6b647d58a4e06ac02c80231eae32143f18d670faa3d8472984bd1a291f5602c80550faa0dcc1ba8f431bae100c20888508fc70db402b805500460dac7658de32296105c74a81f70fc532160108017090e121408045278356149c6428f5700b201546f48d671aca0dd46eb8ef70822344a6b2c0591ace123402a80231ec23be46ec83a303f2093c8a58d6509a6394c25e87ab0f2d37a602b805506da0dac7658de31dfa4b2c3d44c85814a0154642836706da4a8c7a392ef1bd13d1e0d58c850a4e0d9c1b68f47082e1f7468991309e8f015c3ee8ec0990b016402b8c851d8e0dcc3ee8ebc990b029402c8055190a30f49778ddc990b149c02c8c850fba44ca642c1f90356321402c8c830c5e1f747a385b510791ea61d68183082e1ea47b5c0c303f2093c3a390390cbe000c0314d1383f21f8a642c4110fc5149e2938c8506ce0db43ee8d6c990b06ac02c80551a2632146ba4f5780b23d5c6ba83751ae53d5e1b6836b1af93d0620b87e2990b10447be45278a4e06aa41ecf4906e63daa293c5a90a4d1f261b3836d1eb11ed6640837118e9149e24680590c5e135495885270f8a16dc20ccd5506da1062293d2b10a4e0eb402b805506d60db472c8ecb1bc63d040608129082e1ea49664527a56201646aa8fc51fea4b243da8f6088330dac7bb41ab883220f40d5852706d60d9c1b687c919093cf605291f11eb11f263e48f57099a3d3a642c52703560d9c1b692a31e7a3212951cd8518f53cf61b68367014a1f749778f58990b0db41b3836b004a005c1a18f4e8a4f10640d5805900aa008c2938d67190a0dd46eb914b025a3a369688e8a990b016401280171ec20dc41a18f448a4f06ac02c8c851ed606ac02a8059190a376420c8e530252030402b8ec70a4e008c79e908122963a3279ec05500b2376472981750252030405886650d52068417b90831df20bf479e4c8586e6016464287dd1e91406e0fb901a990b0dcc41e8419035632142668f4700b24a8c63a90daa547361486d4f47814a0f22642c0a500b23da4642837306ea3d1c7b68f630f924bba3ccc79920ad482600b908d201315943174f558c0618826e9c58d0c7d361601280170bd60d123e4c025002e100c1a047c58162029414d45a98042005c2d447b18042005c88f81048b5317ac08245a582924a6a0d5c83d0832016402a81ab06e20d9c96085eb090a16946eb8e5102521ec22d2c059099e4bc47b64415814a06b62da83c8835720f429384191ba6133c02c81ab25463b3478641ab883220f42938dd3099e40242658d85083e4b042f5844d08021efc31787cb0be61e94060805900ae01543e28f431b9e3afc1a6834b082a3d4c308878d0f0a195c0d581ad04ba093c7aa85a50b521f223e2c5f306d618443c387850e961c6c90484f50f89402602c92a31c9339141b58e489ba7374c9518e4c9ba7016401080171ba640247a34dd38182361420f805700aa4b0422684010f7e1e943e58dd31e223b0c1a6834b0be610543088785035606b412d8f36a54710046fb4d858042005c804805900aa36141b592d51b9936166c28dcf025239226c2c4cf1ba604a47264d779e1a133c7884d6f855e3cea68ad14b1a2a35926b3c05900ae3b1c1ba8ec49acb3a341ba8e8a9aab3d941ba8f6a907b149c6b24419883201646aa8d730fba20f26aac059083230d46bb80a51ade355426692ee9aab149c20c8d6f00b2015c6a580a5079a16ec6b38d549adf01646bc4419814a0dac1b684191b0635fc6c28d4d899e0f1a20cc52708324ac46a64d6783f21f926a6c36b1a9935963e080610fc9353697580571a9a34560fb87e488330d9c1b6836b0a4e01546b78d671ac235f430f8d3701821f6402b8d4d1ac2015468a87bf0f4a1f2c1a6841508320d2c3088785035606b412d8d649acf015c02a84cd099e35b46a78d171a7204a46fb84070bba17946b382cb25454bc605292efa1b60f226b7c7dd1add4bb62388fa0835b05d4050867f0d52404c0ba81e3055a043416b82f7034106ae0d681ab0ca5149e25c8526a5d31ba482285130dce002408952ad8de61e3a847c62f1f8b16dc29b46af80de1aba293d2ad25ae423c1b68fc50a4d4b9e37b86b08fd3096c35b4527a11e0db497492d70c32029402b80230a4e0f34765914b1d2a07dc3f452cb80aa378c0948e588a4f423c1b6852725d24b5c30c80570046452c3f492cb03ee07ec76585bb1d494b2e7328e9503f216ec739508f8c324b2c29392d70c32029402c80571ec23b1c1e685bb25ce3be2293d2d70a4e01649588f648a4f4b5c05283670a4e0f1c7a9452786da1864974908f014a4b5c1e38f768a47149c2ed8522a5d34b5c052805925d20f1c6b952e783f24b9a974d2d706da4ac497492eba54e350a974c0571a9a07dc30c92e78fd23f167e28616a5cb009400b85eb068a))) (q (q (ReplayFast.packedGroup 6 0x331a20ac0a5078e022c1b5836d06ce3d3c08080f3015e105420b8f750962465c6fb44158202049c3df405f820203cc41d841500be1eba20ac08b06d6015c20a865b1d6242049538e7a8ce708ec89283cc8cb7040401c841500c6196c33992a7256519ce05291f08cb710540458101014a016402b8eb720963ba41e485b30a4643ea20ac059082a1f7496f44158fba1052293c4170f7d124e0c184170225105632f868b01160dac1b3836d020201547878dbb01ae10546bb8e35082e1dda20ac08b06ce015c755836b1e1a199c365865f0dea40a405880a500b2008c1e6923f0b3a16ec78a8ee1075e13fc12981f90502410c2be821523ea3b62195c22501010ace7a483711ec9072e0e5837506e63d0a0e5cf4506e23d82045c10100b2015c0458e23039638bc159832b047a08e470b81f7014a005c0468059188e18bc3f08487078e1f941da8e508657029400b808e8567016466880b900aa364c06b80571c4603cc69a803901620294721818104b60abc89486b70d2607dc36c8e1705e60bdc1498215045a38ac02b80591c4606a412a80b900da009400b82010d7e1b0c32586730ed20cac1a18e448397040402c80550116364c06b80571c4603cc69a904b0cbe1a2c8948e428117040401c805900ae015409784150116072c249809b02ea05dc6de8dab1bae36d41b88375209607e46e68dd91bba197c330861f2052405c6fb83e501f2003c06d81dd05661f2a249c101025e030401c805900ae01542938ec51bae3bdc06b904b03f2093c32f8d530d1612e43bb865b1ec21e9c2494527820204bc060803900b2015c02a83710f56067435386630d0e1a248258dab0a4e3af2344c05900aa3bbc6da85279bee035c1f280f88397022c06081010072016407980a500ae01543d681cb0f561a246358ead1b7a149c0ba8d53090e44e486a92aa8f5712e461a4689882a1eb40e583710faa04041ba8c2701ae022c09780c1007203cc05880590f820bdc3d583e5091203e40b786830d12417434586652252420474047ab83960dc402c8025002e1eac1a08f488f57040404581cb06e210543d687d506ea309c06b87c105ee05d409780c100b202c40528025002e1f1414985650b620d043da8f351e9618bc12d82af074a121c81a8c350f551f5602c8057004a005c6b38c591d7a1f547644c2780b201540128017187a37346ec8ddd0fab187c961908e8f8304bc060803900b205d4833819b055e1a9c79a868701f20f946fb41cb8f5a022c20a810100b2015c02a8ec51bae035c0e582f71ade419a0e5c0590f82382c3ea805901620294149829b0aca3d9402b80591d8a32042d8862f1ece058c12e8d0300da072a3eac0591902009400b8d550f8a3d842db83730c5e4b0c7a147c180b2015c762812f01e602c409b816720ba3a323d6c08b020204bc3d641cb80aa01646eb80571d8a04bc0608039002e008c24990811d16072c10a8239045a340c8eb8ede892705d406b812f018200e432f86610cca1a2c3a390170d521ddc07c819d07ca12e424992b681171054080812f0182029402c805700aa005c0a881590faa3b146eb8d0302ea022c10a87c1206e08bc7458edf2102069412a909a8f83015402c8dd700ae3b1477b87c103f21adc79d47d5820205640a88059014a015400b87d5011a32d23eac1510202056402c80a500ae005c3ea808d19bd1f560ba810102a20dc41ba8159025e030402c8d1519e633fc6838c271a0a187c3ea908f19d61f040fc86b719f51f5601280170fa91f0602c824f04b63bb22d4d04b049e4032293c415020204bc02c8f17186a1f0220ac52702ea015402c81791bb630f4080812f01e64ac426684150b5205bc3d64527814a149c1e34cc183ee39ba293c10119821a9c6b48d4b0cc604bc060803900b2015c02a85271b56316406b907f1ae63b1a293cd4b025e030405290811ad61eb424385269ae713442d44d6b80b2005c01181d1189935a6080812f01e644e420a87ac9acb005c8664cc18972040409780c1033a10560578151004201640808d4b1982053c23f81591aca1f7467f83731a0a341c26784149acb0164613862e9a97054468ac0a5002e023261ac4bd25ad21ae0ac80bb01051ec60128017090a0d0232dc411085210bc30c886a8b530294293d20907911056316841509ad06ae8f285a08203149c02c80570b5234541b881ab1d5a352c7628c591d92187c08092f0835716a429381ab0cb6359426880590f6230d43174d65a562196e0d58d1506e216a43ee852700b235cc3da865a8edb0abc3b64d538252438c03141018042005c1ff8101090e116232dc021002e397c08241ab835634541b887dd014a016496e81ad25bd06ae68a83710b52016402a81ab1bba3d9472a81290162029402c87af03f207dc77d8e910b72196a0d5c5270356187c20a862d091a135c22b4d49844a021268ac5a90fba149c0d580591e1234546a480591e123d2430f8d69091a11541ff84d69a9301647a4861f08ad34563ee85a900b201546e685271c8a04a41d98f09083e3d241bb861f0de21f2c3d4c78d0c2d16a61b583670fba149c0d580a500aa34546a485a90f52187c22a83ff1aa61efc20b8d649aa706ac29387dd06ce0dac68a8d490f52187c22a83ff0b52029402a8d531acb4bbc6e74d5380c23d040d547a986ce1f7402a8dbb25c2) (ReplayFast.packedGroup 6 0xe228dec5e505bd3d2e24181491e95467e6b58640a31b01ec7c38405080e0c5c07d8032a317232c7ce8a40a307110422288de8da3123c3684bcd892a2f328afc01f062e457a8bfc5ef22b145e63af874d24cd457e205915181c203fa8a3c72b230544de16c8c488edf1d6c3b751318bf60bac31b512b8bea184a7e2cac715b63f1455e5117805e007c08251158b8e1842885c60b0c8943ee38c8750a1d3182429450df928a0b9c5284f419e821e7a86ac18701ce053a866c94b05ce295a860c13725353f167e29064a1231e1c30b508f826e0b7a840c75d20ff1dc42d0507d87761682837c5f70ade18d2836d1b90b4607d428150678c0a147a5c3c56d0aee2e1a832c3d324a1414e76c904b88462a627f0c3d308ca3f841f44f7d89c23df427a4bd7893a2f5a821c335206f46543c3501d9f1e376a39ec4c70e521cf27e5c01f03a13f16270918b0e5d3f0e7e186169efb467c2a34501869a140232ec56d0cb93dae24a84c29ecf3fcc7b0c6111eaf17cc5524f51866a3efa5c2cb8517153d2e23b85d70c5d3d1e4a482e714a93d162a2856d0ec21e8431b4f43929a0b9c52c4f418f12415a79ec7650ebd3cee2b791f29e6f45cc3204f358f0e3fca78ac0170fed3bf68cf84f69df717bc7cc4ef9926e0b9c5214ef784d2170a778ca4f1ddf0b9c4a14eed92760b9c5234edf928e0b9c5294ed9886a108452f4ecb833221ea764c6430c82182466b4ec785aa0c12762c6030c813b0e8c6875e9d8309a42cc4ebf8bde17d452047f3a2be151a21cc437087223223e6c7cd05ce1fca75ec0c521213a561d592869d23014c1a14e8d817644aa745c17920c9311e0628c46835b031c0d64e818c52485a689c5f71a25397e062929e9ca30c3c9484e4d80da4a2a724c0c1218139162fc91bc9a93096c88b4651818a1942159c3b305650dbe2b1836e907b01046a447c98f9220f2721c56d238905fe0bf92849c5f02fc86f4e2d81a247c2715c3d12445388e068907c9c4300fc8a34e17817e442a705c25704011e4e06487928507031c141478b874e1e2a6fec25920a51e0601b87809b27120c6c94d678902359a682c1b91a0930ee0298c3a8fbb0e7c3ee45a9831216a26fbc1890f8121ae01f886a9bd3039c94c4ddb85d63faa6ebc0cf22291da605c87688677142c19d4551831244b20dfc551037d373e6b98dab011d37361c5838907b20c5c2054db587120c8c8bc4dab803e0e22323c4ff0c8d364e0a484789b0b18b46bbc14908ee17941714d738152084c01883889adf09a405a48618772130242dc07310b63e044304d6b8bbe0b726b4c26d060d359e0a48c269aa706bc0f5434785460b0a115cd53101e08ac6b387f900e601b42b18807101a1ff4199834722c1359e3f582770fad35568ad8f809aa701cc0368561101a1ff440391610ec61c1c6aa839a8d8b1c1c3bc422b8fae354c406856304561fac40387fd0d8a071c3a68d5509f5354e6a9875f0e9a201c3fe84e109ea355619987f8845701b403885630fd6201c0e3822a9aa745844034d4b838e46e269ac26303e13456016801b03a1341e00d802f0685341615a81ee9a0706bc0f74cff8b4e479430b4cfb8186191a675d01d00c933a6067809099bf085c8364cd784d2154c2cb4647a26e191a5f4c1a917d133460278106998f0cdc27c4cc185d2275a32dc65b19ae37f265ac485080d0ace1b582b297132e145c4856b17192e162b7856d1709316619b833513551a2601b8688988f0dd425f83c0987b069412d81dc987708b483a4c3588fe309e1ec847690ab179c18d883b89da00ca32ec5ef0cb91f76187838f06fd1eb628783608f4b154c1c446e5836e3f2a36fc053039e08d489283c48d1302e483780628c3321540fc8cc08b5311c42594527924e24b40e38942882b121c804436f8416090a1a5c56f0c6e1e7c367875705621734281433b8bb617542f090010657098c0f6410186de0e5402180bf07420c3408092970dca411436f870d067610e41de410186de0e5402180bf084e10b419d917f0779022e213842d08662f1a02fc5f109be49cc309401780be005c045805506da0d9c3ee8dd080bf005c080808b2562017a0d6c1590655040600b808b02020d9c1a584d100aa029431787dd035a37521a5c0551b0a30ea080c08b002e017e3ee805506ce0dac6e74017811601643ee8367002e392430c841500be022c1b3836b0fba005c7a9861f0b52015c75f8101024e0d2c2938ef11ea23f14265862e8c3310540458101024e186200bc0a5078e040409387a501160d9c3ee841501ae017c05880570972133c3d680c10a4e3b0c1a580170d11149e08081270a4e022a3d6c0571c9a38847278183075a105c3d68f6b1c59186630c84568fcb187c22a46198a4e186232ec65d0c691f8630f85368fab133c3e5c45b09611f06238814e8f7f05d406390388f63080436192048f5f02ec87447ad8c3e1eae2dd85368d1305d406b86890d1e1a9c0ce81a102b20bdc680908319d1005e25c81750182029400b87dd0d121a3c353819d02a20232344c49322523cda1a5c1750182035c82581f9049e197c331868b20521ddc1a6834b22a116a66c28c78882b1054045836b06da0d9c2d48f4f0f62136a2d4c101024e1efc080812701161e941b3836d00ae0d2c3ee8ec11e7a392c89880c102ea16a232dc15902a6)) (q (ReplayFast.packedGroup 6 0x472c98b812285830474160536587720eec52d5363956210ac54b53298c06190425880ab26514d861da9146a6bf0b944df5353953e231451d935326bb0f547e75031a06227129add349157a2a8c21688c8a6b317d42f98a32a6af270c1728a42a6ab27241728a48a6a72ab42478a9ea6a34d4445a842d14bd4d46221842911754d3e9a68ab3091e2a929a6c49509222a5a0d5c3b7035545661bd9158a69725fc172896ea6934cf499a534793aa0b9452a534585ba0c1c9a1c261019a0a5a9a0c2df05c201e499846d18be61b4299fc07700f20b826efc10d1bbd4cf6222933b8856110446d5339a66200cc99bc14505bd4cce94d814526654cd699a8433088e2da299ac8dd085e240a999d29b2642050408e533185520aac019511d80ee4472570c5f50be62b826e7c2e11b9e05aa993c2e105be01e42ef9326a447488c320532f821a4cb61bd8de09f0b0eec7c2532b84c2084a994c189262d4c9e7eb82e1264b09a431f53238be617d457e53218546182c98382ca837f0b740df85e6a03303e480c819ca63f0c5c1c4531d8ada4b4a98dc37b1c85451e24791471f012dde1dc83b516ed2e2e1dc83b517154726273857723914c662ee83f30c4149e615192789f2b04dc7ca51e7a3ce415a98bc0b31fad4c5630382a326270b7416f86e50282051493c531180660aa442a530f892a3ff2689c34d1a254c36396871f1f9d106e20d915f8e3e1cb2764cec9233d45668ac92ea804b00941c54bcd89222f32012c0250902359c1ec847722be0e22985c2eb0c714b267e788c894af4b2452b44ed8c1a13b42f35309893a12445ed52c3a5862742983c6e505b94c161da84c0a60712745ea53018bc60b72660ccc112954bfe19491eaa5fb071c4cb52fb9f2e184297cc48107b210148cb92f7862e466a97ac1c713154bce2f5856510314bc6029804f08154bae396908f23014b962f482a30c0e179a970c3d5141d45962b29164a3d747ac9334d5588563552948d29120224b72953d2a713a54b7e19a9269247748ec3a84f7d87a22f4a79bcf7d1e6d0096012838a94a3294417289d096b30cdc19a8b58a5831e8c96e4a4da582293296ec5770bee18d296bc33723294b561e984e10bde4194396872f0eca1d8414f91c722a94b462708ff30f0e1d2c3ae84f7043a4552966c1c71f314b2e19b8cc7998e1c5c1f452c985ca275a960c2e513994ade52592b385ca272a945c9d905ca29626c2c43f117d24ee07a88ca8c53329c20b8cae804b00942b28d850c52210e4e382e9127518a601286290c5a4acc421856500f6190c8cf858b1ae602d24a3c1ff22a918a601285651b0a18a44a3856525154a160ff91be8e331c643a85237854646fc30382cd0dca0b0a314c0250aca36141bc8629234248dc19b870722aa088410e92848e0f0cdc383523785d224e2818c2e5148918a601285651b0a47141bc89cf138a2764314892d09c20cdc156903125824adc4eb8fdf083e227c07a83ef0e2e1c143b083970a820ecc2b492370b86148c2769058a56f00942b289cf09c215944e789c5066e4ada6d5c4950c6936163168dab1b094b0e1748944a3430ba44a146298aca18a41bc89cf138a27644df84e1066e0a8c818860d258246842a783890646179a960c3370a56275c95bc9c308764a1a8d0c60d238a2f4428f50318aca273c270903123414ace0a584770bba1902958c4df0be23e62280c4e70aee1402956c1c7130941ce83985c4a55711cc2f352a785ca294a951c2e513854a7e17289cea42f09a416e5031a06227628f9c6030c793cde49682e51269009679b8024998f1d3c93347638be2184a012c7631aee47cc49d91f3004a331a8f9c7631aee009490b892d06f2251c49c8943066e13848f9925589ea088492a4d77890635da90bc025242e4a2a940c32325014a4627385770a81485e3b1921708d60b8291bc5690aee414c4e85217a42e00948698cc0852703441495217804a48dc23f921709c2437419b82e913b2273421b9286a46f1d8c31785d905b9485e17489cea1bb0ba44e24f7d85ce485a6d5d0dd1b56373c91b47638ec63df401290dd1b56373c49d8483246f052491b4f7d804a1d8c663c2e9138d1d8e01281ff06f23df47a589471e9624e44968943066e4554383c75f0ec61d343838cc704520e6a7bec02503fe0de47be928b85d2274a7bec2e9139e3df44e2521785d2270286ec02f07113b0e025808c804b01ec7a58ec321ba434c23582e30552485c1c48025003e428c0e88242a42f029c1c4801f011a485a86ed28b1e963b0c86e8eeca5173b0c8cf928b1e963b0c86e8edea5173d2c948894b2516109449e52919d8643741738a572522109452450dd851a090c122838900964372945c943129a4a2c49c5299819e0232948ca59149e2914945c4e1066e4a1e27a8f971fe51c6638c83eea50b331c92ad25507353cd68ca8f34a4e724e41738a44a47f11fc3174f379e6e190423592238bbe0b7a761d16d1d85482693383371489419e19b805ea0a714ac8334ec383fe3d2c1bc8eed1d86434c23f8edf1de245543af87152412414c77c5209a4120b9c52291f51491482649c893d23eb0cdc7de4ec386f23d2c0ff8eed219a3b7c8fa82e7148a293c7618a48a3eb24e44a1893d1d870cdc8aa83d1084a3b0a8f9c93912863df619b8f7ca3af0a8c8e751c5863a) (q (ReplayFast.packedGroup 6 0x1d9659b82e514251c1e8db864b157a192c4eb93df002a2bfc151829f0bca192c56d864b15a628fc27085fb0e0e2ac41e984910eca1cb48ad845e8e0f192c56984e10292120c23d83790e0e2a0257fd3df0c9600546d18ad30c962ac416e81ff22b63f1200ac015156a495400a9327026e052497a9333086e4c8458393a715fd4c862fa8aa922ba2a6a97ac0151515495600a91b78c962b1a830d061077945e61728a4aa2b70dec540504b8dba19aa3d4c74f0f513e5e8ad91ec9b6f085c9ec4707866e1c1c92a85468f6336dc3b8874b0eba48ac327c21d27b119168bc93d888733e5c30b4339891a15a4322410f849a1ec200ac0151532043c9998015054210949918ab9139a0cbe97a93ae8543192c55e410f95120056990810f086e4ccc9938149026e4d6400a8a9f152e13841e9917d0e561d743be8461053e123416e864301b707fc2b48542802b10dc8ae8aad146a13841e88437100a3e243c387130eba1df48db83e9053e0a8406d8337065e0ce416e801503fe1bf42a1854707560dfa087d32126664c9c0a481370c9605445518ab1102a2b4c51f843907a2123c83584e10c024cbc9e2904b0e5a0cbc19c810f0e2a1d9432791b6a6434c9c0a4813727be2a1c54283d5091e17cc215906b20961cb4085878926424df29efc64b15254f5e30085d0a79735541bd9030a78f071c9d7c6111f2f3e5c915538d9f9e1c6c3c2532f8c02043499752918c024a42997c48f20954cb6199805ea65318142958622a5230434825509d8692147a5abc33716ad412e9e5846096af0cd45ab5011a13a1d226f0c6012095192e3258ab50c96378455c4e9385464c1c1a34de1a65a192c7499329095e2afc5539011004a48dc53b837b27c63782808d237154e273454c8abb252212742b6821d20224cba948ca9915764f6c24e9290a6bb12c4762509380f6424a997ca37157e4e0455d532d82924c9c9c6525d859e20e2808d01127b13a4e3258a4c95f710d492e46f38de61d42325c64b278e2bec56493d7179a2aa491b8a9b158628e446083d51f9e1c74395925106f629e26d1c14905bd2bee3259237278e4f5c2578afb275e3a4c91b93e309222a7c4e98a3b118a04340e68991038e368a749d237275e48dc9f184911d264d74012932d038e27244e289bf265e227a996c983240e4cb2749d23727c612449ef8025039a3a4c9f2837b14e54f966d18e9306f628bc08688b6a7c7472c08f82ab05bd4ebe56a8aa515060f541bd939b275d4d769ae856d13aa071c4c9535da7b6124431a879d0f3e1d7438f93d9043a27244df935d113d4f7e248923727b607346d19291154228f408688c6a52315b431a90492455481e449897d021a261a79ed2fd13b12bee9e393d7095e2acc9a68aad15f62abc4e58f3d15564b743ce874b2387352c4c44f3d939614ac0e68989038e3a6a57dcab3269a15b457d87a10cae41f45304afba7022bea52ccf3d27b127468e185428c974f049e3864b240e296481893df09220b949539355268e0dec9488f8113a21cc43958fdf0f461cfc20f92b38c720bec2614a5994b22914953935509c20dec2fc83d51f021cb439787650ec20a7c8e38546a40f4f5c95b4efd885a481c7c0464ba78e4f5c77e864b25654f862e484608c970b9432589d2a5674f1c9eb92b31dfb292c3258a528c771dc43ce85a305f218ea6dbc4e10b4608641118efd27b12c260938db695f72c2498a8afa961317e431a856d262a2c229efc2e513b146ee8dd84c2a7bb17e42fd8afea7b717e42fd8a329203124424a8900a7b313842a153d7a78e4e369c693d5829245ec3dc84b4a7a7071c44953d1a49a169a92ec3bb24b94ede15493b6a79f139c2ff856b279b076c28153cba2be10729e4d27b0a814f1e993814926514f169c891eca43f12240a4921ea7870dec1cb53c1a53e293a9dfc3d1198d3f8619a8a5a928f0dec19b86b91fc21c5c09b8761128e0b8a598c60323bd284659882e514214c361ea848f261a41aa9ded11906c14eee19b86b9277343ec27d53b79fc609a41094de1957e28dc54c88bf021a12746f053b5876e0e5a8ccd1990e5d4ece0b4816b2763012408253af954a232c520934f1f9d4eb61359288a0970f442e8442988522d7c21688d896d3412c5b4842711b94eae7e7889ea7530ee453953a78be645729d2c569091a47ca67fc27b19fd4e8e0a084b0a74303ac08f538fa71e13029cfca0705ca2c929cec6090c7d4e6e8af8f808887168c2218770a73309dc2d153978ada479a221c75d239110a6214844311e94e562288626a727007401681049fd33fa435c53918e5a1c5435c538f8e8a1de29c6c14923792d8e1dc83b516c505b6026816ca7170f542478fcea71315b489853878712007c0828168a5831cc49605385843e0e6a9c1c27904ee26829c0c56d0bf618d235fc3311f7d193e150864f01ed192e945931b206108060d3864b0d7e08029bfc1b126554df67c48a30a6f705e43d75379a2ce0e5a9bbc3b926eb15b42d0537387a6484a6c2c4371b094dc613b91e6a6df0aa416e434b8bf60d2a5edcbdb16594db64e3931785ca291a5edc441162d1ee60559316802f005c3dc4bc7a6620b72045cbc708724cf447f808b17812f1e5e38d8517b52f1e5de8bc7085e2d829b5c07705bd2f6e5be842317b54da66e18eb31dce38ec3b68f06a6cf) (ReplayFast.packedGroup 6 0x548df830704c2084c9a2864b803a041489c4023802a48a455c82dd060e0a2410980231fa51746953936d0c960a8c14f837d0ca613844839031066e0b944e589bf07a617d42e84907949628ac52283d30bea48f2471c10d1b85192e953936d1b46192c4e589471389192e172837d0c964a2c2f7861523861e1a41dc60b26250fae8e393d887d30f547e6437d802a121c1f4829f0bb2177c15582a307d60df43178a570fae2a4c41d88e291fb0cdc52948e395022b4c51f8ab115b60cdc27083d30bf6174241dc48702924eca3ebc3070b5a18fa1bec3e90bb20054243837c8f7302a404744f9a17204e21f5c015090e434c2b3833f05460aac2ec829f09f220ec9d98137029223f418387b921fa0fac1e9926509c21f5c24693db1fb920ee9538015090e434c2b3833f09f2194c151829f09c24db495b83d30fae4f6c2e887f3866e3f823ebca83154a290419b93d68ca70aac2f28015090e05249c3847a89f30a8c14f85e5002a4edc3eb838b09f229f454f8a8f14760cdc1e886010ba2137c8018aca89f317943eb82a3053e138427c865307a64b2c7f08cc68ca72a5c51a87f31bc113e62708a71150a28c44e38a8714ba18041bd83d50666194c76e87490dfe13e21f5ca9f15aa28ec46283eb15591f5e253917a8ecb071c4d844f9a70a13e2230c74b20fd0fa641d84610eca368c4718beb176e30645fe83d1066e12741f487110e521f5a471ca81128e2ac21f5c49d07d51d9641d8a9308c31d9491b82df026e052447e87b907a6274c5ac8ad511c61ae4388872908c2127448380611369274e4a38a8314e60f4c24e89d28f731ee45428a95093a0f5450684610e5a1d3427c92ad138d2836538833314b923f654388fd1559277e30f8e8891fb2a5c3f993be8ecb0b7c09b81490eca2ab45088ad511fa2cec1728a1691fb0f4c24e84610e5a1c5435c8337273d1ee647e8bca8ecb0b7c0a492b70eca277c59582e5141d1d9616f81370eca1ee44efc94720611ee698a849d07aa291c23087310f46376c17289de8ecb1d944a38b2905ca2832390c1410f711c762fc87210c690fae1e88601021a4a4420e81370e3a05a438983ea95f31bdc38548e396da2bbc7d988e291fb2efc57c8f9d11f93ece24e92909f3b12747cbc3d5252136d62fc849d07aa3ecc31a4ac3a02a46e255cc14105bd294e19a8b5a93a7118439687150d720cd4573929111ad274619992468fe70cdc3f949a78b1618fa41dc015266e121c325830705ba0984109801d23ee04140b7464b9076269c4e9864b138e251c96f89f2934f27444d383d307aa2efa4d3ca8f16b20fa41728717134e1d3c92349d193a20f4c1ea82e51655274698b894705ca4b7c58a483b9f3a4ada3f9c33516a91df624391710c79192e1e992e08a7f0f4c1ea8bc08a774c9416e432f890e129c6da8d9285df12242034015802a2ad400a8ac305de177c14f85e5065e00543f98f9723062aa45648a9b0bde2f3430a83d50f0e1e14395875d0efa3e3c7c0853f0a762742177cda3065e00548c18aa905de2a6a197d1b7002b005455c832f0c96005499a432f9f8a192c00a89cd065e2afa325c64b157a005641d80150546192c4e982e51d8e294a7e2c0150bbe3e5c7cec149264d373e5379261150520ee00a883b0546192c763483b9b9e20ec00a82a31f3a272c4e4842b22b53e766e7883b002a0a8c86491789b9f00542f281490906373c23d44638a8249ec231483b8c96005414f82a309c217943f9883a9f2f4c9c9d18640907728fc55186011562123c1ea877d0e3a4b223f9c149264e4f52275c4eb10750cbe2f7832e854312743f94015802a192c9ad4015802a2ae41508015139a2a642f9832e8543005415047218e42107259bcf412639005659b933d00291ec62b687b094670f4c3f9c7870e561f5e8478460802b2cdc7e28015153e17cc30a8a9f08b61e1c3c2872b0e3641ac8609352802b00547e28b3713920bbe2f982ee802b3f1459b80150bde4f1c8ac8982802b3f1459b8015253604dc9998aff154900567e28b3726b2005451982efa4920b7a00acb3726b213847e282ef0fae0b7c00a813705ba400c8ae81ff14e62a741bd87f31ff51f5e55288cb23160f549c64015802a122432ec5eb06fb159c31742ef88b61234247934f11763e7432182dd0f0e15a40ff875d27b100567e28b37002a17bc24893c706fa0bbc4be437da5363e5c4c242ef892219742f78ff9130a1f5c96a894706fa0bbc30a4ff989c24b32177c7870f0a1e3c3a5872b1f1e1d1493493731ff2130c260817305de032484a5249826e4572904c2e511653e5e09b8f96a387291c3a59208a2ff04dc57f515b939226fc24783d51f121e1438d93aaa1934d6417293cb14911ea63d484f6a05f29d49308a609f8b2cdc3258da326c63f149a78ab3155a13844e58a7525a23fcc943878f071e40ba7e2caad13964ccc16e8a3503fe3e243c3874b0eba4f642b4863f0c12470c55546398c7245fc3cf44eda39e13b499c4e93a4921e1259bcb370c964cdc7499333237e4a6c3728137028249e43068adb09222b4c5518acf258241aa749cb370c960b7c09b8a3f15464c344644b378c96368c5584b078c163a4a57fc42b274d284e27c837b0e921ca4231470780a6432221cc37b25d50056383801514262b544ec843725fa10e2509c0151529))))) (q (q (q (ReplayFast.packedGroup 6 0x18e21f7c0f507dd2f462f08bd108f54abe24190d2a55b0edc19985a1249a13d2817d02f23cd4a5e2b691eb0ca60e3c2d0513f830a0e8c89f52919f0e1012943c7590f411f8e3f18610a0cb0e1423a44f789c21d3c3b0906509ed49ee2b6830704da479a840d0810a8133ee1278cfaa4f340040f752578a2e3e7a92ac03901b2054c060813b1b9e0192924cd0506c24ef401882bb03dd48f61d69296a46f0e842099296a44b01e413380b4a3ef0e9c1888350a3cb03640b9813aa2130dcc1c99108a38712ec0bc8e48a36f039c6fb468580721a12868c18321a146ae2a98ec0a31b033c046801f070d462e2c285bea30716142ac4c278902309a377c7130ddd45e60948da0a2e33acc1578f06a2d7030c033515d89d23fb271ec5df1b45371671e8dc4a2b70de42ab5159a0120052749ce9319094506060819b20a2019289ac3671ea5432630582d49467124451950b98b46423e8f28612a0ff0a8c8b4506d8e961d748dc9065a7b2070c0ff8242a05f09b4181479d89be1e743cf87a10e961d5c32b906ca0433fb47fdc20b26013fb62b1916a9fbb032c0874cc78a3a2ca20d6c03f03592f0e0928bc293631584663483d890626c205ec0bd1079388605d8e20828f120c0a34fd7890246aa7e6c17722812f0e0ba8bc29cbf0dc401e80648d6b1ad43328063000a077a3bbc1291cbe0dac28987770022000c89a4fc985160a1405a4fc5860e0a2c9934fc188aa31ba7d9cfbb14953e763a584fa9efb18242c9863e9ecf01441a04e59871e39627a0c4ab09ad3c8e31f82690a760b84076814e9dbb18fc76ac265060d130e0ca84c29d2b12447f54e69a37e08b4183459981521662717c5dd0bbe03c26f0c5e30bb60b126e7c69b0cc136ce21f843b11b5146e28d85e697eb05bc0b580e123b12b569848ad517e9170e05483c70b8536be9c89064972711145c94d9f93120dec4c14d738312059a670c98513020cc44c14cc78b06156260cced519c239a25e9c07b17a528360fd86888a47430c2914147828e28325fec26104ca15625fbc0a7078d2fae059902097b7010c7174acb81522b2a5e9c31700652ede5db8d390252345a5e1c0d702252f061468248976f049c0978d96975b0b546af42038a7a080a191c323070d0c9e2f285e3064d2dde77381f91d652dbe05384b696db120c1f08147120d14fe29f8f7d1785050e0a1847696b30f1c2e24b558c1a0a942f34b438072019259dc53d1d29294e52992af1cc12cae07585e6854b0a945954b35809a4232529c1fb14a52cae1538032965309ac0f64b1f963e23642228b60963f10fc21b88dc95b706641da84c895ab12545e94ad3975a0dec5fb4acb878e1702558c607059d2ab67748a9f83f23ada54bc4891f0e00cc07d8406951f2a3c58f8b35086a2d0a547cbdb087610dc58d490d9e0e3b9c17e8e3a92032404486849d120510a676c842894fb243c52bc48f1215294e9578ea0949701440824a3b890e434a51ac0e301ca179a50bc2d90585284e0ed8fc0942303840b54a0f8c3e3c32506c3e108ed27d6132829a93a729fc1da8a6a936b0eec5bb8b5493233d0496948ff8ac6229e243862e9147021c1458244907715b47e4443d893a2cda14ec2f91f25074e14e81d3087a109c5b7481385d63e4a3fdc44714b91ee621d844711e913b627689f5088e229a276c42f0866228a1bec141096d0a765e088ff08622d920e9c8e708462422011c1d306fa17ac00a8487053a18bc2b387b9237e0c1c1448213003a008c15193372536050437292790bda177430a87870e961d7427687f7918a29a403089908f731ee40119359102618543c387850e961c6c3fb84e114761fec55647f7a6b240bc3fb8a2f24c228b23fbc7f724c229cc1f488b690272b5427092fb1b9d1ee600a8487029205a407e87b88ff723141f48a9e8fef22d41f48a5e853b0054243837d0bd6074c317856700461fdc226829d15a6275c5518a6d15022b6c151929b0666368c09b8ab1093a26540e38a128fef005424384db21fa0c1a2e8cf1501690a760e98015090e0df42f5862f0ace008c914844d27c62b4c4eb88131546232451f8a6d15022b6c08683330ba22ac41ec8149053a368c4d8925702d61c8420082a91fa635cc7f68d9f1b66085c6d745d18c020f541bd849d07d2457c22f41d38fee0a8c2e881d28fef074c3fb9357254e3d9c3c3874b09c2373c93085ef138a4f1c4c147f7907617423b2ca430cbb138493045d1a54e4d6430887870e961384818926126ad13b62708dcf2392174427687fb24c21fda2e8ca7b24c2299a0e9c37d002a121c2e8865d0bca177c15482a3080e03f48ef81d305a639f44098765231a3c8c4d88ad306f62ac24d8c14908f5197632e85d11b46005424384d50e4212da483c38908f50a760a4829c8f7305249128015090e05ac3dc8fd689db4dac276465d86fa17ac00a84870c5e174432e89b10bbe241a4d8c015090e17ac317927126d64cdc16e883b26ce1b9416984db21fa4da2483c63f0b56136a32ec015090e19741be4327864e4cc23b2c7651415194e27085408ba300541be844d14ad0df62e8865306fa0a8c48346538ba2194c1bec37d0ba2251e3078ec687d312741f44023802a121c01185d90bbe1f5c31746538546194a483d337002a121c8df830705120a44109801d020a023c0b74653a66e) (ReplayFast.packedGroup 6 0x7dc6388c550b62507c0db941b18e613f463583a518620d5c2198fc0984717a40a894109677040c59d8abc983f17a414682d9284231b260ec3b10e8d2cee0ac8c428ed317a4146941d0b761da42f485eb051a0dd416c8fc0921317a416c8c228ed30b64636466b8092041a2eac38f077e14f438586f70701080e143828d0406030405c8c4120ba307a101c5e90aca242459d8c1d283a16c429982030472312c627908b1899080e2f58203067e312a101c5d5042a08b4a09855918f2317c63f836b04b231d43b48517238a19ac62b8c7720aa06a41014c1d967630e42f5828d042a30a460e8c3f188a30946a4878102a205646688c32987f08b474085eb21dd30de1568dfc985b01440834b3b967630a61468239183b17a489b4b3b851a242461f803d187218ac2f5859d167630ac6108371045a352474080650cd21c3c3c98c2d077e30a41c3845b08e230740b5817324aa334460d43bf871e0efa59dcc390bd20a3410a859d186e50741b883670a6616c46278c8f190213f41168c61136209648e28b3b191130de2f49137007a17ac6a480650f0219840a881590cda33448938c369a9317ac09791d9157930fe2f482d918852cee1878393167530e62f4828d05b2503c06f8c39187e04a46214c3fa81e037c0708c3f1a2a312401682871872174c2ec82c518d207ac62a81f7034a3522a07c02d0ba617642f48287051a0b64a07942318720b1463481eb11620abc62a5423a81e17a414682d9157a039c9c6cc3f18864e340a9887aa81f0a342f4940e92130a342f48908a84316ec638541b998e145c2de4c318bd229b255ec5e905b230c2484c5bb283510ae47a85e90bd62424210842b152524262f48909084a2af2a0fd211241a091aa0ec5e9051a506e16c8c70a8330b446384e818062007c7405417a116115463d5415867e3092845c04d2115504e2f5833e8ed3309463a91c50ed20e4463b54118bd6040ca07c2d9188604bc61849a1a0724ba449dc01106a124ae73f81f71d6d226649d894c90ef226443b492983860dba44cc8990332064c4944899934206444954877913222540ca8876a81317a42b0862f281218842ef93d5281e11fc9d584b6a81f502431085df27aa50369d584b4a8131584a04940b8996434aa04c56127aa12bc40c8450a36346c435c446788ce3e8291ac5652469348e1dc84c88cb7196c6914fb580ea01dc7da50f780ea01e487b53c986f64f2422f522f84ae40d228fc5df0bc6147a87ad0f50ab538ce71981291b71356e0938d5a9bdb48bc68e4cc9999237b40ab8d28a80f44942e24ccb82ae332aa02c07921f301dc87c540382aa0672a00c56521a54bee2f992fb24cd4d069a08207178d4d06019814d26814ffe105836f27fb091c9fdc0cd01194fe616d85e6a7ef180c2468640a7eb0cdc93353f1a7e23232626c36b18994ea69d48aa0a7e717a42f58454a7e30dac64353ef93162ad40e389cc8d8b1b141ce53ed8dc61c92484c5eb151123d609885e911ea24226d9c8b9087622d247ac5eb1b6623d29f5cfc9060d4fa62b48fec91d70ccc47550ada15a47da9f3c0cf0791405680a84f483bf093c0ef53e58cbe018a9f0c4b907954f7e0628e5ea11717ac8454a7d819e136a480c90114fa245a9edc60d0595118e1bd8462a7af158c2748558a79b17fc9e653d58b0a3f8a9e8c2db0aa206fa9e5c0e11bed4f1e0438248a78b09b427b511b8bd6446a507ca0f1e9d4efe8ca917ca1b3081c1714521803a43620ebc1d70a414ede2c6928ca7674f4427d4f3586623cd29d5c18905bd3a9e75381f903ee39d2753ce6703f63a9a0cfc4bd033d4e9e061824d01411b2698b81fb0d9120662f58818a70f1244969501981ae05d480c529189124a42808c04b21190f4e1e984e1066e13d41bd9010a55749a421d92fa9fb701442024fbd9f7a0f447ed522787aa489a6f8d2ab05c532f62b1820b05c20b742f180ed1bee15724d8c4e913611ab69c38df11979072635886ad03914e8e07080e508ed4e7e244840aa723160c8a1538d8c5605a29c3c159197932ee0ac81531975191e1d786469beb05dc06486809a6712447c7872927c218d2667c44d0c4132fe65f815702a6333a65fccbf02b237d2695cccd1935348e6568d2702aa34e268fcd2302aa34ca666cd1f02aa34aa65ecccd02a632f26f8c1571be14e160e38ac6a11f423c2d3537d9472071c4df48418a7a210298bc03b262d4dce01d8064a6d304cc0948dc2a2f304cc8bc536783e207b415d9000a6c700b407f535380560d0a9a2c0370101044e06e8112a66f28d407f5335890a447a999c18b265f037c08e5325826605cc8a0532382ea04a48a04d8386da360a990c45b029d1b26364827ea04709448114d8982ee362298bc1fb00c54c5606883c8a627104c2245309806e019297ec0a707914bd60758122a5c3429496ad1bf05a94b460c581208d77327c64c86bb193942a60ba90a9022125a62b18a3a92ab25a4445819912a93cee45f88bb092a232a5a2c1b704ce07aa4abc00d002642123bac56f1e7609ec3ba4951892a220e4a88199032a220a4a8c8cd03262542447c88f168a23540c98956911f223c4b58191122d223e0cc8195111d4b361d883a509814b261d885808ae7159412144998ae6126431a52c181be047a642c26b03e1196632c8c84877f0e7c1df46398856)) (q (ReplayFast.packedGroup 6 0x4546498c970182061c64a806f031632bc65880ab193605c405381f905fa19cc0d084b9079a02ac64d825b02e216742d782831966307436346738af604546498c970182061c64a806f031632bc0558c9b04b605c435186a90e8e1ad41d684fd0d7a329a2bdccb1186a32cc2d792fc822b02bc0558c9b055e096c6588171014e02cc60d857b0d3e045464a8c97031203043b68caf2036327c2088c991c4616ec3398cac8af702ac64d82af04b632c40b880b30d26144c36c9013187a07dc0fc8c99193e388c2dd9083045a0bdc64b8c9d05ea030403881a917d218c42bd84fd1f4a32ca61ec0ab19360abc658817101661fa461e900f0186326464e8c9f045a388a3cbd10d19491ade94780ab193605c4816806f192a061c35b8ca28d7b0ea48d18ca8857b030c98b40ab815602cc8778ca08233145c0f640ab992e324c05580c102520464659938d035e06dc64c8c9d0076018c33386cb1946337c8784119825230cc08c803b2432326208cc12901561e5c06081710232018c004920e823330d405581710182503c81640ab8156046464980b3186a32cc65092e90572354a08cc0ab015f04a464b40ab816602ac90181f1193231c49178c92815732c40b880a7016613f428885170a2a32cc65383af245e324c0c3818b194632546578c9704be18cc03780c11cc619e433f8ca50d7a1ce42bf859d015607ac5a281a3193a382c10a8277052e327a055c0af0156306c0f48c71057a04646378c98a45f48bc64b540f84be328a9c6c0b31a4207b2974cc9903f643c665890f1193d30d661a928f995a04cc64b4c35992e02cc0948c93194230d48778c9a986b30cc65881291926328430f80c102e2328c12f8187192a01bc05087370cfe1ce40c58caf0c664a3c9648539195e32540b8845708aa12e461a84a308ba0e2c65452c5890a102a947c4fd09fe0d7c6535283994e13f41af50ef857243ba619c3af075630cc6534357882e0d5a3cbc2ad168a327412c8071016607ac0d78c9903e21e5c65883af0a2e329a917ccb10182328c0b880b3183648bc1568d5303d62d140f88c99003a00c40dd81b9193a13f428b85150a22179c6538cb3075e31fc7318663194a4dcc1b68cad07e60d02917ccb10182328c60d9219193207ec64f8ca121e232cc9178ca70a2e4922878c0a7016616c428890ff0b2e4844878522f82e2097c1d7922f082e32bc0c48c9523aa01bc81a522fa5d240ec038800d801a32741ac84fd2421486665880c1016606bc9479203194e13f42888cb3075e398c8e98ca4a40b4c5c64c51d1968a01c464e5137845a0a5a893c2ad03d544661288c9f01a2428233ec3a104c60dac8939119006a00ec33e8c98a24f197c371835309fa48449b781eca2330dac06283a10dea37a464a806f213213f4288835319664114651825f02fa1b9a877c1eb005a047a84cc263241a07c46388c98a0bb0e7c1878380a0ab002408846db89fa1b6c6558267193a01c41318c9f04d632cc12580a9240a1d1c39c86a320aa15fc2ce83c8a0ab02cc3188633195e12d425c84cf192e32b417e812b03411b6e1338c9d00e2098c64f826b1966092c05980cb074a167c34086790db61a6c2be857f0a7a18c43198ca9195e12dc22d8471192a475409f504f83020abc7e086e7209a1acc00781e29f83002400592c49f4f092c1318c9b194606a41578e8183c61a4494149718482085c0fd89709b1f19fc36c82ad22892cae0748b2a9b0b04a43b34d49882e1d9a690c5111961331e1d18fa6991f0dac1b68cab099e32b2644c17704a21d1a63fc07104ae1b9a63bcc39234531ce88c835a98e307dc65082b9193531be18d91d098db015c60d931700c6326401a81af007a00cc18d8ca498d7328415c8c9298c3085c64e421984320f023b3c12319251bd6062806688d709a42a98cd707120e2c018846b2012084a24bcc4d193606bc06586f50e121d9c8228739075e0dac1e0821909fa484464e92051946060464981ef0572328210cc36b075e1dac84c8357043232a424b8547195d315e0bb8ca2989b032c12e81f9188b0dac3234c43996216bc1e44c41830a05f46578471192930fe8618ca69873143c6584c33a18632a235bcc9323c61ada2a3c3a10a8e1d9c8228353061a30cc652454784a6167c06583a10afa15fc29c863118720d4c822870d078212e42d4854698730c2c1c44c339f4211c42a3cc9502fa328a10cc30d194a003418582530b3e032c1d086810cfe425436d86c3043215f427e84ff19363a4464c91cd0627484464e421986220c34189801301960e841cd86ff0eb6151c10c810e9863030464b4c2982e20482612c2391669308e28692189843021c0b74c1f86ce0dac7a74b1f963e3614223844111ed2f1621f844517891ab63568d20967738ec0968d8e961b3e245864abd825a04c40998d0c925b313c625839518412426060904e8f03227c49680f5138d050e24181428ed30f549e4442b998e1474143c03106c1005e2f4828d05b2005a101c071245d005e2158203187218ac2f58287051a4ec46218abd025e4e349f984db09aa005c85a442b840630e42f485eb051a4ec455e842b08b231ba101c28d12121da4101828d042a1e040a885e90bd60b6459d4203983e03141d987690aca080c0e18247007617a42f5828d042a0b644848c23010219bc822866300ce) (q (ReplayFast.packedGroup 6 0x75464f80ef1936348437386b303c232cc1348c9d03f2403a0f0d0eb194e348427f81f903c107560778c9b21d6329c690826504c232cc64e84ff00e207545f440ef85ea3a0464980ef04c6327c0618ca303021b6a17ac00d195e03bc1338c9d04d632cc0388d2104c6327c0618e811926328c0c086810dfa0cac3a386a30cfe1b6406a802d0156325c17e9099030212c425b84b90c62068408682f4865703c464a90eb194e116c238878b195103be0788c9501de00bc00d8021004e00b460d81eb03da2d542858cb0830711c41c3400d994643ac65380d51d02324c28d90d10d2a1bb4347832b1936060c20b8d210b02413463f800c8b03030c64f826320a9146e1958c9b21de327c06182ad1d02324c0c1802d03de1b6c0f5432b9d02324c28d8581193e43ac653832b196613fc3488e811926060c20b8d2101aa41547e0904c8d2343ac6538e81192603541308c9d19460abc34890d08657160464f8e811926060c8758ca7082e348406a826520aa0cac3eac0f1192a00bc3ea47e589fe07e409f458181863a04649818321d6329c20b80f1192a348401781f9027e13fc65985810fab01c40398c9d1952154c0a6838c8b033a046498d21030643ac653841701aa0cae28d904c827f454c4ab835881e3328c078832b193d03c609f8cb301e2326c7408c9302f601bc8758ca71a42035401080270156099482a80b501a2325c65581290742146c81a432b81e2326c7408c930eda325a09fc0f119363a04649813f193e030c2c0413f8fca43ac65380f1193613fc7408c9302f603540558261193a328c0d48fa7055e31c42098dfd065632bc65686b1018a1a6c65587d5027d1f9601080270156411c7408c9301e2326c2c0c32b0a370abc651432ba1d6329c1d78e81192605ec690806f0d021bb433f901301e2326c27f80d5206a05fe81981e3002601841a940f1805a05fc07880c30656327a078c13702fe03c4016851b04c6328c64f90950b01146e0bf851a83e7133c25840f1a1d6329c7408c930042009c01680ab075e0eb41d08cb3195e32ac13590b303e602d415380f107c20c4c5b7417f986213f4658850b0a2205fc8758ca719660ebc74081371c5e324c0bd806f1a420354017801b0042009c0168c1b209a104c6569123193e41641538b55058a3e1c3f2512389fa328c65885111966142c0bf90eb194e0ebc2c0c06f1f9a325a0bfd0eb194e32cc1d78e81192605ec0378d2101aa00bc05582ad21de327c0618b450cf219fc64e869b0e7204fc22d91e1071a32a429e817f0b02448c65751279d02324c01380ab01a2328c85082af193543c687880668f8b07e43e290f1800a0772348c69117d143be131802d224d42668269095855a07ba82ac021004e02ac823c0b701693a0607380e905bd3486a078cb3187a348461e824b0a3700b40f645198a32146a711c0ab023937d608e8c92998f05e46634c7184ba105c27f8e80986f0e941d783ab1956329c654807b0ef50c4e3188c9702ea0ab405b80a3193e09ac055812901a6328c88c82fd05ea32c436a85110cc6480c9024011830203140948c7119d6197c33186e30d1604440048011186e32cc2158ca707421dac63f84fd062533ae0628c1b1cbe329418d806506d6329c66fccb10a2e0d82638c181018a000400380030076044464c86950d1e483437684fd0ed6329c28e8cb3186f0e9412f86e6986b3274038865f0e8e30a66508c1d994606046498c29056e0b723e2c1f922d519f618683a1018a398c1a981290dda324c33e8de91936325412e8ca300de37d23cbc0c102660192326c64d0d6f0614651464d86d603141d7825900e202843a386810a26197c37686b70c9a13fc64d920d1a6a3264156803b00ce4264649841712764342326c07104b20ebc35b80c50cfe404c34086ed06d602ac32683571926426464d8c3702411ade06286810dda0dac05584fd0c9a0d5c649811d024231c468a8c988ce70d8c823417184b601546498181055e1f1464b82f702520bd436a86d70d1e41540504115a0262fa2055c0ab022a32ac3398ca706e21e5a055c115195602ac1cf8ca90ce630fa055cc97022a32ac06280ab193605c40378001001232540c38c93194604a4675912882e332c40558c9b0d7a05c233bc70f077905c63398ca7183a32cc2878f9f194a045465580c50d6e02ac64d81710dce19dc33181f91cbe327c650928f0b620b2260ec115195603143398ca70156326c0b88c3504ba1b9c3318e5f00ca329401a90968d6f13f43398ca7022a32ac0b88cdf06c2468c18a8ca9194a01cc8f486b7212a167460e4cdf815630f664d86bd84b6328a35bd28f022a32ac0558c9b02e200f472f86b70cbe076c345874700de002464a8111030e324a339c0ab193619cc6498ca304b605c40c38c9500de04546558c970192062c657836b198e167435e8c1d99421f8465846bd822a32ac3398c93192e062c65784bd195a1364947836911b919ce08a8cab074202ac64d8171192e03243398417195e06246518c9523aa096c157806f025240d2339c1151956325c2bdc3a101921dda141c5bb25f904566518cb10156326c0b880a70166096c08a8c93030e062c64a8caf192e01bc060857b0506327c2dd86730d7a1a8c9f081a08d7b05c48fd874719520ec41d68cb3194e1a7e18e87ac8ce70bdc84142838af6) (ReplayFast.packedGroup 6 0x16d42ad87e680b7001c6558059016232cc35b825306220e9c03980c3001a02ac373904500b61e0c0f0835880b7094c061914f0cbe003405584fd2406326498b8c97027e3612003ccb100b202ac60d805b194e0e8407884fd0a2214542858cb304a6167c08c800703f6326465084971aa60ae42bf857d19460ad464985390c66179c0c08caf0ca232a42369092800f030c1018035000e00ec3b58c990dd606bc36581cf042a0a0208cc59f07420dac061865f0cd21b8c387821881e302ac93a405b8a2e016a02ccc9f196203c402c8c9b04c6145c0bf405982e232ac64f80f100b202ac08c83a5073e32cc65482652079046664f81190592327412a81711956031419580710dce1acc5f482ad001a02ac12e8ca2865730a4164cc9f01e2016405590a482e3327c7168cb081e332c48f88ca7023202ac6558171195203c464e8079214a428464d80551926009c35e865081e307fc0b88ca9194e32ac1b58cb101560b2464d833b01e242842af884119650b260ff811904aa30a4328417199560b240b84289855a0976157876682e302ac03d90a11936329c1d080c5023209746598265016a01546498289193a46ac318817119450a261d080c503fe32846518c1d055e31fc3598be884bb0e841b580c502320034055825d051207dc64c8c97194605dc1898c9d186a31fc82286b306a637f400382ad1b0a0192189c261226d0b26055807b2142326c6558ca7196216c4659825d051207dc64c82c9051a35947e942c9996216c46598cab0b6e306c317825d051207dc64c82c9193a1934657836b023232c42338ca50cfa325a164c26125790a260628c44850f045464b420386d61bd208cccb1059232c414382891966080c64d84ff194e016405590a502310bd66c28c96823303146588287051232cc1018c9b09fe329c27e91a31952327408c82bf87560dc418790e10ba90a262d889f4850f080c64d84fd19620afc2d88289196613fc65380ab050d0b267168caa857f13f42988cb0850f016405a802b06c1080e27e80ab04c649d20f0cc6b1a9107661d08363218d05fe02d8cb082333e7c652405b850e0462008cca102fe327c131825700e204fc62b80c1055a015c05582b90022324c655805b2076080c8ea8077216a1dec314405b81a2098c0558c372142016c659417f84ae07fc038813f18ae03041568057001a09b40bf81fb196232646c781af03c20b2403281d9194a014c15f42c980ae003401a803d194a0afe5e9925719520e9c65341e18cbe1b4c8a241d986ce07568558ca682ff327c65190f9027e315c15680c3001a0a8c8a286d50db2198c81f8c6d057e324a09fc12918d5045e69a8c9701a232ac08acca100230ab415c82bb056a324c0088ca281df32b41b68d0319460ae464991e3082606044d040b1996216bc650813f01621f8465640b19962143c65384fd188602c464f85af1942045c64d81f9049e325c061813301de01a435a8cfb0cce1aa404e86cb022a0bf4651413f988602c464f8cb10b5e328408b8c9b03f2325c09f82c9195a04cc44b413f81de14d430f8cac822f02a428881f10b360ae41898c92822b09fc174819a804305dc01040f184d6144493a40ef86e60db46528ca701ab0c543d640b1996216bc98a40a5801a388a04cc17923f5008617e81a08027325c09480130042327c2d98ca30132027c02b8c9b0162029460d82af2036326414b823b1f460f2a009c05b0156004c04ac2652165016e015807b195232c41d387ad194d008602b80208027325c64f805b0252026404e80ab016a004c64d8ca305fa0254156831301aa12e4267915721520684656859b00061a9c28e85110cc6329c6c1879681ab02ac25a409599460bf402d81290132027c6a98cb1193214443648f8318c1016e13580219936004e3b68ca2801b00bc8758ca701e2325400683ad074e0454657400d81e232547408c931a420354010800d195e004c02d809519661f540778cab216a325c64f81290f7d03be0778c96822b060c65440ef80b6415400990eb194e3a043bb8c92812b0034657805b20aa004c0788c9521d6329c7408c930042025464f90b519561ddc64b4095a1d6329c0778c9b09fe016c82a80131d02324c69081f9004e04fa02dc01301de326c8758ca71d02324c690809502fe016c6594095802603bc64d90eb194e3a0464980d5012a03140618cab193e449c1328261022e32cc64e869309fe04520bfc01301de326c7408c931a4203541348ca3193a060415790ae80b713fc8278ca2802703bc64d800d195e43ac6538e81192602ac2098cad0026031406190551956327c267912704ca09842588cb3193a13fc5f492e70655004e7408c930026009e0c08ca28027328c8758ca71d02324c0778c9b1a420354157801319661f543738679206a198c3598027069a0d3c87880ef193603540ec805b0c91009e7408c931a42035481a86e70d6641140778c9b21d605fc653401383aa03bc64d800d195e03c464a90eb194e348401084ff004e1b9c81990450d6607e40f18c9f002642d41a9836b1955009e8758ca701de326c27f8569001a32bc0788c95005e008401380ab00e201cc4058c9d195211c41c680b516de155487441d581de326c0068caf01e232548758ca7005e02ac0ea807100e63274654826908e20e3465984b70aaa13fc874880a83ab)))) (q (q (ReplayFast.packedGroup 6 0x23a424781931df9016e12782190902121420f805b00fe2acc12e848f00c226ea12ec3d5244e1cb4395871f0e7e3fdc60583b50326131a03fc41f121e240448f83d5244e457c7fb405b849e08641fe8481090a01fc48b83b5121e240448c833300b501fe20f845704ba2b4c603833304ce0e5c1cd83b3076e01f403f8c11144614ac088838b111e391a133c4e10e061d34930425d876a064c12e8061137109761bd848f0e7a3e02127c2190902121420f8c0d17722ffc5c6892117da0ed40c9848f07aa131c39f87410e561c7c8358fcf026e4a6c588421992da2574240896706f612144b5841f12b24d844b141e7892246ea0f0c1dd03c236d455789b5154d07869d48a9883bb232c5208abf154a4c3455941d595aa304a0a1c4a90285073e0e781fb03ee38720e7ce1503f2384a0dcc5f91b561c7472287a3024a1ef20d7c5630416091a0bfc3b90b4105c676981f71d3904fe2c2863e82334a6c8df80e724220b2a08bc2a3058904562c1915c8223159414685c481e30cdc27a40ef8dca4f6a058c02f003e03fa057ca9101ea2522005c00b19de336c10b8ce481572f3c24a8bf2814b0624258409f8c0e019e6f482c480bb15941e4405b86f64de49134059a6d22cea02bc3d5054101565a28522804f10948fa40138ac64f5c12185691e3d0046a06917a801f158c105855c801b040c963400b80163b5c10f8e748017089410d8e6a801309942d98298800f03248874005809a2f4a001c003187a325c001809f000a028c0558ca304a2446464f8cab022a002a001c003001a001406980071952002461f4007814a324c1d583a9000d00360018009194e001405480ab01a230dc6558cb3073e31dc6544009814a324c1d083af075a32ac003ccb3002632ba001c0a51926001405b8ca30302002464f80d11956325c094800719360abc80d80031931001e0048c9f000e328c005d00b193200ec0028117014a324c64b812901a232ac0c080b720b22d1465881b9193a145463f866319d50026003800903f607e402a8c99035e326a004c005016e02946498ca30302002437386b30e8e197c003800b194a003464d82af0fd240cc3e2800f09fa01741018010801b001c006803b193206bc00280a903d5003600380a51926328c0c08005016e002400680ab05ea40b2005c03d004d00260038ca3014a324c00280a900e200040058c9d001232640d88055004e197c81480571aa6326a02bc2af03b9015600280a903f207ac64d4027800a02dc00680ab05ea018a004c007014a324c65181fb0012326c15787da80134744003cca3000e326c004806f192a01cc6548071193a306c65892111942142c30682b50bce11cc1914009855a0024007c005016e32ac0688c971f9a327a004c00507660a1c0694007855a02946498ca30302001405b80070fd2406c0fc8c99193e0344655800380121d1c37390350cbe1acc001800f1cbe01940f18ca506d613f4008cf9f194d002600280d11956029464980b700e2002464e81111876144c65286651cbd001e05280af192500160088055195201cc0028007194500160029282800f009c02c80071936093c0fc80c3001a02ac144903280ab001461f4027986632cc0028ca718720d7a002c0050023315c64b4005801a02ac08e8011195600140588cb2800b001402c80071936324c0088cab049e07e406180ab0c8e0ebc3f2836d082e32b465784cf079a400c25a4005992601640038c9b049e07e40618027196613fc1d787e5101642148198747000a04349f24027802202c4655401180b2001c64d824f03f2030c0558c4d06d60e846598011193a01e413480b500aa324c01387a70e8e1b9c33d90d70cbe1acc0028069021a0772008cca3000e326c0d480710742016412781f90186003405580110dce1acc14481dc8023003405581811be9001e02c80c3000e092c1358267196632746518071002232ac1d2859f00b6329c1b58057193206bc24b806709fa15fc2be86330a7a32bc65491d30a8e19cc652406780b2030c003824b04d632cc1338c9d002232ac02d8ca706d6015c64c8cb1074a01c465080ef0c3e14ca02dc0111956001c1338c9d04d632cc02c80c31962495c28b8ca523460afc6544057807607ec10b81a72136019a008ccb103aa001c1338c9d00e2328c1358cb30496016406183af0022015c654931f062e3e8429c83431882014c33f8c990d86473202bc00704ce32741358cb30a7a00446518059018609b402d80570d760bf464b405b83f6326402bc1af23a50046652836700ae001c1338c9d00b209b40088d0312e23262008c00704ce32746518011192d015e003826b19660ebc1338c9d00e2328c1258059018613f428581e700b632a40788ca5007a0c341b38057229103c61e489b1263d016e6598c9d00e209b41bc853d0622157c02b89ad06ce32948e98c990482085c4bc405789fa0ebc061800d015607ec64c91d3194a0d9c1a99045023a1b9c0c08c92800f015c02c80c30156306c0038cab207a32a403980f1194e016c1d3831103f632c40588c99194232cc9018d5305720ad415d825309fa142c6518c930bce0604373904506a61e0c1b68367195e32b46528c8f0c3e4ad2078c057015602d40158cde80b7001c655805701560de402d8caf244a02d464e80b1196614f407883cd191e1f7a078c0b11962) (ReplayFast.packedGroup 6 0x4aec2a682e09887179441e4b659fc6152c17048fd96ca23f45c0479f9e2a1e7c8328032987711fc2c2856122e630ea620cd931e9615346bb4be38c062f8a61fcf15217930f62c6915c9877129c31e4c39a5ae1dc261bc337162d30d605285569867164431f4c3189de0e1a614c5612315307e32085d30bba0a1c321919f244611fc2358474983b3c546bb917b040e1e7a60dc58d24d9304e2988f549823069c040905f1c1506ae0d5861096572cac08e4c0d9e323acc27f8f3098033a640fb8ece8697076c1a54bffa34e005238cc43f01ea1c625fec5f5211d2fce136908e97db11fc8d34be989024642584cb091aad073e09981ce979f07dc6d34bc19c3607dc7144bbd88b60e1a5c9c08f02cd2dfe8b88dc296f30f5420e4b698802292a5afc21105c505b6028816c9677158c8c39188962346844e74af987b23e2a159c2b3226a3d92292c5e30bbe179429293ad0a3d2b4e1bc8f80868f48441a34ab19cda187c7394aa7891210322b5c56b0a8315042d04a298c1604fc00a496b945237b20abc96b02ae055469b496b8006054c66a496592ca257c24e896a95330cac545833114f128a6664815902a632e24d0d34f13422a9a10bc21719b1288e03680731985284e2368322935b12f44d64943945209d45a74901890a10323cfc3e107be00ca367cf310b3e3b9a31bc63f096d0e961d2859f0781161e1fd8fac81b746fc06d863e816b3cdc10593010b0e3cdc1058fed0f4e163405a45879e6e24d41058f43125224cc17585fb12863fb42b486370f3e1b3c16e829f0b0e04544a28a13124d161e79b89431fda161c7a389010b35161e2c78587016b02d47a349439ff63cda494d07f1e6d1f4602581d0816b3cdc105859d260202d23e6d2b10ee709b449440b5926a3cdc0078fed0ad2251410585631e8e1f443e689431532168c3b887730e961e248dc81c306de06bc5fe80cd016a0b743b182e1219a052c5114a999e6e003c3e6826d13760dbc02581c3256243348b48a99070a4cc2480c9351e6e45742c68f430ad22ac4151893322621e8432b89351202168a558d1691e6d2a6679b91691fda15a4007820b14460b82534c387001d288e173893f055604dc6fb8ec51e8636d449e4a0d878617024fac401020506063dc8dcf00c505f62b184f1041215620bdc17d02f605d40c08df282fb27d40b9817d1b2127d66c48d869377082c85d49b980f235ba4dac06f208126b61cf80c90132427a4d0cabf093a2a624bcd303180d15061c7854092e33e247c8913092db41ec16540af815e231a031c039018204bc031496380e209343734719866e1c64078495d81623732377c4231f7e1bbc1bb495989be49824abc60b17c5252e639852892430ee42d3491980324d4a487c1f919c1242603a82409133226454a490184f6249a47bc02f003e041a471c6a70d1e044a46dc0b924352316464894b01ea2a4a042c0bb0109210669d81271b31209e21f8b9284b72ad44a18195149d095e12d82571d3d1fa62ef863e88370f5420d92268fcf2b54600477582e61dd2281c5f70a05016e244805a82330a9c08c435382e60d4a140c03d05010d5e1d683568fcb17e46d547e182ea24223efc071274d1f6e1d388268fab0e3c82e47c5845e4d0a004c0d100111efe05c93088ae70a342b947bd881e48f23dcc15323c91e9e2b091828f3b15945e0479b890245d23c5c56127211e0e067914c8dbf06c436f43e98bf20fa20e9c55f03a51dee18a831f08151dde0e681d1036248c2052c47101491dd605d94028edb03fc08180511fad044e0bd81128ecf0ea41c784bd0fba2be43ca475784364d123a0c04d062e0d0a095c12b1d15072e0e5836d183d1cf67668f1689a7121422684d28e4703f407d84ea8e3b0cdc21b93be8e0711147e18ffc8deb1104982873f0e821d2c3c4911524c11bce26382488ddb40dc30b46eb8de63dfa36dca0d0b4d1b5624191588da7159488d46c98c020d3426f81db0a0911be2f285dd0c8211bc16f46c38b124a3235ec565051a131c5e046bb9cb6187c71c46b78ade1e7483740eb889a047406f80eb19691ad697a811b080d1ace6f4929a8d2f121c26d4695821a109c68b469380a21a4605883428d0b03d47ff467d890e135233dc6270ce72ac4310464d88761e6a324c4df2799191e21988e28c531a5c39145ad8b5a29a22eac33723ea43ec27a45ad888e23122c0c43b1e6915f65358a67148628b428ec51d1301072672081291b9101060fa81a5044a01040e4450389ce15dc28144618ada118493342698aba155c134859a8abf157c21787b88abf157c219843f16bd157e46c842511b510a62148b6916c223dc2188bbc8aab2d1416e41c1842207022a3c58d1fc50d1602884010689027e16682a3013e4a6a29ece1f025236a229ac44d0c4d148e26f80f08a3b0bac3ba451b8ee61d5c9e644c7839a07442b29078892f42f48724473829212da1e5c17503390d8e2d6862e86a704bc92a434f8a2232121a2d11706890cee03e821b18310cae53282f594b60b2619b8a5c858b251454680f511850afe9c0904924cd0aee2b693d8854316149464289875a12ec207835127da1122143c6090c810a061b991c320a21e5a133c0d90d0909761d491da849f029c2dd83ca843303840a7407f80924a6202dcaa515061214240824f0432016c5bc837b16fe)) (q (ReplayFast.packedGroup 6 0x21448d68af325450496092901895e7299c56ed15d0fed276e1938a6e853b2bc41938af30bde2b7417289db15da0a7485c4aed8ad215bc2b68aed22ba2bba61ac56d191d2ffe30990570bea2bca2c7c58f0ba12f8e64f914292bb25741c4494f85464eaa360c2a30aca1b4c16e82df1032484486a82ca894f182c93184a7251919662c28561027e1b042ef85db186a0b7a253d3d1237d0c9e25383270cb2253c5f187031ac92f8e99f85eb090a3324255864306c60c1a4a7c32722da129a381c6d30e051da680185328e0717ac2448bfe894f290c17384a68a7716142de44a7894e196419386d326ad129e651894e864f29ac45a853b064e36247f185690c0619042468a5f14c610b47fe87430cae4d942d043278cb2129c29d8485089a0c9c5f1933f1d8a12ac26d830701a232bc6598d6b1e4514ee6c488b514ca29b46ab853b0c120a1c61e863f091a1fdc2b4870309c2298c60f8a5f14c21da452d453b894e0c9c2968d8f0c16498c151853b197a362a6c7c98114ce28b416a83031a6a492a6c5c5970c7d362619389369b0f1d243ad93d89adf18b41244ca1a7461db2253ca4319460c9e32c85eb0912129c317933f064e0c1c6b78fe3182630fc1328547194200526b7c659094e0c9c1838305267e12242f5862f195235bc6c380fd238205ac0a090c91aed361e244840d16cb05bc02691c0864f129c32c84890bd618bc1938fe3089a0c1c61f82650ace0a5c5b280a702924d7261fc307267e361c0b58c338282336a06dc60b01b50c9e253933f0cb212242f5862f1b12159c619830502de03ec07e840107ea30fc864933f0c7e179c2c6854906be0c9a619cc33060d36262538659091217ac3178305060e08c496a4d87847a0c1a6c2cf7d0ba1354e8bc8e19025a362a6a8c1c714c933de7258e591cad33d667b8cf507220e3c6784cf59e160e5467a4cf799ee3c841c98f0c9a7712ac3204b8185aa0c22253c4a7148513161518ab91b464d72253ca6b1702129c2628a5a99534be490f44c594c622d40cc84c513012e062538659089a3eac88d8d3b1702159c65482ce9703123432c8be32236158c5328a5b14be29843fb83d509c24f242b48fe2894f290c25392a296d722d42198a5e96a72e0446f843316d5129e52184a714d515ae2198b52894f196453284a714da22d453184450332185c3c787451a46296a253c4890bd618bc2b18a6d116a297c52d87f70be63e3427091eb0f0e1e34395875d0cae15ac5338287091a129c9138a609a77113424484d4958701341a1494b9bd205a2390c5e10bca252a32cca5d0cb24cfc69d8fe31d8a2b0c6a98603027e1c8418282cd200632140818981085224dc45a8a2d14ce03d40ed8d510c3e353a6a9c4ab19911c8699f8cc922da1c82561ca5d1a762b0c5328a6314d610a464c8a5a9587196469d8ec51fc6180c2f4933f183e12ac5618f230ba20c1c66d8d531f8a16345b2940b18252b0e32c8d3b1d8a12ac60f933f060a0b347f186030bd228ec76e830719de174465080cd0c3e44e490e9117138603841ad83e3037e0a7c2928a651302297c53381c707a22b0a69dc6591a76400c18282d512db182c15191bf24c60464908896c9b07307c305929b24c60464255814e9aef12c43204d3b83a634ea6b7c4871942136c05483c89acb24dc6abc2e91385354e2a8814f055606fa6a4c455192134ee29b833f08aa0cac7ac4c338f8a033416e82970bbe30ca650c67d0d2e12ac6574c1f894e307a32cca5d0cb2290a3bcc0151e6d19666518ca10bd21de432c8d3b255e158436a4d3b8cb21de46508a652546239c52d8a6118da1fda690c10d1ba132863bc808b194126e678a89b88e473c5439144979e2a125a275cf1509d533ee78a903c800b3c540024c6f9e2a31ba04acf15012933be78a93ea99d73c549a04b559e2a2d52672cf1525c1337e78a9290978f3c545e34cdb9e2a3f2266ccf1522dd0c9e78a832699ab3c5499c4bd39e2a2f4a54bcf15152d1df678a877c854b3c541524cc99e2a3f52661cf15266132e678a931090ab3c5442a4cb39e2a4292658cf15214532be78a90b2995b3c547e940339e2a00ca655cf151f0d3286536877914ca298c2e48a5a93f7082c3d348e78b0a3fb410585e30bb6440417180a50c791de652186590ef2239c65147558eaa4f32473c5e9114e239c470841f24e1239e2f4841505ca27ea3bcc779148523862438415234e008a3bccca30cb2299424392390ef2328447388d720ce2382650ca6514da10fc53385f1192e296a3bccf15090e182493789a70956455c65044c5877209ec2d387790e8a4fdc262465994ba290c32c8ca2994b03d445a465994d619646528a6514b632ac76c8a62995732645314ca5994a1962620c4a7188132a68df854b1fc5329e19b88d6994b299452d92a312d21fdc636832f14c1328e17389369943115426d465994be29940e98a5b14da19648fa4c9fa18614a264ece510b412b0e26f85fd1585326e97e926499330cdc8ca873f0ee221849d2817e8b930cdc38e85c70b9248ec27a4c97a5ae45f264ac43f18d5324e1bc878a991f195c9e285a28f4f440461887a698ef0dec9294c718ac216142ab85db027d2d8e5b18b6098db0cdc1bd83d3274a494a635d2d7212131863048dd298af3d747a6845d1c1131361059301001d31162f58149243e) (q (ReplayFast.packedGroup 6 0xdc0014b8797122e1a728c0c10341391620f837306da44cc0fd8e848e7b1cf476692da9c173ca41b58f1c9b7f4b443204b918ea61c425c3cb8717212eee1da8bba9b674e3c2d34b8da54a4e2a35bc4950d6d2e1619a93b91ea12cb65c28b8c8ddf0edc377451b8a3605fa377c331069a1bba482c447085e2412169c3d905a60c5c23d44eba39e13ac5aa4b2396460cdc59643ed8e961c4c27a85cb07d933fe1dc817f1a4621842d392cd04a605e48124425884a325a61bc43b192d28ae2738577279927ae1998c3684b343dc65893c70ba108068b0865322aa096410049078ada4912476c4e120290b4e1ec8906850f1fdc14382d311610a1e14382d3088e28b2169c8ed05a6202445948ed850e111c5b547fb91da10bc46b42d38ff60b4c4d147fb850e111c77c82d3850e183c16987fb13d636ca21bc8b9086e22fa4f5c5f513d6230430987870e56107c8f58329154e04247eb92c111760f6c45e838d116e489c1bd84111b7d27ae99d88be8ff70a1c4f5843f0ff527ae14384890bd6111c70542878fee27ac1438a19a6be28aa4f5c9eb14320a1c72c4a19850e286430b87871c8a069a50cc2870da628e430b878714624b5c51749eb850e28aa439c19313d92026172889e8ecb09d450c475987762972195c27713d50a1e14389a3050e0cac3b285f50c2220243c686570eb2183c16b877d04f64f3c17385a3128a21cc49e856924da04349688acb8a6e371a404c80912fd1d96143832b1e8d0a1e14388c106561d9414384870c1e0b5c29b8e471b8e043454d42878bea18443c3874b06560a1c67f88b6850f2b2c2fa86110f1a1d6419587650f0e1d2c72893cf0f0a1c6c0d3865d050e29ea728c5f50c221e1c3a58d9394fe33fe32e81a6959717d430887870e9639aa4d1cb7911651d9619587651596069c03089a31597224c46388bf19fe0ee445b49a38bea18443c787451316264c0cc8d2313051d9619587651166202603081a68ecb17d430887870e961d944d1477d85ce249a20ecd3503e23214565432b86563bc41958e5f1cea4a7c54585f50c221e1438d8a9b0aca202446083d1021a107424680251b262aa41f4938b15922ad445385d90ba62ae43be432b9cbe0cac2fa86111ca21e1a73ac6d3065d39ae4c1865d13012de6173887a865717d473586110f0e1d2c9338b79065539ae36980229cbf17d430887870e96293c3b2c765148927064bf81c71381396617389329caf0eec5014e518e96328c32e927296cf0c9c5b34e47a3964b040b44b938242472c96080a71725358e32392c11ac539163a58a390cba28ba6e4c31f08090cee05c833a983b490c60e45c9886e17221d2c0cb07491ade2fb86b68eaf02e43ab419f8192067a2c3c3fb1b910c6618c858696db00bc5b64b83864e2e0a511c06f144539060598f228677010c884426784da0cea098c13104cd32260638c88800f05e40034e3b8ac64ffa711c42f25f5067e0bc819e99d74cfc6754bc7a67e2f1a5bcc65d255629c2197c02327810a1e9ac8e2314e60cbc143810d14ea12345bc4e2f85ce3b2c4a04873926a2524439894c9c5347bc3fb4e2394fe291451788731505233622388cc8e4317743904e1d86662e52709cf3f06ce3ce26f7cf4f1de6167c7ad48eb866a23aa6b9c5e706360fec7b348cd885e2332508c487142244e2695c569213921ce2b6897090e321cc8b08870996b047c96083dd1969332e51b843714612fc6070876c979b2f345f8447d871211f2292c5d90a4932ee6b984b097af34ac65d8ccb1bdd2c062f88b00815702ac2488bd6978b249c174896e91f32f1447c4b018be617d45804245848a090a705d009034d38261bd8a6096df2dbc26b4dfd890a159488f4df593aa0ba44a44df3816612c26f6cde92571374e025804f02dd162e2c5928c9b9f0a8c8e44dcd94fe1fdc1bd8aae9b9303945254dc18166029c14b4db581520f32109c21304c23bda163cde9058d36ae4aa8191032a244a122cec30489358e6b1812f1c75098e13193669b4f182c8df86e515e524463058d3a91f3244421b88f897e325e45f84d99814e12ca6c8c0a70969363e026816e9b13033c5ac40efa53646fc86a80ee9ad717ac2f34d698bd60f642f34d578ac2160c2de4c9f896a062423d4c8f89121784391840698d737a416f4bff82523702033c2a300cd1f4612187d104892fce7ed840696e317bc2488fc696c7111c5b84b51836246fa033c06705bd2bce151929b1bd20b2a2c9c5930ba10b1e06f865a853b037c16341a7834e29944ed829d14d62bcc6b280150046107c3b94af3864e276c5ff87850e36069c532829d15e635942f78a2d14b62d4453182f187720bc25a8c773083e22d452f83e9188a29824fbc4911ace27da579cd6516a22c7c5794b518ee6107c579ca5b18d62972367c6cf1e49206e5b18b508ee7121c2f784db07660bc65f98306834f29ac3b9829d05ee276c532832717fe1e3432b881b0f0a3e3c3c3875d0e9608543fb85ef0ada2cdc91582bb235a168c2d083a3034e0bc47ee4773864e2ffc3c68657053a2bcc4ed8a65064e2ffc3b98a6695e74574578c56915db35a42d147738f1a195c3c3874b0ade46e43b985a290372bc440d8aed0b463e4c4c885a104a2032c89f4685887e1a12428c56322350a764ed829d148629ac82b87851f1e44c42b482eb0bea) (ReplayFast.packedGroup 6 0x30cc17045d983fa009c0eb810f20ae1e1c3a586b10bb217ac0d587f70cba49ec53546b1804e075c08781fd14fe49ec27187f68bb3415c3c3874b09c61fdc9fa8e7c89c723fc164c5d922d107f68b6802683c72a2465388be821f415c3c28f8f0f1a195c3c3875d0e9617bc10a84e303fa078c3fb922b05921ac44c18a7714fe071459b82bb272e126408746b18e961fdc93384e10eba170632e854114d50b2682b87870eba1d2c3c68565051a15cc97984f703fe15a48aa85c107660b2453b8a751b4a2dc2164c65d1c11078e0fe84e303c61ac482b878d0cae17bc53f836f041609b416446b1a0ae1e147c7878d0cae0dbc6c388ef04da2fa43588921155e4e1c2b490208d630dbc136820b20ae1e3432b85ef157642e400986b0821f126c13e810e89cb4fd4272937715110fb682b878d0cae17bc1b7820b04da0fb41b7826d0416415c3c686570bde139485c801312421ac62b78ab689cb2aec2e48a9089c745b40fe85eb03561fdc27284e28a8315b42a044e58bd612148df8be50c5d138e82b87870e9639646c941fda2da415c3c3875d0e9607f48df907f03fe1fdc15d84e283fb45b482b87870e9607f43fb8e5909c729fc9fa8a9083fb45b482b878d0cae17bc1b7820b1b0e09b40fe83ed94fe0b2600990b90ade29ea0fec36f04da082c82b878d0cae17bc30782d503fa004c85c852f0ade3bcc78941fd9522329c46341e3851a0dba0ebc98d14ca018446041ab8ac646ba013c02711ea232c0d5874f0f1a29bc2238f608357265c54189d913a229ba013c0270bd60f944a390570f0e1d2c2f788f5055a0b240d583ed0912075c4c181c7248e48b46a58f990fee138c27291a714fe09dc9b8857503fa423c0f18371007a1f1c35841d787da415c3c7874503ae262c2d287031312264c2488893088a21820ebc3ed0912075a1f6d0570f0e1d2c2f78bc51c4e0ba40e38d4b1f322514151929b09ba18346b48137127e2bfc49e41ab91ea251c01381ab130622dc0308a5a835712142f590570f0e1d2c2f783ed1126183c4c089590666498432e8447131e13743fb860d234e264c29b83b7035634ac3f143ed890a0b240ebc5eb20ae1e1c3a585ef038e48b46a589d11f321fdc26e91a70c1e299c53585370c1a09dc9b881d703f90dde4ac8376859325bc44f80611385009e4a388f5192e415c3c3874b0bde1c7401382c913060fb44c242c9a0ae1e1c395874b0bde071c9238f990b960b2419b8a77054616945198a7485932a2494d85a5026e484c54340278e3a415c3c382c9004d3bce53d83371519325e5e290570f0e325c76ec74b1de5325e2f789c5192e271a47acac9128e2c4482b82a30b4a2aa402b8a9a86ef110498283b5066619742488495072e429c1bb4773952a2a0c2e48abe8593071c164471da0ae3bdc3c343ed8e3a0cdc9f784fa804f415c3c3874b0e262f14243898d130a260c96b8027066e4fd420f83ed0fee1dcc47a8edc96cf0cdc1998b6685931d2c16484fa9dfb0d9c73c45b98b724c52164c2c91fc229c2164c9d105913bde4e38ef713e610ec92d4ef78b02270a64bcdb9192d3bce92382e910860cdc49c4edda34e264a76bd1a70fed3b3e22093049d9b00b40a74ecb8f020ba42934ec380ee01ec23c4ea588764b62749cbef13712d8e92293b50ad2456a169d28d242e362a0a6c481029a0b4a485c90b086610bc474490b96c6242a1a3c60b068e46fa745c56922153a1694d814119ca0c1273ece7d0fed3a0622a867c8ff712145b7456b8ff6111c2b54e7d952249ec54a4e598c1e15b471fc2d5205d28de2208a369c4f0ba44a04e1b876e4d945314dd585aa24aa6e3ce7d03f63b9a6dccdb9087e210a6dcc89f05d221ea6d2ca770882296a6c3ce3b009a06ba6adc1890ba1347e1d990069a33484416e4cbfa6560b72653c43f192d1c6638c843f0b8e325a618c42d261d302e159832697f717cc7494be38b622f8a5fcce59064d2fbe05384b097cb08c41834be38b5e034c66c4b0f89d22f8a582cd87245516462c885d08eab34d418342598aca0962300c37b210117fe270906d0ea917f62ff8b050bfa2c3a2ffc5ff0c022f925ccce1b02523692491c0d1078d247648e892291fb2e6447e4bc9997e347c001455b8ab230c42ad48ef9c7601240d748d791de235a101c03b04052d4e307890516a524c60cc81911261249627092ac91bf236465388de923b24742b78924975f052424183df070a11ea3f3c0a90b3502ae05587e697574ff41214b9997322f241988335175d2e661998335173124565d58914853302cc053829891a336ac4684be7a0d22fe256ace3f0252371a055c0ab17f6123c5f347e78156302a0eacad503aa1f9c2478bee88333e7c20c4b619ab636e25abcb5716c12f5e26d80d121fa0f225c3d0fd07892df696781f71c4d2106420812f02523462445c1db111526c64d8837306ea3d4a5adce4f025237524d8cf5906e23dda48acb8f16b60ee45be48e589120cfa02ac5830f1601544d848d791ca235c1dc88dc91e725ac0fb8bd691df23cc48a83b711dd2cb65c38b2c91e70ed41dd88f29cf73ab41b58eb09ccb166c2ac4dada0b20c1a6a7cd4f03ee07e47394d4f9d4a07ec7324b099a9e07e45844d4f9a9e049c6d64e75867e072a735ce7906d639ea72fc22d26fd39661ad81ca8ecf11743b34b898072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c6ce49739106240a484c0a70535073e0e78d4e8ecb047c9d0801b005e2422195c32b12e6267c13c89b686571d941958b3c91172fbc1e3487d911621f259bc32717062d9c5ae4b11968a34d4120499b933604344d94af181520f1a55cc9b10396186c9de4ab7995610223b2c27b0ec92aae6428fe2954b34dc0938d94950f181c31242a599e60d9c678429d816203fc152829c941328241da83b71441282672b8a0894f73bf473b42a7854e3f42161c5dd0585226e75683ad1d69225605788990ade0b12448c89b112209e444a415782ae37ec0ab8cc51a4929de5948fe2946f02c49494a339fb23f924ecc4c1236641ba4afc19112bd0d1e801834693a3158499a41c7838e270a4e6c33316c5228e9e9889e8ef702c43bd44b18962498a0b6c48901fa05b49cf41d5895e07541e288a326b6115c7ba4939889a3fd2161c5e50585245619a8a708dd70ccc375895892130d0c20448ef87a2108c96f444f878a0cfc22788ee85a70a8c83f82d2886b10d42fb834d092a3ef2477c8fd01163d3c451c915181e2eec5c745d98c16019a2ebc569228513ae15184ea841308240da458f840e4dba21bc07700f201d490e8246845b0cd41998b2083c701e448441b58906051c2ec41b1957233ba077c0ef1905050e2e0860f004e23d40a181b1170208b416e919f05c2177c0c481491aed06c647a80270b82183c0da911b04762e020a1c143004e070c47a8ebf1f3213843fb81b103564d220d8c027038624e475f8f9909c21fdc0a1841f11ea17040f18563090e1a5c6e981d10362228c1e4430980623f2a0a1c0271272050c30782d5061229fc53b83c50a6e4d947944309838623bc0d341b58c1e170401388f5090e0b545fa82390611050e01385c1090e374c0e881b1036a00c491481c311ea3afc30992b1275e1e1c3fb874b0ac623fc0d5817d09f6157445185d71de6163c0a1838683c7332c21b85f503c508461088cd49397432c5fa49bf8312326a4b6d16d11e925162f58489201223d24a0d22b0fed24e63078bad11eb073401348439e7e13fc75d421184222f1a342c56922b9172e39c92c88b8317043428a77145e17d449c810f0386184c3c3874b0e560ba491589c50fee210c2748f990b9604540078c3d22ba29fc1bc8a830ad249448f38a7504da0e144dd804b19d5210e2e0810f038628bc2fa86130f0e1d2c8dc8a7a8d0b170451785f51272043c0e18f990b9613843fb884314e21a1445b4843927206ac86e40b585ee0b9c05a45c18b82043c0e1884313b623be19984fb0e9e1e3430986170bea28da421c10f03864ac49ac8f990c2613843c387f70e9613ec19b88f51de62a5461e88428b83043c0e185c120ae1e1c3a588ef09f5170608781c30b8217bc71445c18bde043c0e1905725623e643c3878d0f0a13743a586571f1e13ec19b8333128217040d3810f0ac220644a289578b0645740e64945956e2aac96193e9270d170682b878d0cae210c5468a89022a3fb42e08a909283043c47a84dd10862a3408a8fed15e22a4247ac1ab0399070615481c0821f043c77788f4927f007c53448f5804e293c087c02724e623d4173893d021e328a47ac0271492043c77c44258be61092087c0271e6e0ccc7118ea51dbe043c77648ef86663be2475c4e916a91dbe15d876f26ed209e2468c1a83c7209c22281e291bf137c689485191d6237a348c40709e32fcc3488404838313c40e047e3814633ba3e3c62d187d1e7e0648cc68e3b0bdc6d544a7894e4a6a38cc60b15e51766761879e85171204650919681df0d9c63d4027804e251c18380ef0bb21ac4145860f1d091ac6946858d1b4d1766013896d128d13de13182ca89cb0a8c94d8d191bd903be01380ef128e10fe9319405129e33ba178c20b197a467a077c02716220bc40779263251a182c8df929b27a217ac272843f1126260c64a8984887f3b746dc909081df009c1788957251a360c2c680ee85e310fc27b82f08b8315a40bf42f1978a0bc46fa82e904ee24e449985c112810bc64df89d5139a27142fa82f089ef10fc5888027178a196430787f7264e04dc8018b0109ee3fe44e689c915fe272a272c9cd138a17244e3443f978a183c0138b81087e13946308d350a5e37522e0c3b917f913de99f814b195a2e02077c2a301de360a272cc1f264e2e046e0814f005a006c017932b178d10fe8018d831d8d0fb60a582e083fb0dbc0d780750d61043e1058e3b1b0e23bc00f8be9260229a2013c10f15922a0c01381fd0fed075e88d81c597ca46fa013c1c5021e2b2454180270ac6446c54a8337119610fc37641c5821e2b245418027129a075c55f88cb088a064c30b878d0f1e1d1469184c9038a2b641d987f70aca0a348b2856909ed075e0878a83004e075c3fb8ac903fb276c55283331c45075e4a68a831592232c38c8a95035717ac0d541c5821e265c013860f20fe0dbc1058e3b1d7e0b54136828d003a2b6482c90b9125615a49eb852e821f075c013821520ae1e1c3c6874b0eba195c0fe85d9021e1fdc933922b008e07141f283ed14ee29fc59b856d092241f464e865287db415c3c3874b24ce1d74270878d0cae17020e2d0570f0e1d2c91587851f1e1e3432b875d0bde13944c18a7714fe071424c8b37057615b48d69397030a3f742d0410f8bb207f401381d7021e21441f646b18416) (ReplayFast.packedGroup 6 0x3ada44bceb901aa3aaa3d6c06d017a3ac475a83a3000e06b405e8eb1016e1c2436fc3bd07220e068618eae8617351c113c6551d5d06b60d68227221a3aaa113c0bd06e23ac20d6ce7b017b02dc62a80d1019e3a8466e8e1f00da00dc05e8eb9032206b415e806511b639845fa86fb153e2ddc2d782271d5a493c60786df0cda14dc74f8bb7049a3abc1d38678844f02f475c80d11d42033c66e8191035a236c55e8a9e835b02f475c8e1f019e33740688ea10152197c36e81ad0df63acc1138d47112e3ad44d58bfd1d563adc2d7850f0f5a468c2cb830b1d5e14e41c983a907012ff620083151ecd26ae1a2924e912f1bec75984cf1d6e16bc1e247c1957a3ada37dc37306da3aac75b80d51d5906b670f8bf503591b2e8868eac8d5f42fc6ff465582a205546ff80e10f8106b606880cf19ba02f475c81ad1d6619943548e1f0d5e2ab432a46af8b5e0f1425c815d1c9119560c88896876337dc6ff41ad817a3ae470f80cf19ba03445fa81ad07623abc8868eab157a0e4c55689aa8763387c5fa90c30359089e330866d044e38820d6cead0cca1aa40c88e1f019e33740688ea1016e06b41d3889b1d5e133c0528ea91bfe0bf488841ad8cbe01b413f41919c3e029c36540bd819e337401b8e1f016e2ff40c88eb5017a493c0d6806503e714f409793331a8d06b605e8ead075e064475a80d11d42094c0678cdd00da387c05b865f035a1d1c0b98dfe817b02f475981911d6a133c5fe8eab01a23a8412980cf19ba00dc70f80a706be311c1ad81f32186364427e830b08b63abc31883ab07261abc1bf8dff0df61bf40d687390cea236c2bf82772275064670f8179019e33741d880b701a23a841298bfd1d56393433180a71866493c0c8835b21863abc32a82152009311e05390ed0a7930ce70f87578f7e1b2e29e8667825e30ca05ecbfd1d5603447508253019e337401b806d1c3e02dc1b987970cbe02f475a83b102f21d1a05ec0b701a2033c66e8e1f17fa3aac01b83730f2e02f4330866d1d4206b46ff81550eae02040988e9f042a351c0279074835b197c0688ea1019e33740368e1f035a09fe6448ea8835b0ebc1d58ead031b49f475740bd8cce1b2c330866d0cc63a841298a531cc206b405e90b7044a351c1c9815102aa09fc7578dff031a03847268df707623ad25fec0d11d42094c0678cdd006e01b470f80b7221a3ab41d78bfd1d660db43cb865f17ea1d1a5fed10d1d5a0ebc0688ea104a6033c66e806d1c3e02dc5fe86790cda303c0c84c3f8a7a30ce9978d46981f014c1a19005042a3884363c3451a8d064603687470d8e19e433680371d42294c730819120592ff670f8bf582e605d45f4cdff1bd236a25f3ce1f0a7a04bc08d8d4681871c2435180c3097e068413d8c4697cb16547994b3b82922cea5f0c61f0852353a468c6331d3508262b18249218a022410442c38586234231bc9b90c6d2f3e1dd9146848b158c1059021189a32f476487e71f4a09125e6c56322d2082c2f18e64977746c474a46bd890e1e746e986bc976f3e841e483c50a420cfc683927f23512eb606090269397272c0e64b8f9cea0c9a20cc41913612dbe288826b2405275e49b891d994a297230cc6191a9d23ae2188ff68fcb125477f87e484bb0c3c1c9825d2096020a44ec2ad021a23ac30f835f113a4b04729812f1ae923ae1af889d258239540978d78913b377430f8dd88af300749b144a78af20e02134c45b095d075600a811982320a8c9b5929b04d205046644119823241fc47a411983aa41fc04f81190a5e113e0e68c5302e3129c4ca4119823218bc0ea91bf05463464272860b253637a483f809f0a960734297899502e2129c5cc41d5a0fe23d483f844f276e04648df820f03aa0c1c14b80d116dd07569db809f089e0752253d38513ad113e2d28269a0fe09a208cd07f02321694134c09f039a043c6604119823241fc316862b114e446c04f81cd004e113a0b8c91d02e2227208cd29b20fe2d9c315862d05464dac253814f1f16006c01788eb0232176c1c3826896cf370418347d1840e005224bc1c3004d012e2b0820b051a15cc4dd87d11a2a0c240258fb92542125a534c30914d12d06274878b2186414a587c56327ae2d1458744f786d613da583ce6f06da39ca54bc9111b0925562d48024928b0b3c30382d889ef2e2403241f58bb6178c27b8de080d3030403441df84d64d9c28c8511056a14920d2c073074e1b9a0c8c0c7044a42dc0c8827e8083069402081f503bd1c764e08a4e8587255438e819316810156295805483d31b4c0f48b67170617ac30781cd004e0b643bc92a711c22c1c20f928b154e17bc97f41e981f603f45b38b830bd607a41fd84ea83d32d9c5c1860f171e2514244840507b6179407e82d9058607a49b58a96971f17ac5b38b8301fa03ec1fa84eba80a13aa391c723273d2e0e0a1828696e3071c4c04b678bd612248d348d391a62f345f04b5d86c21f225aad1890bc6003a1e8c333248a493427d41b9884212541e881b8847f404411f8fa2967b14848e941d9872a3ea40ec4abd8a1e0d7a49dc39f071e1e52249c68b0dc6105c1d6893b0925267e01e806527be030471248d3979a2f9a456c8d3115a228230cc99f0c3207ec0fc8d9a921302cc48449b7957a2eda456c27b04ea22b2469c27704ea234a4cfc6190826)) (q (ReplayFast.packedGroup 6 0x3aac0769061010503b601080bd1d620e447d08eae8043116c01080ed1bfe03fc66e81551c3d03fe002800108b603b46138dff0042054470f81531a8e038c33540ed817a3ac40028eb5074600040538ea905b60a8c0c28e9f01da33740668ea11c3e1f7c25e82fd0d522f9c72840ed80023aa416d8e9f000a3ad40c280bd1d620e8c05b8e1f03b231fa010ce1f00423aa206ac4170d95030e1ca906117b500860028eb502f202f475884bd000e337400080b7014e00840ce853d01d20472010c0051d6a05e405e8eb1097a01b41d181ad016e1a8c35587330e1e128c3c983bd0c6218cc2ce83911d721664757855304ae1d1a003c0bd1d62001475a83a3016e03347508e1f000e3aa417e8251033e303c3514007817a3ac40028eb51c3e12f40668ea1035a02dc6d4853d07961a9c35186ab0cc6124c387899f000e3ab41d28896800b06b405e8eb11c3e2fd40028eab0322267c01e86610cda00845ed80d48043030c66e8e1f004237fc0a98d4700920004071813d01fd00860028eab035a02f40c8899f0cbe1b7409e80011d62029c076814f1bee0082061c0051d5606b405e8191133e197c36e813d1c3e000475880a702aa030c6ff8eaf01da053c22d87dc827b05440028eab1c3e2fd40d680bd1d62064401e8e1701ab450466e80cd1d420bf475440c382b209fa04dc4130af5001670f809b1b5205d400080bd1d6202dc8868ead07420354066804d1d4204f433189631d3e06f4061807300de3abc6ff80ed0009030e0618ea8827b000405e8eb1040606cc0e840c39c3e443475680d5019a3a8405e8eb10742026c6d48175032206b417e8c890d46394425c83271b21026e00080e920f5008622d87dd1d5d001e0d687bf00d233740668aac800302f4758809b1d5a0e840038cdd027a3acc70f8133019a3a840d680210f2e01a40008ea9026605dc64480c2804302f4758800719ba04f47598e1f026612fc0668ea1016e199435480211d5107ee334870f12760e02003ce1f006e04f47598007035a02f475884bf0f2e04cc33086650cd219b4354870f0eea37fc1808eab044e0e440fd4227835a02f475880b7014e21ac04183bd1a8e0e7c1134301827a3acc01b81ad0f2e19a438786610cda02f475884bf000e029c1ca8bdb127621ac185427f8caa351a110c7c11d7107ce0aa845b02bb08646ff413d83e6026c75680071c3e035666e8037017a3ac41d081ad016e076406a866f0d3a1a9c37c870d02ba3aac09e83bd0eea0e446ff81fba5da3aba09ec0bd1d6212e45f7845b03f60e4475784711bfe05540b9813c83f702dc053886b01061f6c185415d82ba385a0f9c09b000e06b405b80d503e63aac0fd806500721b1a0fdc09b1d5a197c70f80cd1d4202f475883a1035a3aa417e8c89060220a20f9ce1f019a3a8405e8eb11d5a0e840d680b7015200f4731806509fa197c33486630dba1c3c0f9859d0b3e3ae42cb8ea90a7205dc63f87d51d3e154c75741f3817a3ac470f80cd1d420e840d680b7077e0f0475784b9014a37fc037827e81ab07cc70f409b98aa0352003c09b000d035675b8abd06be1c84284409b817a3ac475a84bd1c3d001e75a809b1d5a035466e8e1f000e02f475883a3035a02dc01b81d90cde1c341de8391072a3abc75583170f4a3a7c110815d010107660d680a706ad001e05e8eb1074606b405b8eb91c3e001c757831107220ef44d6870d0e1607ec37b84a6800f3ae470f81ad017a3ac4053800703b21e4c38683578cc61d5a0ecce1f02f202f475883a3035a02dc2b8857503b23aac0fd873509460cf622d8fa083f706b405390450cc60d5c3df86671b51001e70f806d017a3ac40d680a7000e197c61940d581363ab475a81ad017a3ac40668ea11c3e0354757807303f63ae4129859f0f3d07ee75783111c3e033475080bd1d623ad40d6856903f6143475541fb874600f449d838f1d7a1c3438589ad03f61b8437b824d067a2c143ea450d9d5e01cc70f8179019a3a8405e8eb1035a143474f824d0ca21e7c27e859d064e1f9a286c04d1d5e387c0668ea1017a3ac428690770407294c1018e608a1b01cc05e8eb1074609fc32f40d59c3e05e40668ea1017a3ac41d181ad016e315406a83c1074a167475b8eb90a1a3a7c4b186df208a1a7a286c7a519ae143494046df861a1d04755469f835a02f475880cd1d420e9475c83a3016e153c1e0859d1c3e05e40538c5506a21dac20b84fd1b52335c3f38e9f0c621f7c39b84a308b60c8c1c385e7005e182c09140d59c3e02f475883a3035a02dc38489b5019a1eb4750409b9d6a035434f8eaf063a026c66e80cd0dbd026e75a809b01a91b7e4d58ea08137026c0d680b71c3e1b7c6a3812f02b2438c3df49ab84a6093475c87a51d3d1b7e05e8eb1074606b405b89ab0cd21c3c36f49ab835a029c4d587be8d3f02f475883a3035a029c34f870d0e16198c33687ad1d42033466e8e1f072221ac61f87be93574cbc29e47ad84a23aa234fc1ad017a3ac405b83bd07220e3c66e8eab019a3a8412989aa81ab02f47588eb5035a1eb466e80cd1d422a7c1d2869f1d723adc75780d512763aaa54fce1f017a3ac41d181ad016e1c244dacc47136a2a7c29e4c478e1a1c2433180070002019234fc1ad017a3ac41d28eb90d3e3ada3d6c7ad1c3d303e4da8a9f9bd237fa4d5ceb901aa) (q (ReplayFast.packedGroup 6 0x493a071c0c1000e351c6ff817302a60014000819d09720f1a05ec0071a8e054c05e8eb28187001c6a3869d217d02f60038d47018204c4755910d1f423ab422d836d06a502de8618eac8147031c8584083867e020a042c0071a8e00140c581891b52387c6ff81530795020e75584b9033e3ac2021d3df211224ea003c007010a0d6c7564007810a3ab40418043000e030c18f810911ed027601e8796810b020c75580431d66001c06184b9000a0d9404283e5090a1014072809d1b52104c98987250dc61a2c24991f702263ad41d88eae813b030c04284850106010c20280e507ca3aac1868eb306ca001470f8289017902160218eb301063aac1b28007000a00048908cdd010a3abc1c9809d1b520cec3df80a30cbe103c36e8eb50fb6387c0c581f2813b02147578001000e448466e80831d56010c7598365000a02da042c001000e448466e834900863acc06184b9000a02746d48413010a226c70f80e3279637fa071c8e30ee902760218eb301063aac1b28007000a1efc32f86e30f7a3ad48db811a810b001c0218eb301063aac1b280c30972001420990f30dd2144c3938113089637fc08780e119a1020e0218eb3000e00140418ead010a3ac43c18cdd013a3abc07f80a2813b020c75680431d660db402180851d62001c3c18cdd01063ab40288eb3000a1efc32f86650d161aa4393809d07ca041c06f80e11b5237fc2098112813b010c7598007018612e40029313089236a420780df1d6a37dc04e40858106021204ec09d1bfd0216756804302ba3aca041c051212d010e041804317fa3aaa021c0e30002030c09e8cdd006e02e403684b9000a010c75884d1099e387c75a817902c23abc1d4830f072605546ff8077032239440d086f90dfa198c33a80850d01068617b8eaf000e31541bf845b04323aa417e8ea121fa0a620c8c0b9006e05546ff8077072605e400280010d4e1a9435186630cda47ec042c8db010a092c1378eb70ba20a0c750415582aa0972021c08300860e7c1c040e381c63abc0b0d0c30105038e0b08eb1000e020c1cf80431d563adc20080e31859058600080c318aa0174892413d8002001c89040839d5a020c7588e7b0742010c755840100863aac0628007018612e40028001229a3d9c66e83170f7e3abc33483910ced020e0418eab000e27d2041c0c31c3e133c75a81790182226c75684b9000a0d9c01e80650cbe199433184930d5236a472880df258204743dd89111d521b9c17688e88087001c06184b9000a04f49ef90890f29001e06184b9000a05440038cdd02c2387c6ff817300863aac0418eb1019206740c6c6a70cc64f7a041c0c3090e000462a92ef1d6d010e0038cdd1c3e05846ff8173009205440618043212e3ab425c800518aa03040ce86a70d52198c0418e6126e60af41b68ea11d66375c8924083966a31546128233047e3a8474f889b0fbd010e0038cdd1c3e05846ff8173018612e400281511d6203240ce86a70cc6000462a804326e6398483888a6800f387c0038eab00a2030c04183451d65020e05c81510972001484b8ead06da1efc0d086648087443473d40219d72094c75040078172030c0038da90086054425c80051c2e3ac470f81751d1a3adc71680211d41001e0418eb30186054425c800501be41ec75a8e1f02f206743538663000e1efa041c083023737fc06184b9000a0dcc3df86650d5202763ba8e1e810702746d481510002061c70f80831d5a0d940c683931d5e33ec1408eb508e20e2c10791bf0235063602180050321020e70f804302a2030c25c8005031a020c33881a18d522fd40ce418d872a06b204ec04302a2030c25c8005013a104c2088ead1d6a068470f83cb0d4a19b40418393031906866ff804302a2068427c808283430e4c1c0409d81860c14021815103421ba4338809d17b6020c75681ad9d620e4c75791c51f6e030c0008c5517da0f220d0c151018612e400286a90796387a04ec30d06ca010c25c800518aa48dc1aa835123ee3ac427e809d075e3abc75c8e1f07963a3435382150d1e00240898ea11bfe086c2358e9e83231efc05c9106827b00041ca912119b903b6882892a8187030c2288eb3018610a2071c0e501c60c5462a835c81870644756910d01863ac40768eb303223ab4755813d033f00140fd93de832303b475980c31d6205761b480ff14bd04f625f8e1e81ff103c2098eb5266636a2076c0c31d621004755800506e222d2061c001078d02f683d8eb481470db405140b78826028e85687be800b001470f4021842a0894010406981be2da2010c1cd1cc1001600282df1bd214f2003c0df16d23aac01b924f21860d6c6f48eaf016237fc0a8825c800b04bc6a3853d05464b02000c0a3014e00042ef8e1f004233740038151000a04bc5f38d4700920a72002c02119ba033475080051d6a387c05e8eb1035a02dc03480c31d3d01a60bc84bd074601c412687df12c61e7c3548663034209ec03440c3804233740668ea1000a3ad470f8179017a3ac425e83a30002178c2ef85e5016e31549fc8dff1d5201bc17e9022800f00840038cdc8043001475a8e1f017a3ac425e83a3035a02dc07683bd0e1619b40108037010500860618d471c3e0084053815102aa0572076c0bd1d620e540768eaa818702f475880051d6a387c25e83a3035a02dc01f81590186) (ReplayFast.packedGroup 6 0x387c01c8eab000244340108e7b0cc6008475880c9000e351c0028b428003008405e8cdd00723aac01f8eb1097a03240bc800500021a9c0ce8151229900e6010803f1d6212f40528eaf000a010a010c0391d56029475780071a8e008466e839310d619b40314021807201dc756924f0042001c6a380391d56011401f8179014a3abc00280c1034a198c0324077800231541ad801f00ba0f1c453808c80bb0174846406380420294757803f075205e403980c10cf1008601c8021249e3adc1af850f1d72097c75440218072018c04b80071a8e3aac022803f000a000403286650d520084756835b063e0f1c07f92c51239008600280970496029475783a91cc613f43d68ea1004216cc05b40219d7215c475b802114d5018e755803f000e351c0028eb309760f9c1b988dd12022362010c5bb0b5e008201cc03f02f2001c6a38005010601dc6d480d701aa2f0c346868f0a26405c35386650102092c04b812b0796066c75984b905ee00e403180f904e20f94750845921064e52040c03f00ee36a406a80071a8e035c0528eaf075205e40398005018240e203bc083014a3abc01f83a902f201cc0028c55010237fc0c38eb7010a116c86a8077175a12e41e288e521b502160428eb7010237fc0608083014a3abc01f83a902f201cc002910d1d5a02741a68099175a19fc25c84950e720f142ce85af0afe3ae204ec0811bfe02640528eaf06223adc0608083007e0ea40bc8073000a2eb40d286790d0212e482286f70e760d641c184a50aee046c1e24099830e01de03b80010185020606080071a8e00e404180a51d5e00fc1d4817900e6001422e81810f7240ac34c867101421a8c125819b05ee09c47509083052603b410a808119b902160428dff00ee02740c380a51d5e00fc0038d47000a000401c80c100ca197c0618098813b00fc0038d47000a36a401c80c100ca197c24986ca810b00fc0528eaf000e351c22e83528107001c6a3815102b21e0c66e403f814a3abc01f83a71d5a0eac110403f81063acc01f8eb90df600fc75c8ea902ee020c7598eb5014a3abc03980071a8e000401c80c10f2e0314330866504a2095c33686a91d4226e404e80850312337425f8dff045e3ac40a98131166a3aaa04ec177000e351c0028159017a3884051819b042a3a8417b8008807f3aa40bb80831d6602947578073000e351c12f80d919ba00fc05d80c5013a3aac04180bf1d65036604e8eab01063acc06c804d06da425c75640d99d52097c0bb80831d6602947578073000e351c01c80c1018b40343cb409d9d52097c0bb80831d660294757807306e60304806809c817f0db436540839d6a020c05f8e7b1d6a00046a640bf9d6a00046a68005000e351c75a80390182019432f869901063ab405e8cdd018a36a40ba80bf03121aba062ceb5017a33740418ead000a001c6a380390182019432f818b17ea02fe03a80a51d5e0e9c039800101861d1a05ec0071a8e056405f40b7864e166a041c001000e3534886835b063e02dc9628082816f0d7c0008d4d1d6202dc22b40b9993e12ba05bc0050c0a188c29588d6814b430c0528cdd1c3e001c6a38159017e038c05c40a5816e031475880bd1d56036470f80071a8e00149ef865f0d32039c25c80a50d5d039e00280c51d6202f475593df0cca1aa41d080d91c3e032403d80071a8e000404285d10496039c6ff8471030612dc1c5801f064a16447f6808e81cf01bc0b981531759036670f80c51d6203240038d47000a3ad40bc84bd02b6001405e818d1d55031670f80b90002315408980e28187092c2e840bd800e351c3a08cdd017a02fc0ac8e1e817b02e48618106817304940038d47018a3aac05e8dff1d6602e400f838708b60dcc1a98e1e8173031475580b919ba000404681511c3e001c6a38eb3017a37fc06c8005219e1a1c06140c5817233740008c552416119c8ce931e817b02e466e8001018a3ad405e8151225e37da05ec0bd1d623acc0628eb508e23e8475580071a8e00140738da901ae433c34186e3246e3edc75640e7818a3ad40c480e70582440a062c0bd1d620de406280f6817b315400080b919ba02f4092ceb506f2387c06080f6817b01ec238818903060e2c00f84ef011e158c7f68fa30b2212ca05cceb3000e351c000807d007e387c05d8159017202fc75a80bd1bfe11c40c48fa119f63aac1f3813b1b52049425c80a4827711c48db838b041e44e42d487a71b6902f605e8e1e823716bc75c40b986f202e407b41139f6e0c749f383c70f6e48fa07bceaf000e03dc7d09197067d03de75980071a8e00e40028eab06e6019432f86e30f7a02da072c3c7090a0cfa05fc0071a8e044c07b8eb1017e001c6a3803f000a039475791dd0cde1a1c07c83e5067d039675880bf000e351c01f807d000a430c75680e509ed03de75880071a8e00fc0028eab17b619bc34380f7000e351c089c0d701b22fa207fc0ff1c3d041e0718e1e81cb198480b80f681c7038c75680071a8e001400080c101ca197c33286a9020e05440ac8cdd011a46343c18ce9003e11c492783891d6a124c6d4907f2395041e00083c701ff001425c84cf033a05e475a40e58182001c6a38039000a00040318065249e0f2418b8eb71d2216ec52940e3800e351c0028dff01b2054c0b980390182038c35386a50cc61a6c032813b067a)))) (q (q (ReplayFast.packedGroup 6 0x22e446588b71182004c46188bb116a3d4487d89588103020445b40838b062d02040c8b51196020c45f88c10026015446188c90bee137c4ac8749117602043a9834d1272141445881db1125020e45a88cb0106230204bc099012e232a04cc8c10fee22dc2f488b918da03dc45e88b30daa2de204bc097117222ec45f88b508a202644648055118102667ef88c3086a0cd446040979182231c3188f3b117222fc57d88b4810b22cc3818b78810722dc00988c30dd622ea040c0831186230403b88cb117617e445b85e9116a02044ac88b90e9212143a988df0a023b5c4634083918201dc00988ca810322dc45986bf0e2e1d3c042407781ee0202009c013116d019e02a88c901ee020402a88c90c0622fc08991df117e1674459841f1346054403388b711ae22d445d807710c212342478d67117901de199873f0e861d2c380865709f60e747c286da80cf107c45f8055119222e464c88b680ab183c02a808300aa183c5c1809b11861fdc2708067118e1b0c04c406780aa2e0c04b806700aa1fdc27085ef20ae47ac3c3878d0eba195c2a088b680cf041c465405580ce0154463907f00ed015608d8055119630ec473411b8236231c02a89fb11950156307809d00a9046e03b907f00cd01de3078143050e01dc45b40978c1e1fdc04184e1012e026646584971df5025e307809b1186020c3fb87b312222a5c45d87e3112617cc7fc889e80ef01dc4658055013101de46488b3012e230c09285f1117e0ee403b908e812f232404b88b9084a22ea04bc8c91166025c45e848116f220240a4929b16760a1a04bc097117e0ee49ce85690b1a1fdc2708600812f17ac4598083090a46744044081824a230c45b88b3116a0204226811a8103025c0408589118d046e19988b31fbe231c44983b704f64ecc0648c3d0235049645a88b7116625643a7874b0f1a1dc409581250bd24824463889f082a2de2095c763119104961db80770b4d03de07b88b682371fdc27088b71fc615a495688b4822712e408987f7116641fc40441138a72041e3fb84e1020e027c7f18ec5116615a42468b7905461fdc2d282df117a04dc23188b6820f026c461939d0ad2400c46388bf0fee46fc0ff93d90eba1dc40bf88b6810723245c18083119603fe16c85d881072324459809b11861fdc2708b830bde415c05d87870eba020c2b688c7116a0cd445c81e916f1026e46487f709c22e0c3b187870eba026c06d88ca813723243b187870eba1fdc2708b830aee020a04cc8c90bde227c04d88c900cf202404e88b280ab22cc45b806700aa230a033c20b27ae15a404c405591924cb445a4013802601544634013916a224c00988c080ab230445a805501fe2324302852b1fbe019c20f83b3076a355c45f87f7199e138445c85d5117503fe46083330bde160405d88b9022a07a403ec1cd021d019e46088b506661ecc03388c90bd218147ef8623059e0a8c03e8f530a42341c19f8c6f07fa03fc74b407d80ce23247ef85e9118201f408384d101ff4024064407d9166230445a833305ce21ec381833f1c9e0bec79c4055918203fc04f852b1fbe015403e811303860324a008565051a1e742688d8880fb04446ab80c90225004e19983b708c21fdc08d81c3019206bc105807d0d8a004a08dc3b706660f449d9856904ee457444f4113918203dc46580ff013e22c444987f724561d243a587530ee228ac4618113118e241c45a411391821fdc91587510e8a041c45f8fdf083e22d479d9304820f14ac3028ccf116a22e45c288ba81ff23240a180270bde04640e18e2881ef230407b88c90286009c8df928d0232070c0ff8569160a1fda07bc8931182027c07b88b081f3158c3fb40f781ee0ccc45a40f79fc615a407b88c30b12151c46388b5124a1fda07bc649236a37aa076c57714564a1c89840e7856e047a071c2930b79036696e92870a05035e9be897c81ab3cf456440c991462302062c1711cfd030e0a4856d0576194c0ff837918860b8a05fc0f514610176067805c817b2b1453580b7152210ec30b878725ae29fa05bcac5017a050c05b8abb14fe231c22286170f0e1e343c7874b0e021bc43a28a6b1d9e0ddc246926315b102f653f80b71576295446384450c2e1e3c3a28adb14d502ee8f587f6816f02dc5358447118d02de05b8aaf07b22b1405d8a3d1706050c2e08a551f121e147c78c4115b2376c246917a81772b1430b87870e9602dc5578a7f0176137426f8acd0c1a0a8c6b440bba4c229aa05bc45b016e2b645628ff301760a8c02b8aa081772b6451e8b83028629549a389710ac6082c2b4855a816f2c0c2428811016e2b140a18911004e33bc0e640b78c2a1e1c562875d14aa17ac17289d5233a1fdc5c180a589c2036a04ec1190285026e3fb8ff911250266464881320fe22c204bc0810ad216343fb88b509c24ab445b4081917647cc24688c1116a22e47a887170e9e0204042d26905ce1fdc43d89691011020645a88b9117e114457d8fdf118d019e04082870c1e0b64306806681074a142a1408192ae183c16c88c11cfe0454451407784f6224a032cbeb1965018e0fc8eea808b120c59d404384f209dc4bf403f807e073429b82d91cfd00fe9a3871d007e09ec9a5403f852a14dc16c8ee8807339c4737809b1b390086243810e800f3a9c5f08a52800b07c430492888003) (ReplayFast.packedGroup 6 0x4c4002812d252a2a9c07e901f19be3fd43aa929d011a1f42096cff5025a14846d6412d9fea0c14138808d04723f7c0028ca9025a186c48c8c8f1a0e12242f4823b0bca2fcc65c83150a5215a488d8131006e391c30c91c1243a04dc0a0935d02b207740f093510fc908ee6b9831b158605ba11cc12d026200147fa82710912391c01b8f9f0c32446c2db853084674fbc064842d16f904b67fa8037011a001409886210c0a12242f48521025a07bc20c8b871d4d04b67fa8037000a04c431086050912391c290805503de04b453381b183b628b2098c1cd0f222cf400292950bca06c4002c055046604c4002828b1fea08ec20493a1047108ee7fa92c1000a0a2c0988239811a09c47fa8159134210b46f3810d1266064c72e422592ca125411242339fea1a4c3b28280846317a492486050a2e188210cc42d00a906969f780c90326149a098cec5000b02347fa85e9034a12047d784af1be6188410c81311556145c002832707ee222c0e54219811a06942408faf0c422fbc257830726ba3f8c0c485b106260b82098c131060d042e0858da0826306943168481267e0864018801f016204c455b4219811a06942408faf0c4212bc9ae824f0432100c5fc4219811a06942408faf0c4212bc9ae824f0c5a2fe4098c08d1f5e18841388bef095e3f8c87f856926ba06247fa92d1091a00dc8a689b711e6091c442887f03fe04c465e888c834b08cc04cc55117e64544203408d811a12140d28239013208ec11885510432101a11dc08d090a135211cc1a5011a1214119d1bd0d2108c60d2808d090a09c47fa8cb5006e17a405984db25fa095c8b68fdf17ae07340f88618811b02340d2c4870bd209fa046c0371fea0bdc08181a52396047c09092d1005a006c0178fbb0166029c26c81eb011a0d6c1e4830722da418c2dd88f30f92149c4eb8298834b09c47fa833f00aa06944eb80bf037e10c469041a59fea09c402a8103034a28b434a8a5c834b018401b414d80aa0184533413580c235444e140c1a742039c2f3403d9d0e3fd49608da102a20bdc01e93231c3100de13880550182069401b805504e23fd42f4823b04624b04058814d026a0fe48ce838d12fa08cc6ef4135846208ec0a680f3047201541388ff5052e25f4086898902b2064c9c5862902690a5e0d28037090a1a42118c239006e08c4140423b806e2f120a6c037034a17a4240876d1fae46740a64239806e249a0d2c055006e076408182711fea051c4be8927021a345c08f81a5024108c67fa811f052e0b1a0d2c2c70036029c046414780aa09c42138984806f01541388037018310c44c04037930600dc18282711fbe015417b81a5130100ee08f916d058100de02a8ff5006e4e848e592c1023e391c968830705de00bc0a384871f760e1c8fe8cf7025e349c6c08d6d1af61d9c6be4037857a0c1c4c98037262a07346d086971bc60ee49f74037857a0154183803b1b4200dc10a8d971b9605440608239047a08c465b8c111b6108e602a89b7057a446c88b8f67053900ee68a823b136e446c8ec4037807600dc6d08239196d0b0600d8b92857b3fd4903410b821a042c06b92ce857708dc170429d99c23742138c271130d04b65be812d0266363214bc11f052e0c1a14ccd451a5234745c4932482031ddc12440038006073414c8d3d1a8a350c4b58d3f1a82040443e42998a4e4df40ed8ccc817f22c405f8932852f006c9fd4289839a0a34298428397920dcc32d4281936e015213fcbd7060d09c60aa8a5e84df3e0c68282dc84cb018451642639a2a476212fc0f500a90976908936f03dd060e7fa8fdf051a060c6a742578ef60d6a11fc945199d08ce6cf87f6844f2d4c3fb855f044e4d242f584850c5e2e0c119810f046a46fa119c22704ae08ca113c25d047e089c3d8890a844f089c11f825d139210cc454843d115d097602a8447064d095e3078b83280a0a8c2ec81b105b108fe11f93488497182c94d91bf24c60624749863e847f183c0c6855f090a2e0c2f582330c5e15946d34233846647ac2f7890a84672dac199856a844f157c2d6841f0c1e3f5c194935b16d6307c48585ef23d62412112c48f12cd08861328fe28437210402a420d83b62bd2101d38312e906561018879114206544554203926221cc49741fb94a6187c75341f98e9648ac0e1810e83e709ec9cb41d9930a03d449341bfa4ee06f6199891480b3016402a41079bc6049c08341b38b16477a0d6c49508424aca0d2c97f131e0b341a6889d12f906862448e30814705dc051419f8be635520cecd03162103a62f992aa81cf03a4073419b8ac214ea0c8cb010bf9063605e8ad68317029c3f141878b4a46fc94d811903ae0c1c995820d0282369c65787fb052d060e6818f830ae506061fe833e82f3195c382874f24c20ccc26e8b6282eb049c6f24173a71244c40b0c6850fed05760ed82cf0001056e30182d282b3262c531815580c201520a9c83917c904f615181bf225a4a6a09dd30715e504c67cd92268257250c4de412584ee09e44d4411b9afe0dc46b84113915a2242083cd610c3e35f207bce671cfe321413185c326cd026e69a8302813346a42268bf0812f040c042d2c700a9020672a83671c9d01de9cd938a80cf2b4c2ab40558026230402a8067118d015600988c100aa232407b807727aa021404b40138102)) (q (ReplayFast.packedGroup 6 0x536037807310d220d443a88632302124439787310ec21e8c6ed882505464624438403381ea060c0198835109a21d453583b5029a0bac94d8824829b46940378e0680670224241806b008a30745b68bd1091a00cc1ef92e5031e20ac419814d106d063e40b807300e2063c425881d0bf60bac7a2418fa2c6053437f901d1045060e24180f5011201cc038883110d221bc0c18045183a2f444338a130ada1514972876110421e84898418380d611ec1f083df006505f6037807300da21d4432885d0732459c835417980e601b41cc814d0dfe1ca442d40f582c617a4115862e80ef01dc40a815f00ee2054001841f02f208ac02a87cf21a603d423f8fef100905e603b8815000611343ff415f845628ea03bc17902be20544028003083e01bc039805510061fe41ea848f20d601dc39687f10e3e0b34475880b26522f3c407417982be21b442f88570006107c037809f02fa20843018641091a05e20bec86f013e208442b8003083e01bc24e81799f2e1f0a0afc81500aa000c20f85e900de01b40bc822b257605643e7819301ea057c350871507de1fe419887fc82f31ffc115881882cf076402a414d80e601b4038918f073104d62888b2880f348cc03c40118b822e0c07e85eb0912467409a80110286170407e814d13da278c4fc85f50666184c02f878d143e195c0f48a211412169c13d8202829b04d4008814301fa28640a185f5029a1bd419389e513fa0bac3cc414d891a17045c18143029a059c4fb89fc82cf184c3c3878d0f1e1d2c38086f10e8a0ddc945414d864e0ccc02f8c1b14a104d600881430b822e0c07e84890bd604d44f989e713ba280c2fa84410c261e3c3a291a7114a28248bb41358b8203f424485eb233a2e0a098c131138903f607e8b83028600443078a8f026a053459089e915be2c5c4f585630bea0ed402f8615165e1e1c3c6870102f20e5c6498b32829b050c2e48b15045a1bb209ac1430c1e2a3c59186ed1511042e57f81351f0103f65c185c10286056408580fd14e6011453a8aff033e04d609b837916a903f69ac86130f0a3e3c5c185c10b922a14518804526162a5461e89fb01f9041e0be81068263011453a4107890608246e981b481fb2e0c3078b01031a0ee42e4908f0f9a2a32008c01101fa0ba4083894c8023041c00882e9013a415c3c3874b042a059a083c011028608540ea4011820e183c09a801105be0a8c16b4011842a04c40ac80fd267e0054008813726aa2bfc95b413581fa04c499f8215002a00444d084af0c1e4d2422b8f2c80230f645d78149002205b46614131826a04c407e82e9042a05344a690570f0e1d2c08c81678a4e25020a6c131042a075409ac215021504c630780fd028608541728a8f25164db49ab85ef20861842085ca4d26da172481840fd821605649a486170f1e1d143c6865701fa18c417482150c1e0b943bc87f50a7240c42e48a470bd612248d3818d02fe33fc43089211a46094c966818f032e088c33f92b10b9504b62d083390981042e07e8107842a3cda07ec15901fa4cf430b40fd8c1e050c07e818d251a15a43c3878d0e961d7432b93990b46041c9db810b2562263a085c143251a15a430780fd031a1e3432b82230b45041e3fb8db7128103f60a18159251a15a415087f709c24cf430b87a90f0e1d7432740ad958a2a6c54586ef14f101ee17387ce80f301e403d80ad21e903de3ec8aa4818330240ed8b0a812741e4124408da19a00f62e08ef0806700cc66190d880774bc40e8403782b2015471781931269001e7718f0505fa38da002c58f0029000e00186050c42001c28585171fea0c141a78b4500763f7c04683c5000a0cfc13884290bd2072c5c7805514d62994060810710364dbc19f905903d637bc0598b3716ae12d40dc84950b3e3c02003c0551fea001c68a811f007626da003c03d007609c4182808d000a000c21486050c423f7c01b8ff50bd2001c04993a12396039c08f812125a236fc0b388f3184600bc6e08c01044a2c3c23e409380760a0201ec03b1fea00f408f8280807b001401b808d0006001c7ef83c5067e10a42f4801b005e4fec8e08bf9257612bc4d08c00807702340028429006e3fd40818263007605949d8804921a600b48e08dad1a9d00ee01e803b00a900f618280050006098c046842902063f7c1e2833f0c0a188401b8ff50bd22d14118850b039628d4532803d020a071c00e8241050a07aa01dc00504c63fd4960808d08522df401b4003800614c40018005011a00dc1388429067e0f144d88a6514d63d645ab8b370d6e3bca001c005067e001404680371fea000c01d842915e207c40498d15039a47641468b0900a9024e7fa8271011a000c01d8af103e200142148037030608cc085805480772fdc0904003800a00dc1828ff50bd203dc8e592c101ce047c01d916d157200b400d802f029a024c4eb81ef06c2000a07bc08d000a10a401b8ff500aa03dc07e8d031a2a0a248ec8b0881fb0154138808d000a10a401b8ff5030604d46d0810d04c903de02a808d006e3fd42f48621136204442ee8a2d14ce073409a81db01ed0016002812d252a0f6c7eb81311fea1224723808d006e17a407e8fdf078a2fe40e0919d071a12bc1e2815913424d447ba8f7126ca37320e0c055026a354a07ec005025a2a9c07e901f19be04c47fa87550382) (q (ReplayFast.packedGroup 6 0x39fc04d85b714a5054e4ed8a65025a28b40568003083e054c2e7829f14b60b7496581ff14ba1dbc226815882a717ec31680ad14b605fc0a9848d10760e3c15f417f89c215b400192532102067c2268e1a82a7296c1bc837b14c211d43cd83cf033e23b209fc5390b3a18c427e85950ada02b4298815304de06c4769412d813e02b6536812d015a15842b181a702324d5a056c13f025a41fc096813f14da0b24056413f94da04b49ab809d14c904b63fb8a6d13b604b45328b83037207e43c3412d94da29945c181b90f0e1d743fb82a32392299c3a592670bde1e3432b8a5b033e4a5c0f48a6a821706d40ac40fd8ada1d7c1f540ad94ca004445385c0814b357c30f940680eb01d4056810703721e1c3ae806d014902b603a806d0c1e24a404640a59dbe029477840a185522d7a03ac0ad00da0284035860f007d01ae083853902a201b430782150ac6082c61e806b1376091c906852f05a23b6c67c800104aa06a4843406b80ea01aa050c0ad020e042c03680a101fa4f02085c04513f502b608582a10159042e056806d0c1e41fc01f40ad81422c7c056806d0c1e0b641a340ad814206e43c787450f1a195c03380ad15122a443ac812c815b028430781b90f0e169494d8137237e07fc3c787450f1a195c3ae872b00ce18c40ac818d0fee04b41dc83bb021647b453c848d1d164f62050c0ff02fe02840568487020e46740368c3d0c1e14b4a0c40ad815a01b40f040a182fe019c09f80a10b1624442438259082a48d400b85d11ba6021c263413f827e041a050c17f00da0284150832e801b1ab467a800d10fd05fe0bf80ff80da183c07f417f8b8201b4778406782fe085c0d5806d00ce07869e09031084a4d520d7c2e5138906ae0338603035505fe301860b020e019c5518ac70fee23bc536410780da0a1a056c06d26d9019e3018a931516019c305806d050e170424385d3233a4db2033c60b03c203f40368287035e18242f6863100ce167430a878d0f1e195c3a2815915822a6c5278a7902fe24844308d23015a15a41368279091a123c12d810b020e273a033c60b03c203f40d7806700da2aa45278e3d1ddd019e305806d050e180c2f686150f0e1cac55a80670ac20632033c5db017a2a6c2c28066842f177c8b4420989be139c60a41e1835e180c0f08a9283572b1c30189950c1618245678aa3147e06ac53641e18c062a8c3048acf15022b1c26f85d483ab005466041af8c06022a0c5c18b056503d660c80f5042e339a062c1cd018905d60ba8d7e80e73dcc7bd845d1c2101b64a3806d03aa06bc3058073060e009c68a91d9220a07820eac1af03aa12242f5926300e612c40138189219605aa0d7c073035e23d44b682f10412177c16e810f1cbe0c1a104ce411b15081e69d8cda835f251c21f86b0827706bc66d407388de307c3078073060a18fc16a8119237e0a8c2728af3044e04ec10381350a3217ac2298c908197032c1d18185040504ae06583a30255080e89e812a83c332ec32040a382ee094405186a90065038e07185be83bb16bc445863c83b307342d2810e838f06e43c393c10e96067c27d9247130203544c28581130507064e789c7139210944e241bd890e3be20dcc6130be6185c11381b90be24edc54e41b9a0ae3d5c30940a18542089a019c033014104ae019867e824b04ac09289f104f625ea0dad36513a506be3c8843683571b245c88f50833f06f417a41978922127457e418f82aa26220c5c61f0e79060e48882ce82fb000c8ef4095812a3f8a0bcc44d0005057e00182ce829b000c598410b864e2aca07acc1904ce087c736407b95aa0152039c60b0c063b1a037c141060e05a40b591f905c101b6488928d237e04644dc818b1b4d01ae105919f2042021c17081890b2100ce07a82e5006601ac3c386130be61fbc037907f00d901be019806b0f0e44ac3f8406b80d601bc395806d01ea00cc039815900f60114401810b100901ce0d5806c80df1ff44038701029a1cac037806d01ea0b9417387ed008a1f4a036c15f0f0e1c044038179109601cc036883f06660e6a0bcc807006645843af878902f101ae03580f482bf05e401940f582be00cc3fa809d006603d40bcc2270c2d057e01980f502be17cc42c415f8c2600ca07ac7f50f0e1d74403916101e90536039806d232503d6019809d101901be03780730ffe11944024077820617ac99b4071a53611a4931403380ee1fd403d881500ee057c01987f500d70b943f54033806603d4035838b035e40842a78a6880d700cc07a8a2302824d74019806d00e6288c0388ce319fa050410580f500d612cc0a68d091962205c6768cd305fa20bc2488830829b01b4039807119c63b042598d0b1a1218cc0bc40f58066120c0a4816a806717a407a803302fa0534403417d85764aea0a6c18300de01cc038838b1c0208dc88d806f00e601c41c58e011bf208bc70182ff105620bc4168c6d106500ce07a806f00e600cc2b286d3255e205c0a68849108e20ac422918109221cbc39887610f4645846ed884b103a0a8c8c4414d900e01bc039806d029a217c5448465066e46620a6c80500de01cc036918109221cbc39887050ec21e8c1cd9161066e20b44298ddb23120a8c40f4033806605340bcc86f02fa213a0a6c0f5006605340ac81790307082c170417980e605e44228e431095) (ReplayFast.packedGroup 6 0x391c16b88cf021a2b2a022ca3905ca05cc4a3808b008a183c046804b00d603ec08f82d708ae2a6c323805480d7022c381806b0342287450a8a250da203ba0c7c5850c7905ce00b894701160a1c47f93c0808b251c9e089471de228e475f8947050e01141758ac8808b184c3c28f8f1536011456480ef093a3faa046c9470096183c03a8287151602349e0843b008a063c07787870e2605ca0c7cff3161905fe00b841482e7193453c415582aa012a0b8c7030789058639e804a82bb0d847cf8dc882a70bec7b5412b85e61b640954141802e229a09fc015060e0a8c8df929b197e1f140a281870c9504b615182dd05be083c0a085d0822b0edc02540ef831e012a056c10f038606e43c3874b00fa3bc4958922b21be045476f403d807a043c801858b24061c62045c2ad0079005e2f5804b27e6005c19f80ef06e60db463a4017802e4fcc09685eb067e31ec025808b2156243c62e408b8116324200bd3f30096005c2f58c67067e02b2096c5e90bd6074a093c375009503a61b8804a81af0dac02540ad802e0dcc6324079824e0152032c30906b5005e00b812d00f1005e03c80d7218601942f485eb0a6e14cc00b878b039a02b419f80e9125a07040b840e980ca012c2f485eb13fe282c5028a0701d2280206bc04b0bd604fc06b833f0f69035e09f804b0bd217ac1b580d6827f04b402585e90bd6321c1b68d4880cb08540e6806481170dcc63e40798bd217ac0e98d4880cb022c0328079009617ac0568c2b06e25052056c5e90a6617ac0568c4f027e145c8458c5b18f207dc670413f809617a42f58c8101af0db422a8c8a815b012c2f485eb06d60dc41ba80ad08aa320a056c5e90bd6505a03cc04b191a30bc9f8908b00f1019610a8065025a318c10e8c5280cb04b406880ad00c9022e10a80d704c2022c0968293015b23d4056408ba7e618ac2f485eb09b6022c1148c5081af17ac19f813f0bd217ac47e821500ea23d40e380d6827f312c10f8c5e825b17a43d540d78bd20b442f581cd189205c438e80d700ea03541758c68815b17a4227409ba4c2012a03cc37118f9012e4ed8a5f009601e452e404b813628b4025813f08fe121c5308937093a38ac02a409b815a054c02582f7037a04fa03cc04b090a04fa025c04b0136446c096404b82b20c9c5378a5d02ba012c83f807914c229943fb8429033e296c1bd8dae82bb012c05692a302a7027c521407980f20544096cef9025a012a03cc09b015a17a495d89368097299402a80ad064e026c5378159145a012c52f90d32236120449b8a61171a30c2025c079145a056402a804b064e02b40a993292482057449b89d70206064c698415d80f2026c05690d30006107c472819f078a042c507415394de17ec52e80ad0006107c04d85e902a64aec5308a5b033e124435c8daf0e220de41bd8f8f0fee175c31a4153815a000c30f89d702060cfc0cf8d70827f026c86980ac80f3290c4ed8159130228b417582f70096026c05693571df2299403c8a6b1fbe4abc381841f14c229740cf8bba80f305cc3d08657186a05847f8404b94ce012c3fb898100f22992076c5951da501e64ed857700f202b404f8a2d02fe026c2ff813f051a29aa03ccef913b6012c03c80d98aee1fda03cc04b00f202b404d92af0fee29840568a65013617a4453870314b6067c63b407980f213f4193817f0096276c0568a6b0b2a2cb44c080d9059a054a06cc0ad013628ec1e2810b1e5501e6056809b14760364025807914d6276c076815d034e296c0568003083e0c9c02584fd165a29ac4ed81a916ea2dec2488b8b13b106a653584e703522dcc28d898083534c6c0ac41a7963a2c6458d931b1629057628e89da81db026c95780ac81b3012c03c8a6b13b6026c05685e915de2b9c51d8aeb26364aec574407993b6026c05685e9255e036457480790922229c5754079815a026c95780d915d2276c03c857714ca137c2fb925f06f62b9a06cc9db00f215dc056817f1302299404d92af03b617fc07680d9051a2c6451d8491163501e63fb804b864e29bc0bf8079064e012c27e8bcd1daa408203cc981009629ac0bf84fd02a615f2025c17f064e026c056815d21a601e402540a5851a000c2f480a482bb069c0ae8a42834f26040d3817f09fa290c0568003051a15cc90881fa834f02b4532817f013617a40d3815914b6328c88d92bb14ba298429184910e923e3c83f8ddb1459069e056817f0bd223fc651415d9302069c17b82ad09fa340c0ae41a782fe41fc516417f930229949ab817f14ba270c0568003083e026c2f48d5105d224dc95d8a612776296a0bfc09b223635920a9ca430ade09ec83f82a308861fda04dc15314d6026c52185652545054e2ce809b015a290c4ed93570ac61fdc532856d02a61d7c3ae874d0ee218ec9339375091a067c1d984d30215054e4ed809b26ae158c3fb856d14ca194c77c80c31c12296a07cc23f0a69026e04d80f91302026c05680030fee270c2b08d5114d629940e689db05d209dc49b8153067e067c4ef8e7682a7296c0568003083e113462281591c364d346d9409b825a02b4316815314d6500453289db16e2026c29580550c5a50040e685e9060e18b40bf409b815a000c096815314d626043169401039a29945b8809b0c3e276c2f48055060e05fe1b18e8317323a7496888d08137))))) (q (q (q (ReplayFast.packedGroup 6 0x6e43c482a320fe04ec0ac87f7029a169421c80ee829b1e3c3a287851f1e29c452281ad14e504ee03a8772820b012c01381c3013a06e43c38f9d066a1d2c9158e1d1f3903ae23a80ee804723d401140d3984e03ba011c60f1e6e0414243802301d62e0a011c02326da06e43c3874b01a64a9c9fa903081a7041479b84870c1e03aa011c1050082012c79b9355085e008c62280ef01a605048df87190dca152c946410580223cdc9aa8105023716940774105949a00448608afe81a74a2c82b935500ae0a8c020407b8bc207d201ac33100950036183800d047a0502006c487142205ac35e89bf001a047401a81790a6e0b5403d40358d7a48a40c3400da2722844082801d01a6003404f8dac801b003467084872272445c1ad804b067e087c01a8a7b03ee000201ac00d19c2121c06980030d7a05ac4df821f0c3e04ec753400d8d7a121c0b589bf1422034c001811d2272445c1ad804b067e00342678105006a08540a882f70236187c04082f71c2605dc6808b5b0f5d046e71a82a51e224b8c9bd40d3890e087c013833f0d7a05ac02a853711fa2d6c06991ca8227108c02540eb837a00fa069c487038a017a066cee501dd0196285851500d500360c5835b005e0c7c19092e5023e0034932844d11ee033410d400d889a019400682b306b6445c10d4065a0f600bc116400d8c3e1134006818b06b623dc042400d89961134004818b21860d6c18f883d222e0df40b440098012012c00680650316002476284ab089a0d6c8769117043600242268ec506b6445c25590ed019b187c04240658012113419f400d8c06078c004c14d023644347d5811b1222180c00480eb023a039c00d81ae8013033424380d31fc63eac7aa811b00ca000c0068c1f09b600242d7804b02b6044c0648b0682b7073c4db831903bd046e7aa811b04720d7a08dc15b01a6003400182951f560b3c48880650236012a0adcfab0006034c167891100ca3d547ef81b300960d7c0159083078608ac53b81e524e9046e7d58003059e3d5411582b503a614c2069c00d00064d2a066c00d010f000c79b4065801a073200cc9b70225003600680650032091c0b940199fc6021c03284cd0956123400c8f550b5e003460f80ef0612345408e804b0a62163459e80cd029e46f40848230819b017c6e98235178d021e00c800324c62cc2032c08700ca0032043c00d00322cf401540198032180c0f14019801a0194226823300950036069844d010e006406680d1014e180c0ad835f221a430c0e0835b21da00bc88b800d090e3082006c04b089a307c0a7811b0c3e003208dcc1f01de046c3f481bf0b1a2d6c5e4823e82b7034c025808700321134068823281a7021c00c80d101a60d7c886823a81a7136c2428b8e8033021c110801900063eac7aa90830536060c7ef8cb112320d7c015c1cb0095006604386030032132c320401980961134069801900560d6c1a0818b099e0f242d991f281a7088430185d1040e3d0495f8908810f021c301824101a6190460f84ab0c6d034e11483c301a63d547d58003014e0b3c0ad82a303a7180c7f185070a22074c9ed422981a6021c11440d3810e180c0f180d2847f2234444888118da21fa118c103050626dc446888911020f4c43f40878462021c3168485048608fc7d580030c06484457982ce848f180c2668640847f3f7c19f93e70477012c7aa81cb0473143c7f14233867e062a118c08709963b12116c35b0315021e116804b089a180c043833f20060d7c0c581e3899e1902043c1e3045a021c226860327ce34ec19f804b031643b4025818b0c0607043f48103045e143c10d4087889a05fc043833f0792180c69d822f0b263f8a117c04b0a620d7c159422d83c6000c7d58ec5095608b4054822f152e0b3a117c22f02fe304a117c1e3183e180c76284ab1c8208b653e85d0845739146a741b38006180c0d94229848205344888c1f0c0613640698636844b02dc8cd42238eba1d2c270854124cd005e00b8706827b005c09e41df802e077a10fc017139507d600b81f4843b005c2754217802e0a9a0fdc017277907e600b850883c3005c36a41d3802e2caa0e3c01711c1070600b8c72837b005c8d341b5802e37c20d8c01724f106be00b90e68357005c80441a9802e475a0d3c01710a9068600b90008327005c87e4173802e432a098c01721b502de00b831a811b005c7d8406b802e179a02fc0170c5d01060208947008a012c03580170022170414388ff143217d40d78c3726d901064a38041206201040228173011a415c3c2871b128e170414382150ad628bc02a8a7307d204c2020c04b008a05cc04690570f0e1d2c3c286cd0f1a195c38085ef128e01ac2e08011090e0ccc02f926109f613742e68017050e469c05b8b63076e158c847839d14320be402082b082e7005c022894700d6004402585c1050e307c47f80ef05ca4d5450c8809206213b41ea810d0666017c5fd882714a1023602289470096242c30b87870f1a1c0432b80170b82004424382872516469c8b48a83016e158c2f189cc80d701140258947011a2334522833315c218443c3874b00d5023600b80450b82251c00888ff050d01ae4e084fa808b251c0228b39128e0114571804b00d62cfc22088cf0c1e0b5c22b8d6280d7251c9e08017011a251c0228ae30116122430784151672) (ReplayFast.packedGroup 6 0x7fc008406d80da010405e8603033601c203ad003008d01b603680c30fae0b3c31180748187010405e819b0ef202f42e289a703364c9c3208291267e356a04ec64127563362036c041017a066c00a860b24c64a344a7813c808f1064025401180da004404e8191008e296205ec0bd00822fda05ec04115e2010499f8cc9018602f42b281ab018a2d642df80cf0ad248546b781ff0386031c3fb8b050021031e0e180c7008207849ae40c79dbe2c1477840c5a57e00fa061cc2918e2034467d40bd80821de2046c1cd00960d1496380c91cd500ee046803a8137062c01540418012026c02040bb80ce190204dc0bb017a019c0048011183e03bc3fb84e106f6011c061863d091a117c396874d0135030e0048c1f01de1fdc1bd80110ad2162432980c300d902f660f80ef0012004405e85690b12161403687f706f6194c061c75f0e9a256402540bd8c7e4cd42b0804b0012182403685df183e03bc3fb801109c225643a4875b238e488205dc58513a2019c31f40ad876a012a051c5650de500fe02a804b00c200fa008c011158d0276008820880eb0044062407180220752036c011159d011e008853e808b0044462404180222a0201fc011132900f63059263129e400c15182df035615440388217029d00861ec80ee80230084022801100ea12240de806d0c1e011c01f40118042010483f80410546008408c860f007a00442ed8d19142d004601080410232183c01f8561007a14cc0088559041e038a008c0450042010408c860f007e15840a081cd280a0a8c01e8533002215a40968da31b32234c4c880d51d35022e06380a2808b0044022802100220464778407d80fa289c13d89ee80fb09d413b8b4a807b004401e804480af0fb466d403d854601f401e860f11ea00fa01ec07d0042158401e81cd0282043a01ec60d09d201ac3c58a13031e0de41e781b90f0e1cac00880571ad200f202bc60d09d201ac3c58a13031e15841e781b9002223e40ec8056807b00f4077407d804213a4306806b001e0c8c007820b0369015e3c787450f0a3e3c3c3872b002203bc469845f06f21e2c8a1856925a6301c5d88861182d00f6469845e80672d7402540218042015c03e4021813a1fdc3078021031a415c3c28f8f0f1a195c2f78057007a183c98e939726ea15b48d681f304fa09cc1d1818500660bcc1568e3f011500860568057002206ac01080411cd23bc2056c011156a02b482b878f0e8a004402a8c31153502b602b80ad20ae1e3c3a2801101761e64113896122da054c4a940bb802212544b040ada0ae1e147c785ef007a02b402082ad017a126498e9397235a07cc24d827d04e6080a019c6d7006502b60088ab480af00f40088057015a0bdc04e85ef20ae1e343c286571f1e010415680bb2536169409b80ef0186032c602931d272e4dd48d6849f04e604aa065cd330ada2b12061c01118062bfc5ef40bb801a48a409f409d8022027456440ad813a0044564803d00ae02b405e81f30fed02b62f78057050e06e43c28f8f0f1a195c1568011007a2d1c5a4939726ea46b498e82730195015e02b84870356004447a93c080af005402b8287051a0a1c3078b8080af027405681b9054602ec02b811a8177004456440578f12004402b92eb173a0dec5ef40ad813a004460390570f0e1c4c00a85651746017c3698483151203bc326804a813b03fc0834047a0fe010201ec98d002301040ad81b90f0e1d2c00887f70cba012a013ce0b0095008e199804a8023011c0088023091202b401e804707b203bc2f2809d0022050c0dc87870e9601b401381c324562e7c02b8bb8815b00440a18b51004d027604e8010807b00ec0134023821e070c008814303721e1c3a5813a802300f4008828703720a8c3c387890eba008c27080fd01b62a0a055c72300d5008e3fb80118046158c0239335004641fc008403d804600f405585c1021e06e40e187870e9648ac056907f164902b60238023007a02ac2e0810f038606e43c3874b245602b46fe92f3013a4a6c0778b9f22fe2e9a056cb27013a2ed2055c03d008e008c0558b2703ae050a055c0470da6008a01ec0ab05ee011c05e80230da600f2055ca83008e008c05d80c3044e415c3c7874501562e845d4815301e102ae17b828720ae1e1c3ae8631008e05340b58799020a12346e7879b015a07a4055416b808e0bdc143814d0546089c82b878f0e8a1e1c3ae872b0e964a6c16e813703fe05ac9158dcf27b2070c319810f03d2052454e8fe701dd05ae5cf8ba720d6125407784c3243e256a0a6c63112aa4a6a082cb9f0c722e9a061c047004641fc06140f1974218e45d440c38046004405dcdfd0179011e02385c11706008c2718010808f056c08281b900ea011c05d878905461fdc05e80fd150502ee0dc87870e9603c42e383370175011e0238105172e01d45cd81b90f12008c15180fd20fe2e52023c105152205340ad804701de1fdc03a81b90f0e1d740618a94808f056c151807503721e1c3ae872b0e96008c10a816b02e62f2c270926706f64884023832d03fe080417183d71f2905ce0dc878d0cae1e1c11187f682d7056c15181b90f0e1d2c03a922b1796015c5df415ba0fe008a0a6c1b90f0e1d2c08781c31dda04ee04e8940820b06e43c3874b020a070c915802320fe1fda082c023021e05fc011810f020a)) (q (ReplayFast.packedGroup 6 0x235a035c0f70141009e013806b04ae0142035c03f004e3a8c12b806b00ce00fc0138179078a06ac0e681a517320152035d2c12742102a013c48900de009a028c06b1ea6012c7b24027807e014404a80030912021c7518e4702a205e417b80270d7637943f081290d4a1a6c09c8e0f017609a4050c0391ef1009e01f8179004e021c751848900a2391c0748b5b1ea61c0c46b4095807e3ed40508095060d028601f911b0022009c0bc822f0f8e318400a409398ae03a4061406b81d2035c7a44051807e05e40504027807e1224869803f00a2000c013861d010e3a8c1f9809309d201ac88685248127341c04980a30acd02be9b28115135d028e01f800309120fcc013861d00a2021c7518401223a443429281a701120442028c03f02f20144050c0930789014601f8003004e18741f980871d4606c405084891c8e05e401d8ea701260142050c03f000610042448b6480a301444c94093807e05e4381405180aa3e7c02880cf26ca266a013c03f010e49047cf817902e2009a043c10f007d020654e8afd17b22f741a589b2807300e452b89168073127401c407f923e1244489407795ca09ec58940539e0e03fc07e8f051f3e3c0a028cddd01ae3792026c1031a7100e62488902806700fc00180330cf5006601f8003052a26dc00c80c91c2a00e455840499d1e03fc74c4033806600fc2448086806700cc02483db06b60124244813f00a900ce02683f7006612240508058809b00fc1fb8521009a186c59e8fdf010101360198049009a00fc0018d07043a0b3a026c03f24d6057c01f4049880a18b40848409252a00cc024807f009a47f4049914b0491013601f804d00fe000c05185bb0ce5013601f807f0c5a189c08085bb23f9012601f8049007e102494a804d0c0a00ac0588360809b00ac02681f903f501362048033252a178c03b403397e6121400f804d08120d6c019404d807e2fcc2428003009a014c6b78051078a16ec33d4051807e2fcc029804d1ade09b4201809d0912121400d800300a23f7c48493210f9602bc0708f43021605644a4893d092208646d940e19d8a00fa028c05317e6014400d801d01c202020a1cf6301fe3dd2040c03f0006189416782a30912361c04040e1807e181c30d80e080a300fc024c6210c0a011a019c03f003e01440278049005635bc1e285bb1fbe00ca050c03f0686341c08f860701420adc312413f8bca04fc0a18c6b007e3f7c4db83fb078a00aa0a1c03f0bba188401f85dd0a621b040be413f807e1214226813f02120084a00813c827f00fc242844d28021a4c082813d807e002426d92fd013d04ee787804b1e31041e0108106825b02cc25a412b884e28cc1f4411986f64f0c8c28652821f000c30f830481db02c41ad40e1823e016206dc0e901ae3c2205ec09b017a036a01ac37b00690346781804b1e09033e1a281748187383c7bc845d1edd02be32d812702ad028605b8a36813f03bc26a4097a03e122405d8021019602840b680c319a9023e11b921c806b00d48899167278501d60878f20808b02ec05280d080830384990400f9b8603fc6de400d801e00342b28074801b073400681191d9649dc022800302ce0cfc04780411ced023e30f8e8900830184428400f82320034022809f001e2d9c090804524ee3b2c0e6833f00060c1430f8b9910a23a22007c00d0232011404f80bf02ce0024001800f058a22540ed8307060a091469a861f01d9003e08c800d008a002444c809f017e02bc4009277012e434c04d808f20b613a4007804106122ef2047c56d09c2023c3a5877115d9025e0228009113218b42b1905b0ada138404787490e963e3c3b893811a3e1682047c19f09e90036079812b012e00342438b672272135c067867d060a023c00d812d0c3e04de08e821a825b025c08c8e80812f03cc2438169025604b46f48055258e0034914809705a904b61828487025a05a46f4861f043504b618391390d2e121c0b48189019e0c140018ce4825703cc24381690256062400884728257121c26b8193060d046e72d80d71ca904660bc803e822323940b7410f9e4e11747024107813a03aa082c021013a101a07cc17901f1012e1b3804a81ff0db402540fd86e6012a030c061009503c61a6804a81df116c25b40e388b60f8a06dc47701dd034623c80ee819711ec07740c7829603ba062c46d01dd030e1c280ee817b12a407740bb829203ba052c48301dd027624080ee813711fc0774097823204fa03ac0a5007d01c60088d8a80af002426240418ac6082c1b781fd00ae24fc5d5403d85d62662008c01100e2010401e86030e0611440be401180ea01c401e92352802004494d9263129e058c5f18fe280eb00f40208a28807b00f479b803d0022010432c9327060e16c42db805f0c7e190c23485df03123b3465f403d807a0104473403d807a180c01f403d807a06ac0208075091645b432084ad08d20b7c1558123059e025a03ad16d008200442b2803d103201c40ee804b20060d7c0d58075013502061fb80b709e635aa03ac18123bd01c63b4801080db38dc30f8e5280cf02040254011817a01b42b281ab246a17146588011090212b405d401180da02f40d5900300ea00441fe835f1815004605e806d246a15942de85c50082092c147856920e6066c088900300ce027432082cf053e356c31182e10fee) (q (ReplayFast.packedGroup 6 0x16ec0be4001800e006c00e801f0006294c49585bb000223940d5835f01190006003801f000207dc013401f83e207bc57880310a42003200ec3c500d2007412e8000803b007400f80af26ca08345d2401f93262ecc0ed8af6803b02b408a80c11325006e00e80030036001c0428579016210043bf81ef06c201b4013800103ee05da00ec01b000e064c00f801d00524b1a00ec193003900a600180b108021dfc1ad816100da47f45298176803f064c003801b003e000c2bc840107fe07ac0548257079a058200fc193000e4b1c00ec3c511ae01a200dc00708a2000a003c0090026000c06a8007020600746878009003e00a4518801b1aba1fcc51c4029821a04cc1758096803b000c06a80070012007402a801f80060354003810316c1007644c80bf05d604ac12f812e800f001c00dc00301aa0cfa003c00700d20074243800924ca03340b4818901dd001e0a0801b0006121c0a880d5099e16e400f800701a1007e1ad801f222e01740b7400780060024036806100523b8c78d8007011604cc25081248053012c7708f11075a022a00ec00301aa445c00e83450005006e014801b00d100a600180550012265c2678e331b8a00f43198141093a072402280bb0b561524760401b8006035499f80852726445c66a801b005100f601e81328053000c06a9117149600761ad80da800700a400e8002805302d403180c90299007600e818525a2016200ec063016a0534064808106be00a404d805301e201f41e1801d01ca04c203ec07d12ee042413c8992813703fc773405380c602d40a680c901020d7c0c281cd003a2cd406f80748053018c05a814d019202041af81851e3200a402981cd01be261a029c08106be3c6c04d8052819316ec08740b5810202d2031c081019201a41af801d029a018c2dd85650b5e000c50680e50355018e0408531029900a600e81270051007600e813a80a702040b18ad102c6265c029818504b9014e00081db030a2902007c00100c613fc95440038006058c067814f029a03dc06485dd027e01a42da835f003a107419f8bf70a42341c000803317e612d409181d117a6014c075800f14a60abc07f8997032e3c6a06fc13302c6294c908819d01ea014c4f082eb1435033e04083c5016902be05783c500d1000e0018081827203da001c003029a033c04085af0169033e0a685bb016b0324034408180060534064806906be04ec2da80f7027e020420e833f17ee303401986b516fe2672040cb771a06371a001c16300063cb46c8812d01d204a404086cf016a243406f40b582c6000c7968d91025a04a4486816300063cb46c8812d025203a479880810d9e09a40888577023e05fc0ad820b017502060b192008007000c54e816302b2125456840039e5e067c0d2800102c63e9477380f7027e02044cb81db0005020607b813f033e058c2ca8fa51dce033c0ca8081016a017a040c133032e12441758080816b04cc2ca80a50169065624a8158819f12340b1862d0ac6152407b80cf032a177424e80ea834b06141a7419f86be303407b85df027e155207eced90fe6465417f92588137123424e809b09a903a6096859a8193032406b8f9f024e3c62064c12701d23c3a014cb3500d1007607f80fd1e1100160188029003a0012024c1cd002200e406480488287050c09380d71ed101de247849d157d019615a8064807f1df40904003800601da004c009007d01f6001807c81f303e401f419b80060b0a0cac003065500de001803683274ca401f41918006497401f418f80060652021c003008506365db803e8107020c01f418b800624220c3c00312e50616543803e8307000c12d417f80064d1a02bc057007d05f69ca803e82f3502401f4177800621da0bacccf007d05ce001895082db000c447416b8006220a0b1cfab007d057e98c803e82bb000c76f415b80063d1a0abcf55007d054e7f1803e829f3f7c01f414d8c4e00fa0a5c621007d052630d803e827f181c01f41398c0a00fa099c003149104be0018a468257000c49a412980060a6a092c00311a90486001897e823f000c5a6411180062d2a087c0030529042600189a48203187c01f40f78c4a00fa06fc003169d0356226803e811305bc02f8089238100161088004817702ec170407580064d2a034c0551c7204cc0978bff1e4a358403480df02c241ec8618de900ea034c88b835a812f000c7a1406d807e107c033861f00da012c71a4015812e0052067c003039a035409282951ce5023e05d808f05c1030e019815c8147000c0518054817b000c79b40a380c225fa050c00324e5025600182ce80d705f401f402786be39e40258e76801b0d840b04003804e0cfc01f8095059a009c050810300061144006800900aa05544c38985132e01ac4be812b021a34446f48121274202f204ac03f004e0284081800308a2003402a80951aba018403540a1860a00fc013800308a2121c02a861f059a391c04a8b5b033e2a6204ac027067d01be09883c480d73384013c03f00060c1416680271a0e047c30f84010435009e01f810f007e000c013861d0609009e01f802700060ffc751817900d62fdc090821a80d7014401f800307fe027431181790382039c0358269002201bc07b805480d700fc001862302f2070407383ff013a1904035809501d23d7204ac8410071021e035806f9082) (ReplayFast.packedGroup 5 0x21040788f65005a004446b402d8002011c01081072346046c00a816d01a637a400684011082009c0b9809d110e235c17481ab031d008601080c7003212d2010c09d00be005400e80cb05c215344ae4015a236023c00a401d800217740a583f102ea00840af8019003a095c01a401d804200042ee8175003209a40a583f107ea1c0c0b8894b010d006601e80018002007c151801d0381000600f8019003600cc000911b0092012c006840502e216d4010802d09a9012e00f82a3003a0892024c01f0546006c019801d081a05bc05b8ac28003007c1518c6b000201240258af900a1012e00d803309e100060248579003e0a8c00e801b01660b2c0f6814f0002161c97e800c8093007c00c801b0066041402780511bd2026402589b70072050c8ff81ab0091014694d801e809f006c019840707ba041400f8019023a26dc04f803904d201bc0a1404b803600cc04c84d4808b06ac05e403d8032064201dc01b0802210201ac26900ce003c03b8f6d00963d72016c033027a09a2013cf7901ae3db2009c0270026007400d806a804f0154030807520fe0362009c5770fee007c00984fd0ad215842df802d2422009c03d8558805b004c0bc856909fa00b476886331085004e2b78631002600c60308992805b15848d183610642155a015c019003d000603280008053039c00040278572000200ec1490001006e0808000800f01cc07f800680331c6402b802702ae054c09a81b716de00442bc801b00660414206801d014e062c00c914d04810066000802702ae006c0a981350af2041400e8009006a2dbc15c801123fe006200dc001057204fc013815702a604d40d080e10aa200240bd85790a2209ac0388539037606dc0d18031005a0044071801b018a15742b1810f031e1e0468d8d2d1a5e343406e824d0409009e0048451000200ec01580290202002400883f308020ff488680271d4e043c0448037178100ee015813f007a0fcc1fe803a807b002422840358856054a015c00900220f140048451001a0d7c1ad83db03510076004801c8053015c01f40278002077c0a9401f812a000200ec7cb01c1006e10a80bc801b0004015810100a100060068de925360002007c133030e05ac4af400d800204fc08b40079ebe3db422e8e0c80034f8c0004005814a06aa001c0fd099100060008193000e0f1408580688003006c003801d000201d40a882150da606ac19f8ce100060594971868919e1000e6dd80791ab90006003801b003a007c00081cd06121b4c0d58e910006003455680a50f22004400383b306c22ef42d7800f000a313466a804f258e246c03f88f1006a23ea001ce91001a)))) (q (q (ReplayFast.packedGroup 4 0x52c1fe800d2186027400a817506b600bc3e59321012500860038001027205d4016814b00420044041805b0c5a12d401281070766005420f801d00660d241ad81a9124616fc2b480350046060c9ee81e712f22f5420d8c02806b00540504023802a008c08c815c8067001c000813902ea00b40a580210022020c0c084b5004a041c00a8034805b000400381390032052c00e840b1a0e047401d805480430004003813902ea0f1200cc0150002001c09c814b02ea0ffc2008021005a00340198041003212d401e810680670004003813902961004016800d02ea2fda016c01501d900a600a8001000e04e40ba803680430004003813902960ffc00a840102ea095c00683c500be001c00085ab0a3e0b7a00ac489004205a407d80148043051400ac0150546007a00ac007000204e40a5901f0912007405584011b1e069a003c007000203e2003c35f000e00540008021001a100400c8269004e00e4420802918d5008601083c4800f005400e80010066055c5f98407008e09a4003817122a10086381835f008a1c0c0088015000200cc0c08034800f00cc0618015003a000420292f7000d00560108107002a0274016803d807a02c41c481bd078900f600e840b263e06f40c6402d8042041c8d180d3002a0004006811b008e10046f4800f0336) (ReplayFast.packedGroup 3 0x482005c013131e15a42b68adc800f015400f800701e61acc42040078056001c01880610002007c1518997130a0b7483f81ff0fee15b44c687f30c89001e0bf810f00c200044b78985131a010c3f98ef51f663562000c00700020d6c00e81a9003d000600c800b0316006400a8001000e04e40a58175003a00440418bf7001a046c1fe931f001e02e40838077004d002e0108023000e020c00c80a7002a000409c8175003a2fdc048800d0236148400b818f0426002a011c019014e0004003813902ea15945ac402180320004003813902ea47fc014811a8033007400c80210816000468381368043001c00080210272)) (q (ReplayFast.packedGroup 2 0x40aa898502b23b640088997131a1fcc00284911fd202b44c140039326002c4cb898d0002261462c8001001205644c28ed9000200240ac89850242465439f93650005002e0008007001a25bc4c281211326006c4c687f3001e002c17f833f1c95003e0008146801700044c2800b0b4630e44c1400d85ca) (q (ReplayFast.packedGroup 1 0x28c0ac8199001600140b3804c800705540014007800e05540048987007e00040aa8985131a044c0e3400b82aa01d2004c15500ea0554003803f000b) (ReplayFast.packedGroup 0 0x8155028e01540aa8003131a00140e3803e800b00040aa80070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31753 : (runProg 6 (evenMask 217) (s31753,get4 s31753 0) p31753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h80 h84 h90 h93 h95 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4276 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1044 u29 29),(R (R Z5259 u102 102) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2177,Z5837,Z2177,Z2177⟩,⟨(R u57 Z3034 57),Z7337,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,(R Z4741 u76 76),Z268,Z268⟩,⟨Z1205,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1205,Z1205⟩,⟨(R u126 Z2380 126),Z6634,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7532 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4868 u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z5476 u107 107),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R Z2634 u52 52),(R Z7014 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3672,Z7727,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R (R Z5696 u100 100) u114 114),Z1894,Z1894⟩,⟨Z2851,Z7167,Z2851,Z2851⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4343,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1084 30),Z5295,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2243,Z6046,Z2243,Z2243⟩,⟨(R Z3118 u128 128),(R Z7415 u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4771 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2418,(R Z6891 u28 28),Z2418,Z2418⟩,⟨Z3454,(R Z7578 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4900 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5598 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,(R Z7058 u28 28),Z2661,Z2661⟩,⟨Z3722,(R Z7754 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z783,(R Z5120 u84 84),Z783,Z783⟩,⟨(R u7 Z1984 7),(R (R Z5722 u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7211,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4500 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),(R (R Z5326 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2259,(R Z6294 u80 80),Z2259,Z2259⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z7452 u28 28) u80 80),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1388 u95 95),(R (R (R Z5403 u26 26) u90 90) u114 114),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6925,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,Z7608,Z3522,Z3522⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4945 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5633,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7088,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3760,(R Z7787 u95 95),Z3760,Z3760⟩⟩,⟨⟨Z859,(R (R Z5195 u26 26) u90 90),Z859,Z859⟩,⟨Z2055,(R Z5759 u107 107),Z2055,Z2055⟩,⟨(R Z2928 u128 128),(R Z7252 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4635,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u71 Z1158 71),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6474,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4844 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5434 u107 107),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7689 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z683,(R (R Z5023 u107 107) u114 114),Z683,Z683⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5665 u100 100),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 Z2800 126),(R Z7132 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3806,Z7823,Z3806,Z3806⟩⟩,⟨⟨(R Z942 u3 3),(R Z5213 u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2128 121),(R (R Z5806 u107 107) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,(R Z5265 u102 102),Z1056,Z1056⟩,⟨Z2186,Z5844,Z2186,Z2186⟩,⟨(R u121 Z3055 121),(R Z7375 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z290,(R (R Z4745 u76 76) u114 114),Z290,Z290⟩,⟨Z1217,(R (R Z5375 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u126 Z2393 126),Z6654,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7544 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4874 u76 76) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5484,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5701 u100 100),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2856,(R Z7179 u95 95),Z2856,Z2856⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4423 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1093 30),Z5311,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2247,Z6078,Z2247,Z2247⟩,⟨(R u126 Z3204 126),(R (R Z7421 u52 52) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4776 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,⟨Z3472,(R (R Z7588 u28 28) u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z551 4),(R Z4908 u84 84),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,(R Z5607 u102 102),Z1712,Z1712⟩,⟨Z2665,(R Z7068 u80 80),Z2665,Z2665⟩,⟨Z3733,(R (R Z7761 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R Z5126 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),(R Z5735 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2905,(R Z7217 u28 28),Z2905,Z2905⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4531 u102 102) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2264,(R Z6362 u28 28),Z2264,Z2264⟩,⟨Z3319,(R Z7463 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u95 95),(R (R (R Z5407 u26 26) u90 90) u114 114),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6932 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3547,(R Z7616 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4949 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1765,(R Z5640 u114 114),Z1765,Z1765⟩,⟨Z2748,Z7099,Z2748,Z2748⟩,⟨Z3775,(R Z7801 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5777 u114 114),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u57 Z2940 57),(R Z7256 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4663,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u71 Z1171 71),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2325,(R (R Z6534 u28 28) u95 95),Z2325,Z2325⟩,⟨Z3359,(R Z7502 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4848 u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5446 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2544 121),Z6984,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R (R Z7695 u28 28) u52 52),Z3647,Z3647⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5037,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1823,(R (R Z5673 u100 100) u107 107),Z1823,Z1823⟩,⟨Z2825,Z7145,Z2825,Z2825⟩,⟨Z3823,Z7827,Z3823,Z3823⟩⟩,⟨⟨Z958,Z5237,Z958,Z958⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5811 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7288 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4304 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1067 93),Z5273,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2196,Z5851,Z2196,Z2196⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7393 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4751 u76 76) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1228,(R (R Z5379 u26 26) u90 90),Z1228,Z1228⟩,⟨Z2404,(R Z6694 u52 52),Z2404,Z2404⟩,⟨Z3427,(R Z7550 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4883 u76 76) u114 114),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u1 Z1672 1),Z5505,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z7045,Z2646,Z2646⟩,⟨Z3707,(R Z7745 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z770,(R (R (R Z5084 u26 26) u84 84) u90 90),Z770,Z770⟩,⟨Z1928,(R Z5706 u100 100),Z1928,Z1928⟩,⟨Z2866,(R (R Z7193 u80 80) u95 95),Z2866,Z2866⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,(R (R Z5317 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2251,(R Z6130 u28 28),Z2251,Z2251⟩,⟨Z3211,(R (R Z7442 u52 52) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5395 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6899 u52 52),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3500,(R Z7592 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z561 4),Z4930,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1723,Z5613,Z1723,Z1723⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z7072 u28 28) u80 80),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3739,(R Z7765 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5146 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R (R Z5742 u102 102) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,Z7234,Z2911,Z2911⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4554 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6386,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3326,(R Z7469 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R Z4833 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5411 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2491,(R Z6939 u80 80),Z2491,Z2491⟩,⟨Z3579,(R Z7630 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨(R Z1787 u3 3),(R (R Z5653 u100 100) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2758,(R Z7105 u52 52),Z2758,Z2758⟩,⟨Z3782,Z7809,Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5203 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2086 57),(R Z5793 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7268,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1187,Z1187⟩,⟨Z2336,(R (R Z6562 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3376,Z7517,Z3376,Z3376⟩⟩,⟨⟨Z436,(R (R Z4854 u76 76) u102 102),Z436,Z436⟩,⟨Z1572,(R Z5451 u100 100),Z1572,Z1572⟩,⟨(R u121 Z2551 121),(R Z6993 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z7707,Z3656,Z3656⟩⟩,⟨⟨Z705,(R (R Z5061 u84 84) u100 100),Z705,Z705⟩,⟨(R u4 Z1831 4),(R (R Z5679 u100 100) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2832,(R Z7150 u52 52),Z2832,Z2832⟩,⟨Z3827,Z7837,Z3827,Z3827⟩⟩,⟨⟨(R Z968 u84 84),Z5246,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2163,(R Z5817 u114 114),Z2163,Z2163⟩,⟨(R u57 Z3020 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1078 30),(R Z5282 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨Z3105,(R Z7407 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4761 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1232,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1232,Z1232⟩,⟨Z2409,Z6887,Z2409,Z2409⟩,⟨Z3441,Z7561,Z3441,Z3441⟩⟩,⟨⟨Z531,(R (R Z4893 u76 76) u114 114),Z531,Z531⟩,⟨(R u65 Z1694 65),(R Z5590 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z7051 u52 52),Z2652,Z2652⟩,⟨Z3713,(R Z7750 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z777,(R (R Z5093 u84 84) u107 107),Z777,Z777⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5715 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2875 u103 103),(R (R Z7200 u52 52) u80 80),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4470 u100 100) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1114,Z1114⟩,⟨Z2255,(R Z6194 u28 28),Z2255,Z2255⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7448 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1375,(R (R Z5399 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,⟨Z3512,(R Z7596 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1732,(R (R Z5619 u107 107) u114 114),Z1732,Z1732⟩,⟨Z2719,(R Z7078 u80 80),Z2719,Z2719⟩,⟨Z3756,(R (R Z7774 u52 52) u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z5171 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2044,(R Z5749 u102 102),Z2044,Z2044⟩,⟨Z2920,(R (R Z7248 u28 28) u95 95),Z2920,Z2920⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4599 u107 107) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5351 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6422,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3337,(R Z7479 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5416 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6949 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3611,(R Z7644 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z663,(R Z5001 u100 100),Z663,Z663⟩,⟨(R Z1791 u3 3),(R (R Z5659 u100 100) u102 102),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2767 u125 125),(R Z7126 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3789,(R Z7813 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z921,(R (R Z5207 u26 26) u90 90),Z921,Z921⟩,⟨(R u121 Z2115 121),(R Z5799 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7274,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),Z1197,Z1197⟩,⟨(R Z2345 u125 125),Z6610,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7524 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z462,(R (R Z4862 u76 76) u114 114),Z462,Z462⟩,⟨(R u30 Z1608 30),Z5469,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6999 u28 28) u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7714,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z714 7),(R Z5069 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z5686 u100 100),Z1871,Z1871⟩,⟨Z2838,(R Z7156 u52 52),Z2838,Z2838⟩,⟨Z3831,(R Z7846 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R u4 Z976 4),(R Z5251 u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2169,(R Z5827 u114 114),Z2169,Z2169⟩,⟨(R u57 Z3030 57),(R Z7301 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z5261 u102 102),Z1046,Z1046⟩,⟨Z2180,(R Z5839 u114 114),Z2180,Z2180⟩,⟨(R u121 Z3045 121),Z7347,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z269,(R (R Z4742 u76 76) u107 107),Z269,Z269⟩,⟨Z1207,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1207,Z1207⟩,⟨(R u126 Z2384 126),Z6638,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R (R Z7537 u52 52) u95 95),Z3412,Z3412⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4869 u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5478 u107 107),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2635 u52 52),Z7017,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3674,(R (R Z7733 u28 28) u95 95),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R (R Z5697 u100 100) u114 114),Z1897,Z1897⟩,⟨Z2852,(R Z7168 u52 52),Z2852,Z2852⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1087 30),Z5297,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2244,(R Z6062 u28 28),Z2244,Z2244⟩,⟨(R Z3119 u128 128),(R Z7416 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4772 u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2425,(R Z6892 u95 95),Z2425,Z2425⟩,⟨Z3469,Z7581,Z3469,Z3469⟩⟩,⟨⟨(R Z545 u107 107),(R Z4901 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),(R Z5601 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z7060,Z2662,Z2662⟩,⟨Z3724,(R Z7755 u28 28),Z3724,Z3724⟩⟩,⟨⟨Z811,(R (R Z5121 u84 84) u114 114),Z811,Z811⟩,⟨(R u7 Z1986 7),(R (R Z5732 u102 102) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7212,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4502 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2260,(R (R Z6310 u28 28) u80 80),Z2260,Z2260⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z7454 u80 80) u95 95),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1389 u95 95),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6926,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,Z7609,Z3524,Z3524⟩⟩,⟨⟨Z629,(R (R (R Z4946 u26 26) u90 90) u114 114),Z629,Z629⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5636,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7090,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3761,Z7798,Z3761,Z3761⟩⟩,⟨⟨Z864,(R (R (R Z5196 u26 26) u90 90) u100 100),Z864,Z864⟩,⟨Z2076,Z5766,Z2076,Z2076⟩,⟨(R Z2929 u128 128),(R Z7253 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4639,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u71 Z1161 71),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6486 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4845 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5437 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2515 57),Z6976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,(R Z7690 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z687,(R Z5028 u107 107),Z687,Z687⟩,⟨Z1819,(R Z5669 u100 100),Z1819,Z1819⟩,⟨(R u126 Z2807 126),(R Z7133 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3808,Z7824,Z3808,Z3808⟩⟩,⟨⟨(R Z943 u3 3),Z5215,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2131 u107 107),(R Z5808 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),Z7283,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4295 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u93 Z1058 93),(R Z5266 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2187,Z5846,Z2187,Z2187⟩,⟨(R u121 Z3057 121),Z7378,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z294,(R Z4746 u76 76),Z294,Z294⟩,⟨Z1222,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1222,Z1222⟩,⟨(R Z2396 u102 102),Z6674,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z4875 u76 76) u107 107),Z493,Z493⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨Z2643,Z7026,Z2643,Z2643⟩,⟨Z3690,(R Z7742 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z5702 u100 100),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨Z2860,(R Z7188 u80 80),Z2860,Z2860⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4427 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1099 u54 54),(R (R Z5314 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨(R u126 Z3205 126),(R Z7427 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4777 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5392 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2437,Z6896,Z2437,Z2437⟩,⟨Z3475,(R Z7589 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z553,(R Z4914 u84 84),Z553,Z553⟩,⟨Z1713,(R Z5608 u107 107),Z1713,Z1713⟩,⟨Z2697,(R Z7069 u80 80),Z2697,Z2697⟩,⟨Z3735,(R Z7762 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),(R Z5736 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2907,Z7220,Z2907,Z2907⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4539 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5344 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨Z3321,(R Z7464 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u95 95),(R (R Z5408 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2481,(R Z6933 u80 80),Z2481,Z2481⟩,⟨Z3550,Z7623,Z3550,Z3550⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4950 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1770,Z5644,Z1770,Z1770⟩,⟨Z2749,Z7100,Z2749,Z2749⟩,⟨Z3776,Z7802,Z3776,Z3776⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5200 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5785,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z2945 57),(R Z7261 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z194,Z4666,Z194,Z194⟩,⟨(R u71 Z1174 71),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,(R Z6542 u28 28),Z2330,Z2330⟩,⟨Z3372,(R Z7510 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4849 u76 76) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z5447 u100 100),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6985,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7696 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5041,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u4 Z1825 4),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2826,Z7147,Z2826,Z2826⟩,⟨Z3824,(R Z7828 u52 52),Z3824,Z3824⟩⟩,⟨⟨(R Z964 u84 84),(R Z5238 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5812 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7290 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4306 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,Z5276,Z1072,Z1072⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7398 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1229 u84 84),(R (R Z5380 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2406,Z6884,Z2406,Z2406⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩,⟨⟨(R Z515 u3 3),(R Z4884 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u1 Z1675 1),Z5507,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,Z7046,Z2647,Z2647⟩,⟨Z3708,(R (R Z7746 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z771,(R (R (R Z5085 u26 26) u84 84) u90 90),Z771,Z771⟩,⟨Z1931,(R Z5710 u102 102),Z1931,Z1931⟩,⟨Z2869,(R Z7195 u80 80),Z2869,Z2869⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1108,Z1108⟩,⟨Z2252,Z6138,Z2252,Z2252⟩,⟨Z3231,(R (R (R Z7444 u28 28) u80 80) u95 95),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z5396 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2451 u103 103),Z6900,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3501,(R Z7593 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4937 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1724,Z5614,Z1724,Z1724⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7074 u80 80),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3750,(R (R Z7768 u28 28) u52 52),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5158 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z5744 u102 102),Z2030,Z2030⟩,⟨Z2914,Z7240,Z2914,Z2914⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5348 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6394 u52 52),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3327,(R Z7470 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4835 u76 76),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5413 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2501 u128 128),(R Z6940 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3606,(R Z7632 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z653,(R Z4985 u114 114),Z653,Z653⟩,⟨(R Z1788 u3 3),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2761,Z7120,Z2761,Z2761⟩,⟨Z3784,(R Z7810 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5204 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u57 Z2089 57),(R Z5794 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z7269,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4711,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1189,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1189,Z1189⟩,⟨Z2339,(R Z6566 u28 28),Z2339,Z2339⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R Z4856 u76 76) u102 102),Z440,Z440⟩,⟨(R Z1574 u29 29),(R Z5453 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2556 u114 114),(R Z6994 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3658,Z7708,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5064 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1833 4),(R Z5680 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2833,Z7153,Z2833,Z2833⟩,⟨Z3828,(R Z7838 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z969,(R (R Z5247 u100 100) u102 102),Z969,Z969⟩,⟨Z2164,Z5818,Z2164,Z2164⟩,⟨(R u57 Z3021 57),(R (R Z7298 u80 80) u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4323 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5284 u107 107),Z1079,Z1079⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨Z3106,(R (R Z7409 u52 52) u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4765 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1233 u84 84),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2411,Z6888,Z2411,Z2411⟩,⟨Z3443,(R Z7564 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z540 u76 76),(R Z4894 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5591 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z7053 u80 80),Z2657,Z2657⟩,⟨Z3716,(R Z7751 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z779,(R Z5095 u84 84),Z779,Z779⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5716 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u103 103),Z7202,(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4478 u100 100) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z5323 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2256,Z6202,Z2256,Z2256⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7449 u28 28) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R (R Z5400 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2461,Z6919,Z2461,Z2461⟩,⟨Z3517,(R (R Z7603 u52 52) u95 95),Z3517,Z3517⟩⟩,⟨⟨Z621,(R (R Z4942 u26 26) u90 90),Z621,Z621⟩,⟨Z1734,(R Z5621 u107 107),Z1734,Z1734⟩,⟨Z2731,(R (R Z7080 u52 52) u80 80),Z2731,Z2731⟩,⟨Z3757,(R Z7777 u95 95),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z853 65),(R Z5177 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2047,(R Z5750 u102 102),Z2047,Z2047⟩,⟨Z2923,(R Z7249 u28 28),Z2923,Z2923⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4607 u107 107),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3339,(R (R Z7481 u52 52) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1490 93),(R (R Z5417 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6957 u52 52),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3613,(R (R Z7650 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u30 Z664 30),(R Z5008 u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5661 u100 100) u102 102),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2769 u125 125),(R (R Z7128 u28 28) u95 95),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3801,Z7814,Z3801,Z3801⟩⟩,⟨⟨Z926,(R Z5210 u100 100),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z5800 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1200,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1200,Z1200⟩,⟨(R Z2346 u125 125),Z6614,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7526 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z473,(R Z4863 u76 76),Z473,Z473⟩,⟨(R u30 Z1609 30),(R Z5473 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7002 u95 95),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3668,(R Z7716 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z716 7),(R Z5072 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z5689 u100 100),Z1879,Z1879⟩,⟨Z2842,Z7159,Z2842,Z2842⟩,⟨Z3833,(R Z7849 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5252 u100 100) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2171,Z5831,Z2171,Z2171⟩,⟨(R u57 Z3031 57),(R Z7302 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4270 u26 26) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4283 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u29 29),(R (R Z5262 u102 102) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2183,(R Z5840 u114 114),Z2183,Z2183⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4743 u76 76),Z270,Z270⟩,⟨Z1210,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1210,Z1210⟩,⟨(R u126 Z2386 126),Z6642,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,Z7539,Z3413,Z3413⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4870 u76 76) u107 107) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z5479 u107 107),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R Z2637 u52 52),Z7018,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3675,(R (R Z7734 u28 28) u95 95),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1914,(R Z5698 u100 100),Z1914,Z1914⟩,⟨Z2853,(R Z7170 u52 52),Z2853,Z2853⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5300 u114 114),Z1088,Z1088⟩,⟨Z2245,Z6070,Z2245,Z2245⟩,⟨(R Z3120 u128 128),(R Z7418 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4773 u76 76) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2427,Z6893,Z2427,Z2427⟩,⟨Z3470,Z7584,Z3470,Z3470⟩⟩,⟨⟨Z547,(R Z4903 u76 76),Z547,Z547⟩,⟨(R u65 Z1704 65),(R Z5604 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z7063,Z2663,Z2663⟩,⟨Z3725,(R Z7759 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R Z5122 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z5733 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7213 u52 52),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4523 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5341 u26 26) u90 90) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,(R Z6318 u80 80),Z2261,Z2261⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7461 u80 80),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1390 u95 95),(R (R (R Z5405 u26 26) u90 90) u114 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6927,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3530,Z7613,Z3530,Z3530⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4947 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5637,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7091,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3762,Z7799,Z3762,Z3762⟩⟩,⟨⟨Z868,(R (R (R Z5197 u26 26) u90 90) u102 102),Z868,Z868⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5768 u114 114),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2930 u128 128),(R Z7254 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4647,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6502,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7497,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4846 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5442,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2516 57),(R Z6980 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,(R Z7692 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z696,Z5029,Z696,Z696⟩,⟨Z1820,(R Z5670 u100 100),Z1820,Z1820⟩,⟨(R u126 Z2813 126),(R Z7140 u95 95),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3818,(R Z7825 u52 52),Z3818,Z3818⟩⟩,⟨⟨Z954,(R Z5235 u100 100),Z954,Z954⟩,⟨Z2136,(R Z5809 u107 107),Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z7285 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4299 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1060 93),(R Z5267 u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2188,Z5849,Z2188,Z2188⟩,⟨(R u121 Z3059 121),(R Z7381 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4747 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1223,(R (R Z5377 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2401,(R Z6682 u52 52),Z2401,Z2401⟩,⟨Z3424,Z7548,Z3424,Z3424⟩⟩,⟨⟨Z503,(R Z4876 u76 76),Z503,Z503⟩,⟨(R u1 Z1663 1),(R Z5498 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z7038 u80 80),Z2644,Z2644⟩,⟨Z3691,(R Z7743 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z761,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),Z761,Z761⟩,⟨(R Z1923 u103 103),(R Z5704 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2862,(R Z7189 u80 80),Z2862,Z2862⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4431,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1103,Z1103⟩,⟨Z2249,Z6090,Z2249,Z2249⟩,⟨(R u126 Z3207 126),(R Z7436 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4781 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5393 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2443,Z6897,Z2443,Z2443⟩,⟨Z3489,(R Z7590 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4921 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1718,Z5610,Z1718,Z1718⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7070 u80 80),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3737,(R Z7763 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5134 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),(R Z5737 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z7223,Z2908,Z2908⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4543 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2280,Z6374,Z2280,Z2280⟩,⟨Z3322,(R Z7465 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4829 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R (R Z5409 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2482,(R (R Z6936 u28 28) u80 80),Z2482,Z2482⟩,⟨Z3572,(R Z7625 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4951 u26 26) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1773,Z5647,Z1773,Z1773⟩,⟨Z2755,Z7102,Z2755,Z2755⟩,⟨Z3778,(R Z7806 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5201 u26 26) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5790 u107 107) u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z7265,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1182,Z1182⟩,⟨Z2332,(R Z6550 u28 28),Z2332,Z2332⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,(R Z5449 u100 100),Z1562,Z1562⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7698 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R Z703 u94 94),Z5053,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u4 Z1827 4),(R (R Z5676 u100 100) u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2827,Z7148,Z2827,Z2827⟩,⟨Z3825,(R Z7830 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R Z966 u84 84),Z5240,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5813 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z7293 u80 80),Z3018,Z3018⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4307 u26 26) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1076,(R (R Z5279 u107 107) u114 114),Z1076,Z1076⟩,⟨Z2204,(R Z5858 u114 114),Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7400 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4755 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1230 u84 84),(R (R Z5381 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2407,Z6885,Z2407,Z2407⟩,⟨Z3430,Z7557,Z3430,Z3430⟩⟩,⟨⟨(R Z518 u3 3),(R Z4886 u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u65 Z1689 65),(R (R Z5587 u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z7048,Z2648,Z2648⟩,⟨Z3710,(R Z7747 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z774,(R (R (R Z5086 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨Z1937,(R Z5713 u102 102),Z1937,Z1937⟩,⟨(R Z2872 u103 103),(R Z7197 u80 80),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4459,Z35,Z35⟩,⟨Z1109,(R (R Z5319 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2253,Z6142,Z2253,Z2253⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7445 u28 28) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1369,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1369,Z1369⟩,⟨(R (R Z2452 u103 103) u107 107),Z6910,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4939 u26 26) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7075 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3753,(R Z7769 u95 95),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5161 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,(R Z5747 u102 102),Z2041,Z2041⟩,⟨Z2916,Z7241,Z2916,Z2916⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5349 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6410 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3328,(R (R Z7472 u52 52) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4837 u76 76),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5414 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6941 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3609,(R Z7633 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z654,Z4986,Z654,Z654⟩,⟨(R Z1789 u3 3),(R (R Z5655 u100 100) u102 102),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2764,Z7121,Z2764,Z2764⟩,⟨Z3786,Z7811,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5205 u26 26) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2095 57),(R (R Z5796 u107 107) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),(R Z7270 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4727,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1193,Z1193⟩,⟨(R Z2342 u125 125),Z6602,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R Z7520 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z453,(R (R Z4859 u76 76) u107 107),Z453,Z453⟩,⟨Z1578,(R Z5457 u102 102),Z1578,Z1578⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,(R Z7710 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),(R Z5066 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1836 4),(R Z5683 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2834,Z7154,Z2834,Z2834⟩,⟨Z3829,Z7843,Z3829,Z3829⟩⟩,⟨⟨Z971,(R (R Z5249 u100 100) u107 107),Z971,Z971⟩,⟨Z2166,Z5821,Z2166,Z2166⟩,⟨(R u57 Z3022 57),(R Z7299 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4327 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1081 30),(R Z5292 u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨Z3107,(R Z7412 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4766 u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,⟨Z3445,(R Z7566 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4896 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5594 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z7054,Z2658,Z2658⟩,⟨Z3718,(R (R Z7752 u28 28) u52 52),Z3718,Z3718⟩⟩,⟨⟨Z780,(R Z5097 u84 84),Z780,Z780⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5719 u102 102) u107 107) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z7204,Z2878,Z2878⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4486 u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,(R (R Z5324 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2257,Z6206,Z2257,Z2257⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7450 u28 28) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R (R Z5401 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2463,(R Z6922 u28 28),Z2463,Z2463⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1735,(R Z5622 u107 107),Z1735,Z1735⟩,⟨Z2735,Z7082,Z2735,Z2735⟩,⟨Z3758,(R Z7778 u95 95),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),(R Z5191 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2052,(R Z5754 u107 107),Z2052,Z2052⟩,⟨(R Z2925 u128 128),(R Z7250 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4619 u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u7 Z1148 7),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6434,Z2310,Z2310⟩,⟨Z3341,(R Z7483 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4842 u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5431 u100 100),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩,⟨⟨(R u30 Z666 30),(R Z5011 u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5662 u100 100) u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2770 u125 125),(R Z7129 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3803,(R Z7815 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R Z938 u3 3),(R Z5211 u102 102),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2119 121),(R Z5801 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z7276 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4736 u76 76),Z247,Z247⟩,⟨Z1201,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1201,Z1201⟩,⟨(R Z2347 u125 125),(R Z6622 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7527 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z484,(R Z4864 u76 76),Z484,Z484⟩,⟨Z1614,(R Z5474 u107 107),Z1614,Z1614⟩,⟨Z2613,(R Z7003 u95 95),Z2613,Z2613⟩,⟨Z3670,Z7723,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,(R Z5691 u100 100),Z1885,Z1885⟩,⟨Z2848,Z7163,Z2848,Z2848⟩,⟨Z3835,(R Z7852 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5257 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2173,Z5833,Z2173,Z2173⟩,⟨(R u57 Z3032 57),(R Z7303 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1054 93),(R Z5264 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2185,(R Z5842 u114 114),Z2185,Z2185⟩,⟨(R u121 Z3048 121),(R Z7365 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R Z4744 u76 76),Z287,Z287⟩,⟨Z1212,(R (R Z5374 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u126 Z2390 126),(R Z6646 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7542,Z3415,Z3415⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4872 u76 76) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z5482 u114 114),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,⟨Z2640,(R Z7020 u52 52),Z2640,Z2640⟩,⟨Z3677,(R (R Z7737 u28 28) u95 95),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5699 u100 100),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2855,(R Z7173 u80 80),Z2855,Z2855⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4422 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1090 30),Z5304,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2246,Z6074,Z2246,Z2246⟩,⟨(R Z3123 u128 128),(R Z7419 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4775 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5390 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2430,Z6894,Z2430,Z2430⟩,⟨Z3471,(R Z7586 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1706,(R Z5605 u102 102),Z1706,Z1706⟩,⟨Z2664,Z7064,Z2664,Z2664⟩,⟨Z3729,(R Z7760 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R Z5123 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),(R Z5734 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7216,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4527 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R (R Z5342 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2262,(R Z6322 u80 80),Z2262,Z2262⟩,⟨Z3318,(R Z7462 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1391,Z1391⟩,⟨(R Z2479 u64 64),Z6928,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,Z7614,Z3545,Z3545⟩⟩,⟨⟨Z632,(R (R Z4948 u26 26) u90 90),Z632,Z632⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5639 u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩,⟨⟨Z877,(R (R Z5198 u26 26) u90 90),Z877,Z877⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5772,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u57 Z2939 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4659,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u71 Z1167 71),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,Z6518,Z2323,Z2323⟩,⟨Z3357,(R Z7499 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4847 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5443 u100 100) u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6982 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7693 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5035,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u4 Z1822 4),(R Z5671 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7141 u95 95),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3821,Z7826,Z3821,Z3821⟩⟩,⟨⟨Z956,(R Z5236 u102 102),Z956,Z956⟩,⟨Z2151,(R Z5810 u107 107),Z2151,Z2151⟩,⟨(R (R u121 Z2964 121) u125 125),Z7287,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4303 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1064 93),(R Z5268 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2194,Z5850,Z2194,Z2194⟩,⟨Z3071,(R Z7390 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z296 u102 102),(R Z4750 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1224,(R (R Z5378 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2402,Z6686,Z2402,Z2402⟩,⟨Z3425,Z7549,Z3425,Z3425⟩⟩,⟨⟨Z509,(R Z4882 u76 76),Z509,Z509⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R Z7043 u28 28),Z2645,Z2645⟩,⟨Z3696,(R Z7744 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z765,(R (R (R Z5083 u26 26) u84 84) u90 90),Z765,Z765⟩,⟨Z1925,(R Z5705 u100 100),Z1925,Z1925⟩,⟨Z2864,(R (R Z7192 u28 28) u80 80),Z2864,Z2864⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1105,Z1105⟩,⟨Z2250,(R Z6094 u52 52),Z2250,Z2250⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7437 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4783 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5394 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2448 u103 103) u107 107),Z6898,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z557 4),Z4924,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1720,Z5612,Z1720,Z1720⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7071 u80 80),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3738,(R (R Z7764 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5141 u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R (R Z5741 u102 102) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,Z7230,Z2910,Z2910⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4551 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6382,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3323,(R (R Z7466 u52 52) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4832 u76 76) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2485,(R Z6938 u80 80),Z2485,Z2485⟩,⟨Z3575,Z7627,Z3575,Z3575⟩⟩,⟨⟨Z647,(R Z4979 u100 100),Z647,Z647⟩,⟨Z1779,Z5651,Z1779,Z1779⟩,⟨Z2757,Z7103,Z2757,Z2757⟩,⟨Z3780,Z7808,Z3780,Z3780⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5202 u26 26) u90 90) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2083,(R Z5791 u107 107),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4671,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1183,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1183,Z1183⟩,⟨Z2334,(R Z6554 u28 28),Z2334,Z2334⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4852 u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1571,(R Z5450 u100 100),Z1571,Z1571⟩,⟨(R u121 Z2550 121),(R Z6990 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,Z7705,Z3653,Z3653⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1829,(R (R Z5678 u100 100) u107 107),Z1829,Z1829⟩,⟨Z2830,Z7149,Z2830,Z2830⟩,⟨Z3826,(R Z7835 u52 52),Z3826,Z3826⟩⟩,⟨⟨(R Z967 u84 84),Z5242,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5816 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7294 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4311 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z5281 u107 107),Z1077,Z1077⟩,⟨Z2207,(R Z5861 u114 114),Z2207,Z2207⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7404 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2408,(R Z6886 u80 80),Z2408,Z2408⟩,⟨Z3439,(R Z7559 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R Z519 u3 3),(R Z4888 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1692 65),(R Z5588 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7049,Z2649,Z2649⟩,⟨Z3712,(R Z7749 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z776,(R (R (R Z5087 u26 26) u84 84) u90 90),Z776,Z776⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5714 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2874 u103 103),(R Z7198 u80 80),(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4467,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1112,(R (R Z5320 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7446 u28 28) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z334,Z334⟩,⟨Z1370,(R (R Z5398 u26 26) u90 90),Z1370,Z1370⟩,⟨(R (R Z2453 u103 103) u107 107),Z6913,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3505,(R (R Z7595 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R (R Z4940 u26 26) u90 90) u100 100),Z599,Z599⟩,⟨Z1729,Z5616,Z1729,Z1729⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z7077 u80 80),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3754,(R Z7773 u95 95),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5162 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2042,(R Z5748 u102 102),Z2042,Z2042⟩,⟨Z2917,Z7244,Z2917,Z2917⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6418,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3335,(R Z7475 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5415 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6942 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3610,(R Z7641 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z657,Z4990,Z657,Z657⟩,⟨(R Z1790 u3 3),(R (R Z5656 u100 100) u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2766 u125 125),Z7124,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3787,Z7812,Z3787,Z3787⟩⟩,⟨⟨Z917,(R (R Z5206 u26 26) u90 90),Z917,Z917⟩,⟨(R u57 Z2102 57),(R Z5797 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),Z7273,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1195,Z1195⟩,⟨(R Z2344 u125 125),Z6606,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7523 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z461 u26 26),(R Z4861 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1606,(R Z5461 u102 102),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7713,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),(R Z5068 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1839 u52 52),(R Z5684 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2836,Z7155,Z2836,Z2836⟩,⟨Z3830,(R Z7844 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u4 Z973 4),(R Z5250 u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2167,Z5822,Z2167,Z2167⟩,⟨(R u57 Z3029 57),(R Z7300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4331,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5293,Z1082,Z1082⟩,⟨Z2242,(R Z6042 u80 80),Z2242,Z2242⟩,⟨Z3117,(R (R Z7413 u28 28) u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2417,Z6890,Z2417,Z2417⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4897 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5596 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z7055,Z2660,Z2660⟩,⟨Z3719,(R Z7753 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z782,(R (R Z5118 u84 84) u107 107),Z782,Z782⟩,⟨(R u7 Z1981 7),(R (R Z5721 u102 102) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z7207,Z2888,Z2888⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4499 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R (R Z5325 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2258,(R Z6254 u28 28),Z2258,Z2258⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z7451 u28 28) u52 52) u80 80),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,(R (R Z5402 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2472,Z6924,Z2472,Z2472⟩,⟨Z3521,Z7607,Z3521,Z3521⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4944 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5632 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2738,Z7087,Z2738,Z2738⟩,⟨Z3759,(R (R Z7780 u52 52) u95 95),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5193 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,(R Z5757 u107 107),Z2053,Z2053⟩,⟨(R Z2926 u128 128),(R Z7251 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4623,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6462,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,(R (R Z7486 u52 52) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5433,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7668,Z3633,Z3633⟩⟩,⟨⟨(R Z674 u46 46),(R Z5022 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5663 u100 100) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2771 u125 125),(R Z7130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3805,(R Z7821 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R Z940 u3 3),Z5212,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2126 121),(R (R Z5803 u107 107) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z7279,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z4740 u76 76) u102 102),Z267,Z267⟩,⟨Z1203,(R (R (R Z5370 u26 26) u90 90) u102 102),Z1203,Z1203⟩,⟨(R u126 Z2377 126),Z6626,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z7529 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4866 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1620 30),(R (R Z5475 u107 107) u114 114),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2632,Z7009,Z2632,Z2632⟩,⟨Z3671,(R Z7725 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z5692 u100 100),Z1893,Z1893⟩,⟨Z2850,(R Z7165 u52 52),Z2850,Z2850⟩,Z3837⟩,⟨⟨Z1023,(R Z5258 u102 102),Z1023,Z1023⟩,⟨Z2175,Z5834,Z2175,Z2175⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31753 ok31753)
