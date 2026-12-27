import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131956697071716) (lf 90117) (lf 90117)) (node (lf 125358017413317) (lf 96761721258016) (lf 125358017413317) (lf 125358017413317)) (lf 131957436235982) (lf 117653516222492)) (node (node (lf 9731940489) (lf 137999849668640) (lf 9731940489) (lf 9731940489)) (node (lf 1513271053890715664) (lf 8191327254005001420868) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 2105595) (lf 8265006130714777223212)) (node (node (lf 10846892702916925472774) (lf 630578716770140168) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 123710025162911) (lf 3457325) (lf 112163071557696)) (node (node (lf 105564995944592) (lf 1071933684510670860) (lf 105564995944592) (lf 105564995944592)) (lf 62129454243881) (lf 3441021) (lf 123158993305676))) (node (node (node (lf 73735) (lf 137997836304392) (lf 73735) (lf 73735)) (node (lf 58829979607107) (lf 107763280150566) (lf 58829979607107) (lf 58829979607107)) (lf 1153054011731804336) (lf 1117015860944044060)) (node (node (lf 32437539397651) (lf 137999849930790) (lf 32437539397651) (lf 32437539397651)) (lf 52232641372183) (lf 3252619) (lf 11543412780)) (node (node (lf 90067113590792198824411146) (lf 7231871349203642138632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 140752589668572) (lf 3260743) (lf 1053954476413370444)) (node (node (lf 4094124077) (lf 6494019608349008805910) (lf 4094124077) (lf 4094124077)) (lf 1117024664621465828) (lf 737287) (lf 15033172052))) (node (node (node (lf 614411) (lf 792710508083281932) (lf 614411) (lf 614411)) (node (lf 5167947789) (lf 972870983906541610) (lf 5167947789) (lf 5167947789)) (lf 991349) (lf 131954818023464)) (node (node (lf 2214846487) (lf 16845766704) (lf 2214846487) (lf 2214846487)) (lf 14564384969) (lf 3326221) (lf 105559156588602)) (node (node (lf 11611234445) (lf 8191327221019652587528) (lf 11611234445) (lf 11611234445)) (lf 1876069) (lf 3391835) (lf 1638490)) (node (node (lf 1441187619047702560) (lf 972859988790263830) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7315742797) (lf 1026915279751708700) (lf 9150593984532266614870))) (node (node (node (lf 1695889) (lf 1130522263792844822) (lf 1695889) (lf 1695889)) (node (lf 909391) (lf 13153910852) (lf 909391) (lf 909391)) (lf 1693419988130267224) (lf 1080989262411497512)) (node (node (lf 87046201075363972919820304) (lf 1130514569895690302) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 6241869909) (lf 3178785) (lf 14362001466)) (node (node (lf 35737416622121) (lf 9395503116) (lf 35737416622121) (lf 35737416622121)) (lf 128108608643239) (lf 3408241) (lf 112156226519116)) (node (node (lf 15235326147) (lf 13556596762) (lf 15235326147) (lf 15235326147)) (lf 15906480301) (lf 1116998268757737500) (lf 15704342618)))) (node (node (node (node (lf 155659) (lf 9150666050922397696102) (lf 155659) (lf 155659)) (node (lf 128107668906181) (lf 107756837699616) (lf 128107668906181) (lf 128107668906181)) (lf 7584210993) (lf 128649974677532)) (node (node (lf 1812127763) (lf 138001460477984) (lf 1812127763) (lf 1812127763)) (node (lf 6107619411) (lf 999917870841004102) (lf 6107619411) (lf 6107619411)) (lf 2105565) (lf 9150449846254446313516)) (node (node (lf 10847144907794593103878) (lf 7453115184498247565320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123160269275294) (lf 3277119) (lf 117660629778496)) (node (node (lf 12819161239) (lf 8781623033578455236620) (lf 12819161239) (lf 12819161239)) (lf 66527500738601) (lf 229387) (lf 125358016593996))) (node (node (node (lf 1122439) (lf 1130500272620437512) (lf 1122439) (lf 1122439)) (node (lf 113813212455107) (lf 122056931524646) (lf 113813212455107) (lf 113813212455107)) (lf 974931) (lf 16643981340)) (node (node (lf 50031738707987) (lf 1130500274902138922) (lf 50031738707987) (lf 50031738707987)) (lf 999917878962176150) (lf 3449251) (lf 11543461932)) (node (node (lf 129204227498147) (lf 93467615510536) (lf 129204227498147) (lf 129204227498147)) (lf 6913040483) (lf 3178833) (lf 13422510164)) (node (node (lf 4094009373) (lf 792716002487304214) (lf 4094009373) (lf 4094009373)) (lf 1117024664621449416) (lf 15033171979) (lf 1080992560946430036))) (node (node (node (lf 81000833945388945089052676) (lf 1130514566540247052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 112713566560397) (lf 118759067680816) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 1080976068271767592)) (node (node (lf 4228112411) (lf 1130525564072607792) (lf 4228112411) (lf 4228112411)) (lf 16711885001) (lf 3260687) (lf 12885426234)) (node (node (lf 1062946280693907596) (lf 6493929530858903093260) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 13134604257418583777348) (lf 3318163) (lf 1035953272043389028)) (node (node (lf 140750441922736) (lf 8781623039076013375510) (lf 140750441922736) (lf 140750441922736)) (lf 7584194605) (lf 11543085084) (lf 8855491115348650704982))) (node (node (node (lf 113260302041222) (lf 16844587034) (lf 113260302041222) (lf 113260302041222)) (node (lf 6375989319) (lf 14496235590) (lf 6375989319) (lf 6375989319)) (lf 140754200477912) (lf 1117019159478976552)) (node (node (lf 3422904355) (lf 1130534361105285182) (lf 3422904355) (lf 3422904355)) (lf 6510321741) (lf 3162407) (lf 15033172026)) (node (node (lf 62125695672361) (lf 972854491231813644) (lf 62125695672361) (lf 62125695672361)) (lf 131407143526567) (lf 3252619) (lf 1080976068271833164)) (node (node (lf 1613893) (lf 111055641034778) (lf 1613893) (lf 1613893)) (lf 62129856897071) (lf 13422510108) (lf 126458870415456)))) (node (node (node (node (lf 548899) (lf 131957099724906) (lf 548899) (lf 548899)) (node (lf 127557845983428) (lf 1071964470836232224) (lf 127557845983428) (lf 127557845983428)) (lf 132507192107185) (lf 117653784674332)) (node (node (lf 1252047977422446598) (lf 138004279394336) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12544308438262711230546) (lf 8560289168072744091736) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17249018081) (lf 1117002670294368300)) (node (node (lf 57727649128487) (lf 82472499068936) (lf 57727649128487) (lf 57727649128487)) (lf 6510338137) (lf 3522881) (lf 125357211287616)) (node (node (lf 16510337190) (lf 747680004065984534) (lf 16510337190) (lf 16510337190)) (lf 128108608659657) (lf 128649974464519) (lf 131955086458956))) (node (node (node (lf 1188959098322862084) (lf 1130514566271811592) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053955576194228418) (lf 792726997603581994) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 111830139851395718072385586) (lf 6040272936)) (node (node (lf 85232590957989897410068490) (lf 138000118366250) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1777753) (lf 3211529) (lf 123156845821996)) (node (node (lf 15704875170) (lf 107761266884616) (lf 15704875170) (lf 15704875170)) (lf 15772459235) (lf 3342673) (lf 136352864600148)) (node (node (lf 11732417495893935505438) (lf 10066903062) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 131407411765419) (lf 16643981323) (lf 16107044948))) (node (node (node (lf 13691388045) (lf 137998775877654) (lf 13691388045) (lf 13691388045)) (node (lf 990904631520952460) (lf 7969876242132420296752) (lf 990904631520952460) (lf 990904631520952460)) (lf 2040055) (lf 688168)) (node (node (lf 12819095703) (lf 2056262) (lf 12819095703) (lf 12819095703)) (lf 52232909905947) (lf 3211543) (lf 1638458)) (node (node (lf 7449485359) (lf 7969669056758351577100) (lf 7449485359) (lf 7449485359)) (lf 1062977070778040516) (lf 3424613) (lf 1080990367828803686)) (node (node (lf 1597507) (lf 4697882650) (lf 1597507) (lf 1597507)) (lf 16175177963) (lf 125351036928028) (lf 136353804124246))) (node (node (node (lf 3288473613) (lf 2056218) (lf 3288473613) (lf 3288473613)) (node (lf 16040714443) (lf 127556905664586) (lf 16040714443) (lf 16040714443)) (lf 1007723) (lf 16643981352)) (node (node (lf 1859747) (lf 138003608223814) (lf 1859747) (lf 1859747)) (lf 6241755165) (lf 3326247) (lf 15435874362)) (node (node (lf 91880723694654925561987088) (lf 7231871351402665394188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1108013067185963174) (lf 3473785) (lf 8412679180088710447180)) (node (node (lf 112713432342723) (lf 1044953867785797658) (lf 112713432342723) (lf 112713432342723)) (lf 13503516619794991923246) (lf 112155823800348) (lf 136354475212896)))) (node (node (node (node (lf 13020446854) (lf 137999850315814) (lf 13020446854) (lf 13020446854)) (node (lf 127557845983368) (lf 1044953867785797664) (lf 127557845983368) (lf 127557845983368)) (lf 1153054011731837160) (lf 14362001436)) (node (node (lf 1237129) (lf 11141029926) (lf 1237129) (lf 1237129)) (lf 52232775720983) (lf 17248821441) (lf 112161729380396)) (node (node (lf 1333122667527872520) (lf 747672307484590088) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 12986944728738600517664) (lf 3342661) (lf 136352327729216)) (node (node (lf 33539064422427) (lf 972859988789952534) (lf 33539064422427) (lf 33539064422427)) (lf 136905372803301) (lf 1106004) (lf 14362001492))) (node (node (node (lf 109960827576454) (lf 1130534357481406472) (lf 109960827576454) (lf 109960827576454)) (node (lf 1679437) (lf 111062083518506) (lf 1679437) (lf 1679437)) (lf 2056419) (lf 117661166649384)) (node (node (lf 10478164998020239958042) (lf 1130531061228175402) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 66526963769429) (lf 3326217) (lf 128654404042796)) (node (node (lf 11068532865974057410602) (lf 127552476479496) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 15504007363) (lf 3473749) (lf 1080981571735781462)) (node (node (lf 12886466718) (lf 7969876227838769135638) (lf 12886466718) (lf 12886466718)) (lf 9224435015574619766954) (lf 864785690750451740) (lf 1053959967663145046))) (node (node (node (lf 385055) (lf 16845553686) (lf 385055) (lf 385055)) (node (lf 1695823) (lf 1071953475719970864) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 737320)) (node (node (lf 53330676293661) (lf 15972868206) (lf 53330676293661) (lf 53330676293661)) (lf 104576584825608357357961242) (lf 3195163) (lf 136347495596090)) (node (node (lf 4228243495) (lf 909804095509053452) (lf 4228243495) (lf 4228243495)) (lf 61029808365639) (lf 3457387) (lf 15705112682)) (node (node (lf 5570617411) (lf 93463186325530) (lf 5570617411) (lf 5570617411)) (lf 16175177957) (lf 105558753935388) (lf 1080990361923141722))) (node (node (node (lf 139273) (lf 138003205521434) (lf 139273) (lf 139273)) (node (lf 7583932433) (lf 130856782774366) (lf 7583932433) (lf 7583932433)) (lf 1007725) (lf 11543199788)) (node (node (lf 1876131) (lf 1130531064717836382) (lf 1876131) (lf 1876131)) (lf 53332690034775) (lf 3162411) (lf 109964048367680)) (node (node (lf 106114751766673) (lf 107761535320076) (lf 106114751766673) (lf 106114751766673)) (lf 62129454243941) (lf 3219847) (lf 117661435084876)) (node (node (lf 112163609419970) (lf 91264163037216) (lf 112163609419970) (lf 112163609419970)) (lf 131407411994831) (lf 1026932871938015260) (lf 8855491123045232099428))))) (node (node (node (node (node (lf 155653) (lf 136354743648356) (lf 155653) (lf 155653)) (node (lf 12027664488512300269574) (lf 1071953475719790624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407344877774) (lf 6040485916)) (node (node (lf 11879456909) (lf 138000118136864) (lf 11879456909) (lf 11879456909)) (node (lf 1728595) (lf 8560262135479863541828) (lf 1728595) (lf 1728595)) (lf 2056429) (lf 8412580083304722071596)) (node (node (lf 88859811084653856798556166) (lf 6124949611188743929864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123160269340878) (lf 3522861) (lf 12885590080)) (node (node (lf 131954281685164) (lf 8191264172823892541452) (lf 131954281685164) (lf 131954281685164)) (lf 66527500754985) (lf 3473789) (lf 8634103159368411021388))) (node (node (node (lf 188423) (lf 137997836353544) (lf 188423) (lf 188423)) (node (lf 99739700883462732043010058) (lf 11140644902) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1153054011597586608) (lf 15033171996)) (node (node (lf 50029725442067) (lf 1130514568285077542) (lf 50029725442067) (lf 50029725442067)) (lf 122610110881943) (lf 3285391) (lf 8855401020266358947884)) (node (node (lf 90068884478223274941366282) (lf 747672309632122888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 140752589668568) (lf 3293511) (lf 1117004871196672076)) (node (node (lf 4094124061) (lf 8781415873493153955862) (lf 4094124061) (lf 4094124061)) (lf 1080992019110461640) (lf 1106010) (lf 1117018059967332436))) (node (node (node (lf 1155085) (lf 16845471756) (lf 1155085) (lf 1155085)) (node (lf 7315496973) (lf 1071950177185087530) (lf 7315496973) (lf 7315496973)) (lf 958565) (lf 136352864600104)) (node (node (lf 4228128799) (lf 1130507971886301232) (lf 4228128799) (lf 4228128799)) (lf 16711885015) (lf 3162383) (lf 1026926274868150330)) (node (node (lf 15906218155) (lf 8560262102494514708488) (lf 15906218155) (lf 15906218155)) (lf 107598678076773038304280644) (lf 3473755) (lf 1053965471529648224)) (node (node (lf 1441187618913386528) (lf 1071939182068809750) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7315742765) (lf 1053936877918584860) (lf 123159664394326))) (node (node (node (lf 1302663) (lf 1130525562327777302) (lf 1302663) (lf 1302663)) (node (lf 5302214727) (lf 111063828348996) (lf 5302214727) (lf 5302214727)) (lf 136905775456473) (lf 1117018059967332392)) (node (node (lf 10625756967207516225552) (lf 1130522266477199422) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6241869901) (lf 3211553) (lf 123151745499194)) (node (node (lf 62125695688745) (lf 882782497342226444) (lf 62125695688745) (lf 62125695688745)) (lf 135805726957799) (lf 3457393) (lf 1008918473160163404)) (node (node (lf 14161633475) (lf 15570108442) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 112163608428572) (lf 16107044954)))) (node (node (node (node (lf 548875) (lf 131956831289446) (lf 548875) (lf 548875)) (node (lf 119310502109321) (lf 909834881834975264) (lf 119310502109321) (lf 119310502109321)) (lf 7584161841) (lf 131948912214044)) (node (node (lf 1237015) (lf 16844898336) (lf 1237015) (lf 1237015)) (node (lf 14430134467) (lf 1071975465952673862) (lf 14430134467) (lf 14430134467)) (lf 1941725) (lf 105564659515436)) (node (node (lf 15503515811) (lf 675614712641273864) (lf 15503515811) (lf 15503515811)) (lf 1008928926440472734) (lf 3350935) (lf 1008911876090445888)) (node (node (lf 16577454247) (lf 747680004065935382) (lf 16577454247) (lf 16577454247)) (lf 66528037642281) (lf 1105960) (lf 8855491109851092566092))) (node (node (node (lf 1237127) (lf 16845438984) (lf 1237127) (lf 1237127)) (node (lf 129206375243971) (lf 127554489745446) (lf 129206375243971) (lf 129206375243971)) (lf 1007715) (lf 109962705862696)) (node (node (lf 85231410240267290920763402) (lf 16845717546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1108004270019068054) (lf 3482023) (lf 8634085127377715462188)) (node (node (lf 11544125602) (lf 7969759126551875895304) (lf 11544125602) (lf 11544125602)) (lf 7181475939) (lf 3211601) (lf 123158724870228)) (node (node (lf 1564735) (lf 7969786155846221561878) (lf 1564735) (lf 1564735)) (lf 61030211084331) (lf 15436144742) (lf 1117021358502264916))) (node (node (node (lf 81000834017446539126980612) (lf 1130525561656688652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 121509793800333) (lf 122057602613296) (lf 121509793800333) (lf 121509793800333)) (lf 8121147479) (lf 117653516222504)) (node (node (lf 6375596059) (lf 1044931878828441648) (lf 6375596059) (lf 6375596059)) (lf 1117015867454570696) (lf 3293455) (lf 13422510138)) (node (node (lf 3288719403) (lf 7231799293808627335180) (lf 3288719403) (lf 3288719403)) (lf 15638241507) (lf 3490145) (lf 1080989268317175908)) (node (node (lf 17181450430) (lf 8781650060673777647638) (lf 17181450430) (lf 17181450430)) (lf 7315693645) (lf 105557411708956) (lf 128657222615126))) (node (node (node (lf 1187857) (lf 137999849668634) (lf 1187857) (lf 1187857)) (node (lf 7449731143) (lf 15570108486) (lf 7449731143) (lf 7449731143)) (lf 136905708339416) (lf 15435874344)) (node (node (lf 6644129827) (lf 138001863196740) (lf 6644129827) (lf 6644129827)) (lf 6510321693) (lf 3211559) (lf 15301640250)) (node (node (lf 62126769446957) (lf 999876089398689804) (lf 62126769446957) (lf 62126769446957)) (lf 1108016365787996386) (lf 3408249) (lf 1117004865827668044)) (node (node (lf 55531042086981) (lf 118753161953306) (lf 55531042086981) (lf 55531042086981)) (lf 13503521126143666995246) (lf 123158724870172) (lf 8855491120846208843872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355146301546) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 118760746287240) (lf 130849266253856) (lf 118760746287240) (lf 118760746287240)) (lf 141303419363561) (lf 1008923970718318620)) (node (node (lf 10256777031044682629126) (lf 138004682096672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12544308438262509879364) (lf 8781650096957661364312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018049) (lf 13423181868)) (node (node (lf 57727112241161) (lf 675614715594063880) (lf 57727112241161) (lf 57727112241161)) (lf 53332690018337) (lf 3547567) (lf 126456722931776)) (node (node (lf 16510337174) (lf 792716001010778134) (lf 16510337174) (lf 16510337174)) (lf 136905372803303) (lf 12885426187) (lf 136353133035596))) (node (node (node (lf 9740061023700435124228) (lf 1130522262853320712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128656686547147) (lf 7969786166841337839658) (lf 128656686547147) (lf 128656686547147)) (lf 2056439) (lf 1026926274868150312)) (node (node (lf 18143888236557) (lf 1130514568553513002) (lf 18143888236557) (lf 18143888236557)) (lf 53332287348821) (lf 3227913) (lf 8855464070661142249516)) (node (node (lf 1417261) (lf 9127378952) (lf 1417261) (lf 1417261)) (lf 15369789635) (lf 3375445) (lf 1638484)) (node (node (lf 1432179870104141854) (lf 127553416003606) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 129207851638955) (lf 13422100508) (lf 16643981396))) (node (node (node (lf 112161729937549) (lf 1130494776001740822) (lf 112161729937549) (lf 112161729937549)) (node (lf 1062962225558880396) (lf 909823886718713904) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577781975) (lf 1008923970718318632)) (node (node (lf 14966579351) (lf 16845979722) (lf 14966579351) (lf 14966579351)) (lf 52232909840411) (lf 3227927) (lf 13690830906)) (node (node (lf 3154468903) (lf 8781325796003048243212) (lf 3154468903) (lf 3154468903)) (lf 1892455) (lf 3457381) (lf 1117019164847833190)) (node (node (lf 4765294659) (lf 122052099178522) (lf 4765294659) (lf 4765294659)) (lf 15906726117) (lf 136347495383068) (lf 15033172058))) (node (node (node (lf 139277) (lf 138001460477978) (lf 139277) (lf 139277)) (node (lf 16040845519) (lf 122060286967896) (lf 16040845519) (lf 16040845519)) (lf 1007707) (lf 864785690750566444)) (node (node (lf 11476983971) (lf 138004682096710) (lf 11476983971) (lf 11476983971)) (lf 15101305037) (lf 3408169) (lf 15704342586)) (node (node (lf 91882494582086001678942224) (lf 765688907164893196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1108016365787996326) (lf 3506553) (lf 8634040108973627719756)) (node (node (lf 125907571876035) (lf 1071975465952673818) (lf 125907571876035) (lf 125907571876035)) (lf 132507192090855) (lf 963882476215304220) (lf 8855473108646722584676)))) (node (node (node (node (lf 872488965) (lf 16845283398) (lf 872488965) (lf 872488965)) (node (lf 1044953874296242312) (lf 93469628776486) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9445818464107210014896) (lf 125351037190172)) (node (node (lf 1777815) (lf 11141079078) (lf 1777815) (lf 1777815)) (lf 48934106488855) (lf 1157561459784024256) (lf 1053936877918912556)) (node (node (lf 1400875) (lf 9127067656) (lf 1400875) (lf 1400875)) (lf 123710025212121) (lf 3162439) (lf 112163608494156)) (node (node (lf 34638576050203) (lf 999881586956828694) (lf 34638576050203) (lf 34638576050203)) (lf 132506789388489) (lf 688139) (lf 737364))) (node (node (node (lf 106507) (lf 1130485979237498892) (lf 106507) (lf 106507)) (node (lf 5167996997) (lf 122057199960106) (lf 5167996997) (lf 5167996997)) (lf 2056403) (lf 13422510120)) (node (node (lf 10478164998020038606860) (lf 1130534359763107882) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1549304248956297302) (lf 3178765) (lf 131952938975276)) (node (node (lf 11068532865974057410572) (lf 130851011411976) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 15504007331) (lf 3490133) (lf 1117010368754810966)) (node (node (lf 1581121) (lf 8191237156723686408214) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 109962705862684) (lf 14362034262))) (node (node (node (lf 647215) (lf 1130507970141470742) (lf 647215) (lf 647215)) (node (lf 647243) (lf 7969903263730184568880) (lf 647243) (lf 647243)) (lf 13872496543863466164312) (lf 1117015860944044072)) (node (node (lf 53330676293649) (lf 16846274670) (lf 53330676293649) (lf 53330676293649)) (lf 104576584816600607743361050) (lf 3244315) (lf 117653784674362)) (node (node (lf 7449468967) (lf 1071933684510310412) (lf 7449468967) (lf 7449468967)) (lf 65428391780423) (lf 3285391) (lf 1117024662405972080)) (node (node (lf 6644359235) (lf 972870983906312218) (lf 6644359235) (lf 6644359235)) (lf 16175177933) (lf 963875879145439260) (lf 15435874394))) (node (node (node (lf 3288604689) (lf 138003608223770) (lf 3288604689) (lf 3288604689)) (node (lf 1513262256589733904) (lf 130857453863016) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 893021) (lf 900825490133614636)) (node (node (lf 1876141) (lf 1130534363252768862) (lf 1876141) (lf 1876141)) (lf 12913153249393756454942) (lf 3195179) (lf 963880284305670208)) (node (node (lf 132504104607917) (lf 111060070252556) (lf 132504104607917) (lf 132504104607917)) (lf 66527500755045) (lf 3375485) (lf 13690945612)) (node (node (lf 1026932878649893058) (lf 999890383049900064) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131957436268774) (lf 1035940071326973980) (lf 9150639028225121796196))))) (node (node (node (node (node (lf 286725) (lf 8855491124144743727206) (lf 286725) (lf 286725)) (node (lf 12027736546106338197510) (lf 14496235552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974385) (lf 123151745450012)) (node (node (lf 11879456905) (lf 138000520839200) (lf 11879456905) (lf 11879456905)) (node (lf 5839167571) (lf 8781623064364780814404) (lf 5839167571) (lf 5839167571)) (lf 2056413) (lf 8633941012189639344172)) (node (node (lf 10847144904496058220550) (lf 76974940848136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1008928926440472734) (lf 3178801) (lf 8265105220901695832128)) (node (node (lf 131953275011216) (lf 8191327223218675843084) (lf 131953275011216) (lf 131953275011216)) (lf 66528037642341) (lf 3506557) (lf 8855464088253328293964))) (node (node (node (lf 319495) (lf 1130494775062216712) (lf 319495) (lf 319495)) (node (lf 99740291179273090748661770) (lf 111061815083046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007735) (lf 15301640220)) (node (node (lf 50031738724379) (lf 1130525563401519142) (lf 50031738724379) (lf 50031738724379)) (lf 122609976631447) (lf 3318163) (lf 9150548925446248644652)) (node (node (lf 90068884532267570048622602) (lf 8191102041038283653128) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 140752589652184) (lf 3342663) (lf 13691846732)) (node (node (lf 4362575917) (lf 96767089967126) (lf 4362575917) (lf 4362575917)) (lf 1117020816129425608) (lf 737291) (lf 15301640276))) (node (node (node (lf 42334217805837) (lf 1130507969470382092) (lf 42334217805837) (lf 42334217805837)) (node (lf 59928551661581) (lf 8781623050071129653290) (lf 59928551661581) (lf 59928551661581)) (lf 958549) (lf 1638440)) (node (node (lf 6375612447) (lf 138000521019440) (lf 6375612447) (lf 6375612447)) (lf 15101272265) (lf 3211535) (lf 1053947873035026490)) (node (node (lf 11879686285) (lf 8781623031379431981064) (lf 11879686285) (lf 11879686285)) (lf 13134604257418583777378) (lf 3539291) (lf 1117015866312949856)) (node (node (lf 141300197744817) (lf 7969903249436533407766) (lf 141300197744817) (lf 141300197744817)) (lf 7584194661) (lf 1080958476085461020) (lf 125358687682646))) (node (node (node (lf 1695879) (lf 1130531059885998102) (lf 1695879) (lf 1695879)) (node (lf 6375989323) (lf 118760409858116) (lf 6375989323) (lf 6375989323)) (lf 141303956185305) (lf 15301640232)) (node (node (lf 1335331) (lf 1130525565012131902) (lf 1335331) (lf 1335331)) (lf 6241869853) (lf 3244321) (lf 128649974726714)) (node (node (lf 62126769446959) (lf 76970511826956) (lf 62126769446959) (lf 62126769446959)) (lf 131407277777063) (lf 3482023) (lf 1035940071327039564)) (node (node (lf 15235375299) (lf 107756837699610) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 13422460956) (lf 16643981402)))) (node (node (node (node (lf 286739) (lf 136354877866086) (lf 286739) (lf 286739)) (node (lf 128106595131529) (lf 972885277557686304) (lf 128106595131529) (lf 128106595131529)) (lf 13577312605488510992432) (lf 136347495596060)) (node (node (lf 1252017190627065862) (lf 138002265882656) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 14363025602) (lf 1071978764487606342) (lf 14363025602) (lf 14363025602)) (lf 140754267504860) (lf 918844286689706028)) (node (node (lf 126455045701766) (lf 675614713043927048) (lf 126455045701766) (lf 126455045701766)) (lf 122609909481630) (lf 3408193) (lf 12885639232)) (node (node (lf 16577454231) (lf 972859988789903382) (lf 16577454231) (lf 16577454231)) (lf 132506789404901) (lf 11543085063) (lf 128656551526476))) (node (node (node (lf 1368199) (lf 1130507969201946632) (lf 1368199) (lf 1368199)) (node (lf 1053955576194228418) (lf 130853024677926) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1007699) (lf 1026915279751708712)) (node (node (lf 85232590831888008332066826) (lf 1130507971483648042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1108007568621101206) (lf 3514795) (lf 8855446056262632734764)) (node (node (lf 128654404575394) (lf 8781415865796572561416) (lf 128654404575394) (lf 128654404575394)) (lf 7181492323) (lf 3244369) (lf 128656283091028)) (node (node (lf 35738356244527) (lf 8191147084731138834454) (lf 35738356244527) (lf 35738356244527)) (lf 61030076604459) (lf 15435874315) (lf 15704342612))) (node (node (node (lf 112711552868493) (lf 1130534357749841932) (lf 112711552868493) (lf 112711552868493)) (node (lf 130305886822541) (lf 127555160834096) (lf 130305886822541) (lf 130305886822541)) (lf 7986798679) (lf 123151745450024)) (node (node (lf 6375596055) (lf 1130534360165761072) (lf 6375596055) (lf 6375596055)) (lf 52233044189211) (lf 3326223) (lf 128656283091002)) (node (node (lf 3288719399) (lf 675616914617319436) (lf 3288719399) (lf 3288719399)) (lf 15906709733) (lf 3514795) (lf 1117018065336205412)) (node (node (lf 140750441922736) (lf 91262015504410) (lf 140750441922736) (lf 140750441922736)) (lf 7315693613) (lf 13422247964) (lf 9150666042126304673878))) (node (node (node (lf 1140957193) (lf 138000118136858) (lf 1140957193) (lf 1140957193)) (node (lf 7449862223) (lf 15972810822) (lf 7449862223) (lf 7449862223)) (lf 140754200363224) (lf 1117024657037197352)) (node (node (lf 1368227) (lf 138002265882694) (lf 1368227) (lf 1368227)) (lf 6241820749) (lf 3227943) (lf 1053968763756265530)) (node (node (lf 35737416572945) (lf 1071933684510359564) (lf 35737416572945) (lf 35737416572945)) (lf 9076870068535266394278) (lf 3424633) (lf 13690896460)) (node (node (lf 11953868503918561476612) (lf 130849266253850) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13503521126143666798638) (lf 136352864600092) (lf 9150666047623862812768)))) (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (node (lf 127556839309448) (lf 1071967769371164704) (lf 127556839309448) (lf 127556839309448)) (lf 132507192074417) (lf 1080981565829988380)) (node (node (lf 1302679) (lf 1130496976098770982) (lf 1302679) (lf 1302679)) (lf 1761367) (lf 17248952545) (lf 8412634126500250615852)) (node (node (lf 57727649128457) (lf 74768938385416) (lf 57727649128457) (lf 57727649128457)) (lf 6510338081) (lf 3178821) (lf 128655746220096)) (node (node (lf 16510140566) (lf 882787994900365334) (lf 16510140566) (lf 16510140566)) (lf 132506789404873) (lf 1638535) (lf 1026938369496236116))) (node (node (node (lf 1188972292932182022) (lf 1130525561388253192) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 128656552321218) (lf 107763548586026) (lf 128656552321218) (lf 128656552321218)) (lf 2023651) (lf 12885426216)) (node (node (lf 33537319477261) (lf 1130522265135022122) (lf 33537319477261) (lf 33537319477261)) (lf 66526426882133) (lf 3260681) (lf 125355869110316)) (node (node (lf 33538393350187) (lf 118756383326216) (lf 33538393350187) (lf 33538393350187)) (lf 15369789603) (lf 3391829) (lf 1008923977697722454)) (node (node (lf 1432179320012783646) (lf 882787995034877974) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 9224444023324234498250) (lf 123151745089564) (lf 1008923970718351446))) (node (node (node (lf 13691617421) (lf 1130496975025029142) (lf 13691617421) (lf 13691617421)) (node (lf 1062970472097464460) (lf 972874282441424944) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023655) (lf 1117010363385823272)) (node (node (lf 14966841503) (lf 16846143582) (lf 14966841503) (lf 14966841503)) (lf 50033349713947) (lf 3277079) (lf 126450682986554)) (node (node (lf 4228243499) (lf 765688905285713932) (lf 4228243499) (lf 4228243499)) (lf 61029942616135) (lf 3506533) (lf 15436677222)) (node (node (lf 5033730115) (lf 130849265942554) (lf 5033730115) (lf 5033730115)) (lf 15906726093) (lf 475164) (lf 15301640282))) (node (node (node (lf 2214731785) (lf 16844898330) (lf 2214731785) (lf 2214731785)) (node (lf 130856783569098) (lf 127557845188696) (lf 130856783569098) (lf 130856783569098)) (lf 1007675) (lf 1026915279751823404)) (node (node (lf 15235080355) (lf 1130525565817438282) (lf 15235080355) (lf 15235080355)) (lf 15034196172) (lf 3457321) (lf 16107044922)) (node (node (lf 91882494649641645491191824) (lf 7453250294686092181516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1108016365720846502) (lf 3539321) (lf 8855401037858544992332)) (node (node (lf 125907840311491) (lf 765703198936973344) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090831) (lf 112156226453532) (lf 9150621013826612281444)))) (node (node (node (node (lf 4630585349) (lf 138002266234954) (lf 4630585349) (lf 4630585349)) (node (lf 1663051) (lf 96768163708966) (lf 1663051) (lf 1663051)) (lf 1085498367919587504) (lf 737308)) (node (node (lf 1777801) (lf 16845684774) (lf 1777801) (lf 1777801)) (lf 47834326425623) (lf 3162371) (lf 1080958476085788716)) (node (node (lf 58827831877675) (lf 6272640657369000624136) (lf 58827831877675) (lf 58827831877675)) (lf 1153045214564942040) (lf 3211591) (lf 963882483865796684)) (node (node (lf 32439015923739) (lf 1071939182068498454) (lf 32439015923739) (lf 32439015923739)) (lf 136905372803273) (lf 14362402902) (lf 1026943867054456916))) (node (node (node (lf 221195) (lf 137998104789004) (lf 221195) (lf 221195)) (node (lf 5167996941) (lf 127554758180906) (lf 5167996941) (lf 5167996941)) (lf 1859795) (lf 125357748158504)) (node (node (lf 1302559) (lf 11812118576) (lf 1302559) (lf 1302559)) (lf 123709622509769) (lf 3195149) (lf 136350985551916)) (node (node (lf 11879686315) (lf 7453367386077380771848) (lf 11879686315) (lf 11879686315)) (lf 15772442819) (lf 3178841) (lf 14362935382)) (node (node (lf 35738356162593) (lf 8781532967083465801750) (lf 35738356162593) (lf 35738356162593)) (lf 7584194667) (lf 94563637493788) (lf 8412724221582542372950))) (node (node (node (lf 81605370723245044590002182) (lf 137998776188950) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 647239) (lf 8191327243009885143088) (lf 647239) (lf 647239)) (lf 1693419988264583272) (lf 15033172008)) (node (node (lf 10625612834976808796176) (lf 1130511271360757822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1810525) (lf 3490077) (lf 1008923970718318650)) (node (node (lf 7449600047) (lf 747674506507845644) (lf 7449600047) (lf 7449600047)) (lf 61029808136231) (lf 3309935) (lf 16107765872)) (node (node (lf 13624713411) (lf 96761721258010) (lf 13624713411) (lf 13624713411)) (lf 16175177901) (lf 1026926274868150300) (lf 1080992560946430042))) (node (node (node (lf 270353) (lf 138004279394330) (lf 270353) (lf 270353)) (node (lf 1513271052682756112) (lf 1071964470836248644) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 761917) (lf 864785692092792876)) (node (node (lf 15302230178) (lf 5534653800828964536328) (lf 15302230178) (lf 15302230178)) (lf 12913153249393488019486) (lf 3309867) (lf 1117002671636545600)) (node (node (lf 132503030833297) (lf 118756651761676) (lf 132503030833297) (lf 132503030833297)) (lf 57731273498665) (lf 3391869) (lf 8412724216084984234060)) (node (node (lf 125357748953282) (lf 1071947978161569824) (lf 125357748953282) (lf 125357748953282)) (lf 1080995317913796814) (lf 1053954470104891420) (lf 128658162139236))))) (node (node (node (node (node (lf 548869) (lf 128658296356966) (lf 548869) (lf 548869)) (node (lf 12027736550504854511622) (lf 15570108448) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584211053) (lf 126450682986524)) (node (node (lf 96766755176584) (lf 2056224) (lf 96766755176584) (lf 96766755176584)) (node (lf 6107603027) (lf 1071967769371164742) (lf 6107603027) (lf 6107603027)) (lf 2105581) (lf 8855301941074556616748)) (node (node (lf 10847144907794660253702) (lf 7231754255613330292744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 123160269340830) (lf 3309873) (lf 8855401031261475225664)) (node (node (lf 131954281685136) (lf 8560262104693537964044) (lf 131954281685136) (lf 131954281685136)) (lf 62129454227497) (lf 3383707) (lf 9150611993433217990732))) (node (node (node (lf 581639) (lf 1130496974085505032) (lf 581639) (lf 581639)) (node (lf 99740291233317385788735498) (lf 118758396592166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974947) (lf 16107044892)) (node (node (lf 50031738740763) (lf 1130534359494672422) (lf 50031738740763) (lf 50031738740763)) (lf 135804653068439) (lf 3350935) (lf 117659287601196)) (node (node (lf 90068884532267569981440010) (lf 8781397851398063046664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1859683) (lf 3195211) (lf 117661166649428)) (node (node (lf 4362575901) (lf 7231916392896497319958) (lf 4362575901) (lf 4362575901)) (lf 1117024664621465800) (lf 15033491552) (lf 15435874388))) (node (node (node (lf 80999653353768227677749252) (lf 137998105100300) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 121509793849541) (lf 11811733552) (lf 121509793849541) (lf 121509793849541)) (lf 2023543) (lf 1026932871938015272)) (node (node (lf 2080595991) (lf 1130514568956166192) (lf 2080595991) (lf 2080595991)) (lf 16711950553) (lf 3244303) (lf 1116998268757737530)) (node (node (lf 15906250925) (lf 675616912067182604) (lf 15906250925) (lf 15906250925)) (lf 13134604257418382426180) (lf 3277151) (lf 15034024032)) (node (node (lf 12953567408) (lf 8191327228716233981974) (lf 12953567408) (lf 12953567408)) (lf 7584194637) (lf 1116987273641295900) (lf 126458199326806))) (node (node (node (lf 1695903) (lf 1130534358420930582) (lf 1695903) (lf 1695903)) (node (lf 7449731147) (lf 127556503011396) (lf 7449731147) (lf 7449731147)) (lf 140754200477928) (lf 1080990361923141672)) (node (node (lf 2886000675) (lf 1130531062570352702) (lf 2886000675) (lf 2886000675)) (lf 6510321749) (lf 3277089) (lf 737338)) (node (node (lf 35737416605737) (lf 909804095509102604) (lf 35737416605737) (lf 35737416605737)) (lf 135805324288167) (lf 3359091) (lf 1053954470104957004)) (node (node (lf 1017928978064244931) (lf 1071964470836232218) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 62129856929871) (lf 117661166649372) (lf 125359358771296)))) (node (node (node (node (lf 548883) (lf 9150666053121420951658) (lf 548883) (lf 548883)) (node (lf 128107668906121) (lf 999906875724562464) (lf 128107668906121) (lf 128107668906121)) (lf 132507192107241) (lf 688156)) (node (node (lf 10256777031044682629126) (lf 138003608223776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102762974726248130400632900) (lf 8781623067663315697738) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249018097) (lf 1053952275511066668)) (node (node (lf 26940786663433) (lf 6124994647185017716744) (lf 26940786663433) (lf 26940786663433)) (lf 1843297) (lf 3440961) (lf 8855464081656258527296)) (node (node (lf 12752044182) (lf 1071939182068449302) (lf 12752044182) (lf 12752044182)) (lf 136904835916005) (lf 123151745236999) (lf 9150666036628746534988))) (node (node (node (lf 1122313) (lf 137997836664840) (lf 1122313) (lf 1122313)) (node (lf 113263389532354) (lf 7010555475006696325162) (lf 113263389532354) (lf 113263389532354)) (lf 811091) (lf 11543085096)) (node (node (lf 85232590957989897477251082) (lf 1130511270018580522) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1108007568553951382) (lf 3178761) (lf 9150593961442522431532)) (node (node (lf 15704883371) (lf 96766150443016) (lf 15704883371) (lf 15704883371)) (lf 15504023779) (lf 3260753) (lf 131954818023508)) (node (node (lf 35738356244511) (lf 8781442895090918227990) (lf 35738356244511) (lf 35738356244511)) (lf 109412288176133265261609034) (lf 16644104312) (lf 1117024657037197396))) (node (node (node (lf 11543904397) (lf 137998775828502) (lf 11543904397) (lf 11543904397)) (node (lf 1062970472097464516) (lf 130853695766576) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712130791) (lf 136347495596072)) (node (node (lf 6375858207) (lf 16845881406) (lf 6375858207) (lf 6375858207)) (lf 51133398212635) (lf 3162391) (lf 136352864600122)) (node (node (lf 4228259887) (lf 7453160222693544607756) (lf 4228259887) (lf 4228259887)) (lf 15638241477) (lf 3391845) (lf 15302459492)) (node (node (lf 17181450416) (lf 96760244731930) (lf 17181450416) (lf 17181450416)) (lf 7315497005) (lf 5637619740) (lf 131955757547606))) (node (node (node (lf 2214731789) (lf 138000520839194) (lf 2214731789) (lf 2214731789)) (node (lf 14966972619) (lf 122059347443786) (lf 14966972619) (lf 14966972619)) (lf 2056315) (lf 16107044904)) (node (node (lf 1400995) (lf 138003205521478) (lf 1400995) (lf 1400995)) (lf 6241820701) (lf 3309863) (lf 1080990361923141690)) (node (node (lf 62126769446953) (lf 91268860657676) (lf 62126769446953) (lf 62126769446953)) (lf 1071984270166999206) (lf 3449251) (lf 963882476483821644)) (node (node (lf 11953940561512599404548) (lf 999917870841004058) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13503521126143398363182) (lf 1638428) (lf 131956428636256)))) (node (node (node (node (lf 1597603) (lf 16845283360) (lf 1597603) (lf 1597603)) (node (lf 1044953874296242312) (lf 999917870841004064) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057856689) (lf 1117010363385823260)) (node (node (lf 1761431) (lf 1130500274633703462) (lf 1761431) (lf 1761431)) (lf 52232775721031) (lf 17248952513) (lf 8855355984270085161004)) (node (node (lf 1333122667527872550) (lf 747672307484540936) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 6510288929) (lf 3195205) (lf 131954281152576)) (node (node (lf 135252682260630) (lf 82468069965846) (lf 135252682260630) (lf 135252682260630)) (lf 136904835915977) (lf 13690830855) (lf 1080981565829988436))) (node (node (node (lf 13490069641) (lf 1130531058946473992) (lf 13490069641) (lf 13490069641)) (node (lf 128656686538946) (lf 11409080362) (lf 128656686538946) (lf 128656686538946)) (lf 2023635) (lf 13422460968)) (node (node (lf 51129505521677) (lf 1130525563669954602) (lf 51129505521677) (lf 51129505521677)) (lf 66526963769431) (lf 3293449) (lf 126455380754476)) (node (node (lf 26941055131661) (lf 122054918258696) (lf 26941055131661) (lf 26941055131661)) (lf 15772475619) (lf 3424597) (lf 1053959973971509334)) (node (node (lf 12953575583) (lf 7453367393773962166294) (lf 12953575583) (lf 12953575583)) (lf 9224444023324234498218) (lf 94561892663324) (lf 1026938369496268886))) (node (node (node (lf 385041) (lf 1130500273559961622) (lf 385041) (lf 385041)) (node (lf 1062970472097415308) (lf 999895880608301104) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023639) (lf 14362001448)) (node (node (lf 35736342749213) (lf 16846225512) (lf 35736342749213) (lf 35736342749213)) (lf 104576584825608357357961290) (lf 3326231) (lf 128649974677562)) (node (node (lf 7449468971) (lf 76970511777804) (lf 7449468971) (lf 7449468971)) (lf 57731273252903) (lf 3539301) (lf 1117021363871088746)) (node (node (lf 5033746499) (lf 11140382746) (lf 5033746499) (lf 5033746499)) (lf 15906726061) (lf 109964048203804) (lf 1053968763756265562))) (node (node (node (lf 3288473609) (lf 138002265882650) (lf 3288473609) (lf 3288473609)) (node (lf 7584096333) (lf 127558247841886) (lf 7584096333) (lf 7584096333)) (lf 2056427) (lf 1116987273641410604)) (node (node (lf 1417379) (lf 1130534361910591562) (lf 1417379) (lf 1417379)) (lf 1826911) (lf 3522857) (lf 16643981370)) (node (node (lf 91882494649641645491159056) (lf 792710504929165324) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1908841) (lf 3187075) (lf 9150548943038434689100)) (node (node (lf 125907840344261) (lf 11140382752) (lf 125907840344261) (lf 125907840344261)) (lf 132507192058063) (lf 1008918473160097820) (lf 126459138850916)))) (node (node (node (node (lf 4630618117) (lf 1130480481410842632) (lf 4630618117) (lf 4630618117)) (node (lf 58829979623499) (lf 104464745218086) (lf 58829979623499) (lf 58829979623499)) (lf 1153054011731837104) (lf 1026943867054456860)) (node (node (lf 14496743560) (lf 1130507971215212582) (lf 14496743560) (lf 14496743560)) (lf 65427317907527) (lf 3187075) (lf 1116987273641623596)) (node (node (lf 58827831894059) (lf 91268592222216) (lf 58827831894059) (lf 58827831894059)) (lf 123709958095064) (lf 3227975) (lf 1008918480139583564)) (node (node (lf 4362575931) (lf 91269531746326) (lf 4362575931) (lf 4362575931)) (lf 9150666052579048063176) (lf 14362001419) (lf 1080987063388209236))) (node (node (node (lf 352267) (lf 1130496974353940492) (lf 352267) (lf 352267)) (node (lf 42336231399437) (lf 882798990151155754) (lf 42336231399437) (lf 42336231399437)) (lf 137455464104146) (lf 126457259802664)) (node (node (lf 2214846491) (lf 11812167728) (lf 2214846491) (lf 2214846491)) (lf 15101272279) (lf 3244301) (lf 105558753935418)) (node (node (lf 97318390292621) (lf 7969903241739952013320) (lf 97318390292621) (lf 97318390292621)) (lf 15772442787) (lf 3359067) (lf 136352864600154)) (node (node (lf 1441187619047702576) (lf 909809593067552790) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315742821) (lf 963864884028997660) (lf 8855446079352376918102))) (node (node (node (lf 1302673) (lf 1130514567211335702) (lf 1302673) (lf 1302673)) (node (lf 778319) (lf 8781623053369664536624) (lf 778319) (lf 778319)) (lf 1693419988264583256) (lf 1035953265466703912)) (node (node (lf 10625756950164884652048) (lf 138001460543550) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 6510321755) (lf 3522845) (lf 1117010363385823290)) (node (node (lf 1450033) (lf 792710503452639244) (lf 1450033) (lf 1450033)) (lf 131407277777123) (lf 3342703) (lf 16644636792)) (node (node (lf 14161584323) (lf 972874282441244698) (lf 14161584323) (lf 14161584323)) (lf 15906676941) (lf 1053947873035026460) (lf 1117021358502264922))) (node (node (node (lf 401425) (lf 138004682096666) (lf 401425) (lf 401425)) (node (lf 1513271053890732048) (lf 7969903274725300846660) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 14020074998952721350716) (lf 7896071249239915102252)) (node (node (lf 1368103) (lf 630578716367486984) (lf 1368103) (lf 1368103)) (lf 123710025162959) (lf 3391789) (lf 13423345728)) (node (node (lf 132504104607889) (lf 127552744914956) (lf 132504104607889) (lf 132504104607889)) (lf 66528037642343) (lf 3416479) (lf 8634085144969901506636)) (node (node (lf 125358017388738) (lf 882802288551657504) (lf 125358017388738) (lf 125358017388738)) (lf 131957436268750) (lf 13690830876) (lf 9150666049822886068324))))))
set_option maxRecDepth 524288 in
private def p19389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be44408b2911152be6277847700ce034413680bd004200f402e84c90ab6142443382330472130c2bb852915f11ba618a86e895f30c5413d4867817a11dc4328ba911c121960cd81b489df2cac23b84ef16122152429caf9020513be595819710c62dc44298ba5109e00f405e8067004211dc0a98ba710ce100c1a98865020613bc2a484cb00f20172432c10f0226215c5b68864974f2cac4298153032e218c5b8884f08ee2e9c42f8ba985a60eb43f04ba7909e00f405e8067004211dc11b885d03a20d74102851f0ad2131c02e807510a1065e21980d501a6065a5b6c06708ee2db25d2c47701ca039c098885495a709ac445410795a6041a5d1c067174311dc1ff8403087210cc20a8370965f056c010807700ba130c26385770ad21414276817702060f945974b9f829a019c23b840307fe0d4c202810315a72b4c0bb4b9d8262220a5cdc0d511112cae0458b2a97330c541508734972f02cc5a8884489c7066c0d8449d811200f427180aa802721cc044803d00ea019c0108477006212bc2bb849d0026074411b88e103ae237a5a1c47701ca039c5a144e389b613642b4857909a6138c0478b9581be2e4e14a830f0605011e00d804697230d4c20140478166011a5c7cb3111752e360aa814b11852e2e0aa88de9713057445d4b87837a05da5c2c35302192e0e1ff8b81880a2dfe18a827e96fb06cc20281bb030d2dee033847706ca100a5bcc26d15dd2246448841511252dde598888296eb0c54581c05d1606038a5b9c13303012dc6134885c89fb152427e4b6f88ee2c2445445258a16149209fc477027e04ba5b6c41507fd1f663ec805c9567017413f8ab309852dae454819b1185210e0598b5110852da6010806d008e00c45b3cb33097d2d96044808c96c7066c0904b6185be0a2417c82d896bf0be43f34b5d87ee1204241841896b706940b381c296b3008403a80c101ba023459084e496af1214240832506052d56298850b09812d4e041814503012d460418145009d143e2b6850e894b12942984b4f88ba2d3623f856b0afe15f227ac56509e92d2e24081ca895b12b429d45418afe15025a4c16f037d15b62b7856c968f132c02e45358afe14d25a2c23711c12d0e09888ac95d70dec5514ae980be2baa410c15f09022d0c5744307860e20825a1cafb02be120405e80d101aa2c540e7868b11a22354317826902c205b442c887105422d060448b1c967f052c0a688949647008c45b88b1164603345894b3d84d2228259dc081009d05d623b83fb0806101412c8174962f2c5c42780bf10a12ce644180bf10d92cde073835d02112cd62728b338ad212ca598c47716112c76011805d163a024a597c4770e292c5e06080c710d12a9e451835d11d9159e2bc84bc886310c423f8aa70acd13ae275857909f51f6626185770975148e133826b11d9129e29284a580ba129c266449f89d213bc24f84a5095e148c58b46ef898e0172250c07f02a22c5443688b1104e09ac20487d90dde029c02e84c3098e127c25084af0a3e2c5e58b8032965b017410284c7100b15a428f4173807e054423b8261081220143ec86ef023a05cc282849f098613a402e8b2d014e21aa596c0e702052cae219819496530d741024b2784d62312592c3ad03ae0b4c1134b23811221b258dc089094505d60ba805c9623236c58d80bd01aa034458844a389460172590c56909a52c465878b151622230258fc2a110b12c460a88859110e21c4011808900f602345888b1d89a615a426344a38946132258dc48115d105d626581750a0f12942834b19818e032c4314b17800e081258ac03d007e21b2267c577099d2bce02e8af3095d2c4e15080929623216446a802304da0172587c47701e703cc09844a389461354046410180ba131c25084ed02012c36063808c82e305c456981009617120c23b8149161303bc0984b078aee146a582c25d004e032c02e84c3098e127c25085290a3e09ec17c820295d712045754b0395e61382580c43315ff00ac016819495fb017c0c04afb88ee04b257cc4ef00ba12942654af781ce040257ac50515e715dc2614af18166013c4264aef84d223ca576c02d0ac703b408644ab8956158a575c08515d3073c0dc4ae788ee100c572c067037103d607a843e895b12b42b94ae3812e065205cc0a501712b8622884688b0f11442c34adf812e0aaa56ecacd00312b6e0b786b295b303bc07e445f8882117a2c3c49308d114de2b785368a7f161c29f4ad782fe01a2207c40f091912a623f8581095215441a2412d81de04b256ac491092a0ea2569c4e90aee1412568c521159f156c26a406580ca0062566c0f1087d2b2e137823695931064563c27300d12b1617982549587124c2364ac1889e11aa55fc1df03c210fa55ec2f304ad2aee3c98a9d0d792ae623b86f2956f00a40428038956b09ec28d8ab38aee14a2156c0f700310aa6156843705512ac6240848506490c1e41882d310690c0e183806706052abe23f81bf0afa15fc2864aad81f20062555c2d7155311fc29f8aa78b0e15ea552c0f302552a8e220845d068a2a862b5854f8afe153a54fc1390a0311fc28085650b052a761f08a9b85e6123254cc47305c6087c16d47bf89220b1c234479f95321e7c15a87be95330adc15c8796952f0b7c23982f905120b5a54ac16b079204e222dc44108b5) (ReplayFast.packedGroup 6 0x17426a88e981aa239e456815711d113560238b0f017a019c010847711b6055c42a88b705420b4c43988b309aa08dc2ad81d10a42080a277c86f017a130c26385770ad21384269806305ee03545cd84ef172a21ca031c4c70ad2134c05e802116ca227c12e804700ce018c23b886305a6129442f489f90de09740098047161e2c5405e80210116034427788ad11d2055c02e84c50af2149c44f8b2511c1227e0238b0f162a097405e802110de004c47488ad02ae0174033806308ee1292050c0a50142065c06a8013032e236c0688047161e10cc21d82af10fa21fe0ab8855116e0a843dd487d832e0344023825d161e2c5405e802100ba131c2b484d310b221cc15088d4832f21bc0cb8b9711111296252823690ef08e413d48738042023a437c1ab086602540c9429f853e10c20d8c181037606c2436c2a110bd21ae1d6822690d305545c444a5898e15a428f81d1002e00845c2820480270974009806708ee100c1a98047161e00842528869040a07440eb8237111921a658a80bd0a3e15a4263805d10cf0554441486585a61b9a252c02100ce02f40238b0f162a11dc2018353002616d41ff840510ca09fc18784a50a3e14842b4855b098e135402e815510da22dc069830310aa0a54044808e894b00841038205052a075c18184a490cb008403380bd008e2c3c58a847708060d4c0098b830b6b11dc29685310ad2142c28f84cd040a01740e881d702aa08dc45941b3862a2aca009c871110e019c23b83ff080a100c1a980bd004206cc17b80d509de022400982050a3614842bb855b0a52135413f8b93011d004e0038011002506ce46a806708ee0ffc202840306a602f401085b501a2216404481b28b6b019c23b831504fe14b42b4851f040a07440eb8b44836700842da4197808e02f4033802108ee06cc43781971186034406a8b1110ae2324201808906a6231413485b58542023c5688206832f011c0d980670902120c23b85b5164e065c4664845875a1bca364c1a9086108860aa819b001e00440588221024d16d60238b0f162a06cc4548155017a008402e84c90ab614240d9886f008e02f458788a902aa21920d9c04700ce120424184770366065e0cb83fe87cf066c36441b38366224c02381b316222c3c080888911062b4c1f38868894b019c010847711ea08dc47881d104090f9e0cd8047161e2c5405e81b580420174264855b0a1206d20d9c04700ce11dc25283ff162216d4252804700ce11dc1ff8b11090207344228b0f0202233c46d8047161e2c5405e802107ce0174264855b0a1206ca1f3c47707ce1c52424c16902d618d2422c04700ce11dc25283ff162212040e687170b6b06f446744a58902120c252841e8a47148c479826311ed13be47280d310b5129602384810906065a136c4c300b9065e5bd842282032e340a788ac808f011c440807510d600f408080bd0042065c4528b3d0949011e23b8047032e008413684ef111e01d44228ba3119206f45cf80e501ce16d2422c4ef008e065c087811311922db447c45b5826222da277c10100ce11dc023840306a602f401085b509de21a403a8845109204c400b80e5046e214c020887690932c5443680e710a52116134887489df16d4080806708ee011c2018353017a008401e84ef108a01e442982691115211623b80e501ce2e72277c06708ee011c2018439086613bc1bb837089df01d401e85b504da04040338477008e0ffc20280bd00422e8c42284ef00ba06f457a8176908b11dc13488c5037a2e7c07280e7026222c22dac06708ee011c1ff83e3021e044c2da807504be13be0238845007a0f8c033847707fe16d408080bd0042129625284ee908b21bc5b6887c8b6b224444244ef80ce11dc5c1804684db04040338477008e100c1a984ef01a2065c05e802110e622245a188e5007a01d412f8853021e044c4618b6d11cd040602384ef01a2065c242848104da05640a6815310e6222447288ad11862db409f88e7108a0c84089810084db13bc068889f02aa2cc444a410181660c542da404789de034402380af815e056c0ae889e815f229c0ac88e8808f01e427780d1032e11dc02388a7112623a447d80af161222ea057c87f007a02f40108aef00ba13142bc84fb09b2019c02f84770336039c090813315e202ac057800f05a623dc11988f304722c12023c07909de03440cb8047114a239443d8b31116e066c080826b11e1040659888b701ce21ec01e80bd00ce008423b805d098a131c2bc856909f6147c09383ad11ea08dc47881d11651011e03c84ef01a202f4010848104da011c0e6884910ce00f402e84c70ad2147c57c81011102227c4518b2b112d04065978101021e2dba597c48101a2073423b80e5168604c45b7888311662cae0de82d30e19040613680bd004200f40804867890213bc06881cd04da02f423b886b10e621a4437886d021e06f4098859301ca2cba424c48109de034402381cd04da02f401f886710d621cc434886f01ce043c0de8b2e808f21c44338b7704da01e405e8021007a017426385690a3e219c57c84c90ab6151c2618577097611dc59582d3116604bc09f8133008e2122595c0bd062a0bea57cc067004211dc11b801703a204c444a8b291161219e03c806708ee13bc068826d017a008401e805d0992156c2848867046e074426385690a3e)) (q (ReplayFast.packedGroup 6 0x15e428f852b07dd028603c80a0815700b403440a181c2004c0ac8155033602ac137830903b20eac050801502071204241847704c21ba447940a188ee0384137823703ba23ac40d801306120c3c0e88233047200f423788a101422e84462810f01ce00740108033095e12c425985770af215a427484f90a2e14b40818127024207b40f78281065a0f0c09a82e106f212a21d5c25d03b3038400980ab04de0c241878477046608e40ac8155019200f4010805d098615dc1f6401588ee08dc0ee80150466120c0348083157902ae055825d11da096c05541b1837a1b12074cb3501c502ae0ac80ab01d2135447640e9815605640aa803d0192008402e84c30aee14a407080e911e603ae0098309061e11dc1ff840504fd03a613988f2815705640aa803d0192008402e84c70ad2147c26285790336038417b801308de152426a881d01d20c3414a820309f6136401e800f00220764055812702420b940d483ab155503a60ac8155007a0324010805d098a15e427d854909aa03a401683e3098e15a428f819b11ce048409980eb046a231a075c061007a0324010805d0992156c28481b081d315241f1815902aa00f4064802100ba13142bc852709f613640cd8b0107c610cc21c837503360554064803d08de11dc16a82cf04420eb411281270dda04941e7800d01ce03ac074835b0156206436446e987fe100c1b284228a9305640aa803d0192008402e84c30aee14a4070801308ee152447b827307fe0c24202855d861e09fa2a4c15902aa00f4064802100ba131c2b4851f098a15e427d84d9098615dc294819b01c2004c11083ef040608e410f823d052a0494186813300c209cc029884c87df00841018b9304f50566070815907de132c43f825d0141132e12e88b087df09bc23b8237002e04c4009826f06120c3c23b823703a208cc11c88b1156a0fba1f6c52904f505660ac826102b2057406480e1007a008402e84c3098e13242bb85690ab614a428f850907da2c3c45988b1080f2c3c01081d707de101c4548409086309fc5c9820287df004c01083ee880f075c0ae802100c2080c14a8303061e2df413f43ed82b22cc41f643ef861a0a5410143ed82ba00f4064802100ba131c2b4851f1166225445882d186ba2bc20acc0e1171e004c23b827306120c3c0ac8b0f07fe22c41f7840505a20b3628d85770a5209fa0acc2cd02b20fb41f7c25d04b623b20acc14f02b2225a1f6c2cd04e6032401e802108ee017426385690a3e13b41688b91004211dc45088b1118a04c408780e502050b460098273061a0a54010886f03ae080a166c273174106d603c803d0192066c0da42358902120c204841f0de906d647d88f104d6055c0da40e191aa01e41f7889f15a62c9458288db02ae2de4065803d0042017426184c7099615dc2b485490a52147c2ae80e11622230c46f8409046a0fb2070c89f16f200f406583ef15a62c1446d81570042017426385690a3e130c2bb852901c211dc24284810de61ba411ac02108ee0b341f28234859b008423b887681c300f40658157059a0b44052819d0332008402e84c30aee13840098b290042017426185770a52131c2b4851f08ee03841ad835903b608d613f827d05f208e410181d10469076e237847707ca101c21884450f590386010805d098615dc27084c70ad2147c26585490aba11bc47481db040e06ec17c80e1102d21de282820703a20be443b823491d3008402e84c70ad2147c26185770a5211dc28288e903a2101411b8061030d2c9603c889f16f200f406583ef164e236c0ab802100ba130c2bb8529086611dc21c8375090a120459586f10de60f9459286e991160c843744b2b807a032c0ab802100ba029444e84c30aee13840098b2b16532ca418a888a9657131c2b484ed02ae008459b4b2991be06e40dd80e111152c9e44f83ef160b032c01e819b16092c961ae8b7f11012c1603c815516f206d21f7cb311155076e1f881db07dd0a7e00d804a83b70ef40108505040e076c14f4b0191ee10e4219837515f32a9c3784af78336121424083210dd2223257ac0bf111d2bc612d802103ae0812577c47708060d4c12d8079007a00840aa805d098a131c2bc856909b213ec28f822111e214160108204893f2bdc274849f02ef15dc1a9850502ee0fea44fc89f11a923e602e84c30aee14a413e489f80261214240848308ee23e41ff840315a608cc44f823695a70b4c4694ab396022b5a47cc2d304e2234a44fc017002a0774034889f04ad23a612f8079004209fc17c820691cf0084072801101ce08145c288a282ef10140bb489f809a020c211838d01f921fe23b887d8262005c138823690df11dc58488b2802701e40094869833602c242dcb0f115521160cd86e689df133402e44d58336127623b8844832f218c169885e81472e2c58788b081430984479406390d2239a009c01311a1011e12f88f0802721c405086e70142227c43780bd0042028c00980d51736127442d4013913e09740098047161e2c5405e802111b6018c02e815709aa022442a40a3913e097400980a3032e035426a887c8143028444f886f04ba004c0238b0f162a02f401084ef11f20174474843308760abc43f88da91f3227c0238b0f162a02f4262857909b202b4044885889df028444f886f04ba004c0238b0f162a02f401080a909de) (ReplayFast.packedGroup 6 0x237c58780a1002611dc478830911e60054458819b0dca0eb447640eb81d623c2116c03d004200440da80a300ba0bec46f41b580a6004458780a1007a004c0108359045a018c02e84c50af2149c0da88ad11b623941d58309002a23820dac4c70ad2147c262857909b2004458780a1007a004c01081b5061a0c2414a801504060b540078868836b06d445b422d80222c3c23b83ff082a08b41ad88e4845b004c010830d06120a54187822c86b702840178477116e2bbc0cd835b11e90d660298011161e00b4050803d004211dc1ac806300ba13142bc852705f622b446d83ab094a238217dc4c90ab6151c0088b0f01421b9c17d819b062a220a1acc0a106b222241f6c2f704690d66008805308ee100c1a983ff082a101458780a1007a0084017847706b20484441805d0336041c1adc6cb046608dc0f8821486b316d45bf405380a62342166c03d004222ac0ab805d098e15a42698b6510b1014e1668011002606240dc81bb03560a04050803d0042014c46d835911aa09bc1ad815700ba130c26284c70aee15e42b484e10a4e147c2698093052a0c0c18783ab01c622321d5c1d710d5024e101800f03ae024c42f435b90b600421acc0a1086610ec17b82af163e1eea029c27311aa0b34008818904e606ac1408b0f014200f4010847706b2014c02e86e7023e1f82029c271059a00440c481ab05020084263856909a6014c42f80891625014e26385690a3e13142bc8527059a0044009818903720184050803d004211dc0eb8af10406088c1a982a1047208f41fd883b02f6014a1acc43b08660abc24084850642220c42a831505421ed216ac4c90ab6142426385690a3e130c2bb8529161e2e3c20388b2859f032406588e4846b1214240831504690b360088b0f1156233c0acc0a1108904864338888820f131c2b4851f098a15e426c8af10a0a048447040118026004412c825d020e011a008c011027e004c05084850902041c1908159059e22020acc159002606e423b82cd05a3236c55983fe859b221c00981b90376235401e802102b62dd2008c011017e221a008c01111b60b3444e42cf914a0c543e942cd802604fc0dc81bb007a00840ad805d098615dc44384e110860372008c27302b20044468415981962bd2008c89d04e6235409f8271002606e401e801102a60b3446981d702b22bc2166c47706a60d5c1fd841502f604bc45c4159814200f428e85790a4e088c11e81588023008402e84c3098e15dc2b485290a3e13b4166850500220422166c3e308ee0d4c1ab83fb17022242019c5790a4d0016010805d098615dc2578033000a214a0bec17d00d108d619087d283b70d743ed40a9804202a20ccc021098a131c2bc856909b2147c0908202827f10cc0c841218192028401e800f03ae02c40cd886e814301e405088d0820f0c2418684850866120419282a303290386009802108ee06e41ff8403037610141a988c51142043c08340a98062001c10140a78902120c23b86e881430664070801301520c24187830d052a028401e802104ba0484587822d11b62c4445688c302ae102413f85310a16133402e80a70469048612e819901c2004c0548309061e0c3414a803d00420b3446d8135027e029c02e812103b504fe219843906ea04fa166c02104590a0605f8b17031222220ccc199002603840548309002a2c3c187830d052a028401e802104ba08b446d828111c222cc0ab888d031202fc5a0885e8503008405480e100260c3414a8309061e066411688db04ba00f4242848108ee075c101851b0a3e15dc2b48529098e09ec11e821f0502017405386cd057a0c92140cb0f02ae20fc04180aa845b097423b83ff080610141a9822c833b11dc11b419981522e8446d826b01c2004c184830f061a0a5401e8021033a076c0cc835d0502055c02e80bf1101066601080a901c2004c186829506120c3c5d088db033a076c135843308720dd401e81990de10a0623b8aa706ba08dc44a8017026108b6166820683b709ac23b84c3098e15dc2b485290a3e09ec1018207047207441168aa6833b02a45d088db04d603840098309061e0c3414a803d0042075c101851b0a3e15dc2b48529098e09ec10f8ab90333029c02e815b113902a605488d082e7008446388a3154e043c0b94121898e15a428f84c30aee14a401081d715e2080c1ae8295112e0c0c204855c8153038413788d30152038413988db093a0482054c28101c209bc0508013014a02a40cc88e1037206240dd888d16b2217a0ccc259007a038413988db0242055c01080a700ba131c2b4851f098615dc2948199033a0b5416781d715e2080c1ac835b052a0c0c18781db04fd0a06070812104de0a0446980e104e610cc21c837511b611dc1d686ed06ba2272140c0e104e6236c090815704b200f401080a700ba131c2b484ed03b32cdc44e412181c209cc050812103b22c3c58888ac83b3038413984810906048420f88db087210cc1ba8b31024d04fe378835d046a225a09ac15102b6225a093c021005e22a444a810f06ba1282090c85b01c209cc46d826f04b200f4010843908660dd40908af9024e04d409f889502b60b4459c84a6824f12142418043047a0954369412181c2096401e80a5024e04840acc135027e22aa09acb31107d049e070826f10dd048600d81d7047a012425f84bd0ad2))) (q (q (ReplayFast.packedGroup 6 0x20aa008c871119e120402e81cd027e2c3c00888c7111a22cc0de83e6807303b407e4011827e017424081cd00222c3c031809300721214240805f00c205c201ccb0f09020734049802d090a10cc21d803901460c9456f830281470b14160830281270534080819b1192223c0de817680c704fc02e8481039a03245878093162a00b40538273029a07640ac84c5098e15e42b484d909f6147c1108563161e07641a9825b040a23c444582d307d90046587800510520044057817480bb0174470813f161e22b405188db075a00144168085111200b42428481090611dc07584190072083c10688e3064a093c46e831704761dfa02ec0b1024a00144188085027e028c47b8b0f116603240318b150902120c07581070832098402e80e10241049601388ec8243021426284c90af2156c27d850916c604945b940e1800a20c4016812e8163028c09f80b101c2135403e889281c32c3c03e8882816304fc5878b150162028c07080c900c612042418121033603ac20c815508ee148c02e80270b220eb44794155810a00b426284c90af2156c27d8509024a06040998b63025f03940b9810c824b03240dd84e282432c3c03188bb04ce22c401381d700ba130c26385770ad214a428f80eb080a10c2075c0851696061a070cb0f000a20e426a8826814702c409f802d000a11dc13983ff080610141a980e1105a238444480a301d6237c042802703ae081428d85770a5209fc13e83170476238c09088dc81c304fc23b80b104e6100c1a983ff080a2c3c58a80c901c222cc08388ed02aa009c12e805d0986131c2bb85690a52147c13f8b93040d0386064813f08ee02c4139840306a60ffc2028b0f162a03840428b4b030204bc0cc812500fa01cc5a9883c824b066c0aa813304b60324202805d098613142bb85790a52136427d8124833309cc011802710ba034c055412f84b62c3c0168883116201f401381d7040a146c2bb852904fe09f418b823b116a22bc090c20b00710386002882701c220bc0aa825b004e075c59640b1816206c447040b1827e2c3c05888f515ee22ca058c2cf027e2c3c58a812f010a07640ed8121169606040c38133080a02c403e888681630174262857909f6136426185770a52235416980b116fe220a058c19b16c60034058412596c60494006827d043e02c2090c1550242066445b41db84c6011a0ecc481090a0c8401388b111e2222c0cd83150b1d04be0028827033604ba0dac029007106c644488e503330b4c11a417788ee1b0436282d3075a23ea0bac00508ee20e44138823075a066c0d84173872a00e2008c005104e20a44118307033600420b8c309061a0afc192415984b6017403f807d110905362408485064222a444188b7037a0b4c18a870a826b0b14192412f890212141908005060e20d441183150dc5049e150876e823f1f64025410780fa2232080c19b10c903ae03e888881c3001403e8822815f09cc05340a384c6237a050c40904f9004e131801281272e3408088a880a72c1c2574005800a21c2009c0210082129c578400580f20012008c1bd0d810016008800504b2016c12e826111e6040c07088c504c2097412d88f30142228446f88ed021e21fc02984ca800b234400880a1087210cc2408483000a107c0098b1111b60dd404981db112d004e00884810906001420f80a100262c3c0514013802212042418005083e028401e8021015e004c02e80c911b6024c46140138902120c20f84c30aee12bc07580930042004c45340eb886610e41ba889703b62332002c00500220284240848308ee0ffc2018423072a1d02009c10f006900160508011000a2c3c0098b110902120c20f80a38146024c46d40a396d61b9a049c4090fc5004e002827300260b3c0c48b18802709c41398005161e00440508013004210cc23b843b01d606e40dd8189055e041c049814b024e1ee408f86da8127004401e802100ba131c2b4851f09a6024c09388d5014621b2093c8c90542215a083c8b7116621540eb8b230542135c292820281d709c41398061002200f40108481090611dc0938b8d00ba130c083857706a614a41fd8405084609fc13e823901d623d411e8051109503ae050831102b2238c470823b01d62372093c27104e600145878011014200f40108481090611dc45688b7115222cc0a781d700ba131408381990af20d4c14b852707f622d41118423047622bc075c2090e81001600880a1087210cc240848308ee001420f837501d6032c46d87e30812225c4648b6f06ba09bc3eb83ad02e503ae0088005024e00f4010805d01d6131c2b484ed03b2236a093c13511b503ae0088477000a2c24219843906ea1204241841f024e22ea002c0110026008423b8273000a016406582cf114a23240dc810f037603ac24f88b681d711dc098812f01ca04cc0b840058022001408d80eb167e054c44b40eb800a004c09f81b9037609c400888c111a6028e01e802100ba131c2b4851f098a15e429380a103ae2bc4113835302ea04743734005802604fc0dc81bb002200f423b8b09004211dc4548895029a043c02e800502ee130a029c19b0c6100460098011002b096412e825b008e0c2400a88ec8023004402980c90501014e0518011002606240dc8053161e11dc16682d08147014c008803d004206d4051805d098615dc294822d01d6) (ReplayFast.packedGroup 6 0xbc43b145f785da0b9c17785f691270e541b7489188a60daa3dbc287050a1eda447c2b50c252236238832b077e12a2444c56b0a822a5a282c44b0a09221e1458018910b025c42f488385021552440caa905b521fe0fb86e290ef0e142064873833615ac1ae4727856e1c9a438c07f11f115f61df857c90df0ef43ff486d8ad6116a407c2b905661cea3fdc80f078a1fea282c2b70a0921ae03c8844815301e4054401380f2004a2bcc3bf0af102e60d180b88b070dec2c1447f80e611fa434c4950845219e1ed8422899701cc26543ed80fa0fb21f3c07b07cd040e12c81028773006c1dc4865892e20722c0c3790b01156617385588a2f0f4c28b483d86c220f242fc2c105511fe61be83cd0ab50d0e1e283428eff15cc3bf43fd84e20ec41fe430984e60354184442181ce10822aec55d033e068c2ec46e18c32068c37045f585c217d23c5ca7114f60eb451e457983d615e23c1c85f0f160f1c1e287828f17217c3fc83cb0f15217e1de83c1077e1e1234dc69b07921ea22fac2ef05da17d2226c44d0896203242dc75507ca1d6242cc455065e0daa42bc85706fe0e2c31f48578c860e043a94855810a061a429c74d071618f2426c379070a1d4a2bfc74d0afe1d22425c02901022b1a422c31704fd210e040805081730b9405c483f8676006241ec435087210f407ac0f5021920e61e58342906f0b84143828e906b29e453783ad147520ce06682a1011d20c60b581a5038520be0a0804e905b261c05989f09057030407146c185c21b02414c521100a2b3c3778009011d209e19583bf06890dce21e843505550dbe1b9843506dd209606089cc9047031c5a0481f87b20d4240ec17b039d1bb622886ec90370a141474819805600a404f481788a22bfa3ecc16f038513e60e984f8896b0cbc1b840a9896a148405443b387620ecc1b547d780c2100a3dcc1dd045d07960f2843e8843054c084441d883a121c2104543810206d2285c50b06b908d611a85428eff112422d476f88ae10fa385c32b06851b8e19786e28a7714ec1a846f583e60062379ca1b144a0eb451646f1889e1bb624984668dd3055c58e46e585e6126421846e387220d4236dc23d0476252a366c281051d106e1f9841a8d97114c15545058a0a05d2364c32b06891b161c583aa8d830a1c148435f86be10fa35fc499064918c655b81ce853f006c0188b67053d12b625682908b9f12ac0bb45118a2205d2298c531051d16d62a7819b08560d122c8c5750755163e2c78311062e283a2c7ca81062a28322c2c13d01df03bc0954583870a1d422c0c3c50ab515fe1bf837b0e9515f61958aa28af72a841d5457986560d1a2bbc40d095615c227bc4f7040515be00d823d0091088e16982228ad30f540aa45658672158e22a843e8abf01841ff455d8b9e069c35f455b86520d122acc28505660a422a9c4930919154622883990a9b123c233454b87a212322a4c3d90845151e124853b83ba07e2298c2810361149e248848c8a4714d42a78343085e0a3a28fc39b06a10abe04b8457055d146e21e835103be07e228cc457012e064a28bc331027d099e13381b08a270a042b9845e8a2314dc148450f892e123219ac3350666006216dc2e105b5142e28781c08a132d3422d45058ada117a281c49909190b6e14382da89ff08cc11b81dd157913ee2b3851c847f0cdc09f407180e208fc00f804a823f01c411f801f023d13e600e820509ef014c01844ed92ce09045054323858a0c7e1918489063d13a6039801f0482012a24fc3d3093d083e10781b489cf035418540c9867e0322271c2f3049d137e55f81f889bb0a1c16b44d9830a135624b81ca89a7097c13644cd8056034403444cb803609040188b67009113261ea814c898f0cc41a844c581aa2b1a261c31704f512f60e9820289670fd403444a7957e07f2252c273080112860c6843e893f0cc40a6449d87a2053223fc241009111be18b80de88c3017c0dc445d83a6081221dc3c5033510c61ea848c880f123c236411f8076047a1f7c07904f50fb612f8b7e87cf053c5c343b980762da20b9c02902e50ede0608872876b0974282429f80760a7a018c021006100d60108034875f11c41d742d788e60b5a1a3c443068d012e01d804a824700fc09140ad807a02b2102c0270409089602082248407009c1014207804e081a082c025020904260128108811f008c047409180460242046c0230119088e0208222809300ec0244293888a0a4a148c44505210eae220845c85b711cc16d42d988e60b621aec44108c10a3e222828e86b7069454a434988860d221a1c44306850d16221834486b315bc2a8419b8afe066a183c57f09fd09b62bb826c85f7144c28842d58a26140a168c51309ed0b3e28984de859b15342a542818a9a14ea133c54d09b908d62b28558845b15942a942278a16157a110c50b0a6107ee285851883b7156c2a341d98ab6139a0e6c5790a2d06c62c2847e833715f423f41998af611fa0bbc58308fd05d62c0847e82e302240118b0c82b311cc5b0415588ee0eda086c02d0219053623b83b8827f11dc1da404784ba011a097c005107104960028832824300144144107800a209a080c005104903ae002881e81c3001441b40c9867a0062058c499153502be1a781fa8147017421980990329024e0f8824e80c72d5c447405d800a)) (q (ReplayFast.packedGroup 6 0x199a2a5c4770a952da624b83dd02f6108a5b3c1eb107110ae2158aa296cb122412b4b638fa6168e22487db08961eec2d1844716c3025c15f88ed02162d6600c828b05552d2e19c836a968b0cbc46445e985de17a25a1c2f90f9d2cd622a8192839305ec0e4402d805a2cd25a0c3e3037d2cfe1c48652967b0ad414281eb05da0a3a59cc1a50d99197632e87e6960b1224127c487049d23a6239844511d1213621a81908b0701ec582412785a6049a269c07d09a515fe2bf8583109a1d6a59bc3fb080209c40a6487d80ea21f259ac0ed16290bf618a82fc96632bb41c68038960b05443774253892a21da005c25d01820a6c129800b1609094e060829b04a5117612e845c965f0ec4098482384d2208a595c27306192ca606281b2964f01d4018493582ae24d2129c25304052c96018800704092c8e26b8525040d2c7e5688090963b0a841034b1b827a0612438c40910e1021e01b80868367097c0d94b198186053c1364b15957e0062589c06108012c3603f840b04fd1fce13787f286bf0d8c1af4699879a0f2c34c499b8622266a422c25d10890a7e036829e961308ec56383ad0a5600cc1124ac784762b1a1b6c3f306d92c1658e825311e3003c1014111822223c22e6c6ff034e067c2e645bb834a069c2dd42c3858e0b0c1814247848e2baa3b2c2ef05e21d92580c285056a0a424f0c0a513c122c617581a308ea0364458454d88a2153257dc0b301bd2be6013807316592bde1ef835095eb11c41e082f10335244e0d482eb033521de245841890130f1443b405380a62aa228acb070a2902a603c80a88feb0f5c19b81548fe7078c11b412183420482291c52310d9032e06380bf0196266a3dfc0210046009c489466d818e02fc486466984e60ffa333c3370f7d198e1f9823e8cbf1114177819a86f3197c3fa86630cda0de4334465f8fe6199c330837f0cbd199e1bd83850ccd1fce1c1838907161fca3fac8090ffe0e043fa480986fa0e1c4044115822a00d2577c089011d02b604480ac95d709bc3dc4ae788b20ea2571c1d704c6081256fc01b0061255601f803d12a907ee0fd84c095a71244192446f80fa11ba0dfc3d3037d2b2e04b809e958f096c13e446d891e11b209cc13911f50db619b836c957306ac07f81909567068c0cd40a180fe0282557c25d053612f2554c26303ae080a0dfc33102a906b60d681be954f0ba40cd459d88ae1672550c3b104610566052815881bb01d406e8b350061283e256845a90fb0a84001484b88aa2bfa414c23307b613fa3dfc3d1141d13de1d8887c820703544254015802a097408144a388a21efa1dbc0230945094e011882884a3094c245825081530074018400381522b3c1db800f000613da366c4430d992a6616082188b6b110c2da417982f201a254bc2e302e92a562a7834894f305bc5574a7181b20bac18c4a6f88061062524c287052528f606a81b8917711541b846fb860609d237cc457117504e607688ec8243047409c41078df20ad437d40eb8242041c0754a3b88e611d43734a0f87e6055220ec7d70839145e29d8516941b0e34211441b87b20e3420d4a0b88c206024f8c7d7030120860308180820f2bec4108137020d11fe00f847e92cf077400c4935875a048a497c1e3045d2326464876e821f24d4524810f144d238e02f88e291f7043447648f591ea1af2411c2a1104521ce220887291ef0f3c09d48a38eaa0e0c32242df85be228a47ac813023a1bda479cae7002123c649c8a4d021e28aa3a8c75f0ea21cca476c45715c5215e15782ca8ea30ae43a3411182222874089892e8c83215c320875107061d6a2c5c5af0b160e0c2d541118222045448f470b8bea1c2a114cac509fe08a456548eb8e5a0ad439b48e9850e0b840cc48e787120e143204359877e0bb41ac48e588e21eb245ac1eb0e45066645a819884370b1410d48e380c20c3211ac2351531238615b87948a0b110428248df892e2b5c0e7483f867220fa3e1c2b50f8522a645480188cbb0e2432e48dd802e03f2364c3bf0d9123561c4865691a70f6c12b48d1860e1432441c28b0ac90d66221847106b11b2622d856b0a9e1b222bcc8830af1228e45187a085bf0b9c16f879a8727123c22883928fbb11cc23887dc919f005c146488d8886223241bc1eb106e2336441834891930a2c55648c782de19ea462c26f0465230e0b4840c91770a2c21f48b58a7e0b62407c16b08191dfe13782308a3f0f6428f4531885214c22b1c32f0ac51d1623888b48e6b0a043bf469b8d360ef41e1869c8e4f1cd440787270e611cd63958745056a1cd2182c06106091f7e23984710fbd22e645c83c107861a6245cc6b9079e1e32457c8af07860ef435d48b780462c6a356c3bd07861ab243fc3df10fd22d623987e091670b2456048b1833614340e148af90220f2435c48ad85120b5a454c455067610fa284c4410a11187e1ec832f071a0d422fcc61f05d20bac2fc461f8efa0bc430f489587b22252385c79b05c61db22bdc3bf0af61c2a366c3cd0335155636685549113222422d48a7850e14c2452c1eb0a45228e17082e70fa52286138841888db0b24236489f86521124575489788aa0652298c4450a610e4e1c9846686b30d640ba41e583c6079244ac48f073210623b1c2b505721ef21acc3590af117de2fb87630be20ba4302476385d6) (q (ReplayFast.packedGroup 6 0x10fc12782830f060662237c1d106a609d441d846f10f1075607680a184c20d4c1f1808b166a2c4443180a103aa081c571845d053629fa0eac0c713d227940ea8261108e27644f489e5081201fc58440c784c2008c01e80c7011221c41db884f80fa2802025c26101da208c1c8803902660e541a98037013a01c40458023008e00a45878b1b02862c2c5c4886304a2074437d830f01420814025803d018e022443883b700e625da025c84713d227944ab807f009502862908805159e14b40b880a1108f27744ea89ce9047011c04e82108f7b19bc35d81670e2d1ed6471831e824f29545288a5d14b6277c11d81268f47117428e88050ace14b42748ac713051c1622b8b588df3110c22287a28097007c12d823d04f62d5402546dd807e00ec02089748db701cc03e89688caf1f3c384816f0cad184e37c801889832e445014397807a208a189c3130536048c14c8a5708122a32189c023072e0a844f78a93062629721cbc9eb15162954189c03d10e109ae22586c8841f0a6c5c64173807e0526013826b165901c604e8071008e0842038c0ed021a00dc107804701da00a41a9836702e60e5c1c88365013201c417b885f064605241898861138226e412f886308ba2714402823b0a5a09ec03e89988627048c3f882f7032606ac220801905be0c4c3da86130ca61ef423983c5098229e438244c18f6a06dc36e8069014a09d4427883a86270a5c4d8414985ee2174189899a80e30264076839106ce00e41b28361072e00dc0b9820f008e00a42608071028a214418188468173068c05c407181da011c01b820f06ce05cc1cb839106c20d9401c8099098204cc01481490906051c4318070823f069c44640718db6064c1a9801910a2074442380d500d2096443d811f132601c44d5411f82a21024091811e90f71b6c4ce89c900e30c5c038414981da011c014814904a2095c2428863907600620a4c0ed008e00dc107836702e60e5c1c8836106ca00e404c84c10052052400c883b08ee2314431414981321bea079c0f302911bee1b280ed06ce064c1cb803702e600a437d885509362c4443ac2f509191bee0db88510df601a2260c193026600dc1918ab101aa10fc14184c1027a051c5a888550fea2af40e287f30f061b6c0cccabb0bfe1d143698441034606643bd44c182662ac418783530052006403481d11076096412788430db601c6038807300fa251a038c4c104f614b4297880503b2081410589b5129a01c44df411f933227044d589b9138a26344a880bf004e047a42ec3151331214644382aa908f271c4d6898b139520ee0f185648fdb120c58781488db71b6c4a18241129d130625f84c1100a0884102827b13820c5c4cb40cb8116030406580cd13a50236060808c808f03b4023810c8c231fb4046420b94aa28044ee8977062e2bea0cbc2b50572194a023c029041a2e5422a8353013200dc10580ed00322c540c981d103e207740ef8b17098a0144365804708de21e4427886110c6214442e883b032e0a5c059861088df135c590852509ca081444588ef108e21d4059846e90f305c40488879053221ea5cac45501da0dac19c801897270974130825b150d2e460058a58971f09ac591cb230121262e204812292170984204827e8fdb0a6c59147cd81da115408647af95da026459a424b849601423cfc4750ded048e3cf87ed0f9a0acc3d740e781ce054c0914825904a02fc0638990904b20944c5466d8cda2454060890a82530f5c19f812902a9275600589de931f27544ce80bf131d275606380c113a92d3e2208b4e954309c45504b8d897a13ee27d84e897170be439e4b8980520062577c57f073e29d2438c26110e1136602f80d109b22bf2568cad115dd2e1e01f814b0ddd0a2624a82f308460954041804f04a908d614480a5046923a613887b88a23110c1e2826481730a1c052847511d2144418980b8970b0f145594b8383ee131a5c0c2b90d812dfe3d483c10ed108be138822e96fb0f1c1e2878893e7277c20489f296f701bc02546498ece0ef43b446478c8e0f143244b7990220efc4004afb817e2bea407c3c9101d22961e588a48557114c1554b1d84d22c72005c07d00152dde0608090908b01f442241218786048208ac0770229028613080a0889f124c22744bd84ba12f25a5c45316952c2e0a08ad881d72c2c07544e387b6138a56fc06d15bd131e1e984c68cc70f4433149558076255241bc3cb106d04d6179813495f701bc57d4aef818e2bba127c2f3049e0c925bac3b102592dce21b81948a470ba40f582b90a4519a6197866906d52dc6222851083330b9405281988aef15dc1d548a585da2292227c44f08d12dbe0d483c902e929e60d38a789567069c0ba4a83892a0bcc19048b3872e22ca0e4c4970391283e1c786ec8a03203440a83e5102504ee0d4804505e2140409d49b783ee147a1d7c401027d03d607a8194846b087c11a83ae930f05bc31745cb8e8e0adc39e449d819212722dcc2850896283a001c25d0005037e06080de8b6f172c2dc819f0b6d172e0d281a10b951a060d481a70d0124f611e893c92871b6c4db426588ea2aca11bc23704a1088e13282229153261c54184cb1285099e2b288a88173068c13380b896db19141c4874e96d7069409d816b02ce19ba155c2c105552a6e1ed849515350ece1e886630766) (ReplayFast.packedGroup 6 0x241a014c817005103ce0e981ec819b0a145b840cb8932072a063c3df0161029e1e58058814312640e740298b2a00a42d3881905622bfc42585af0b3a16642d5858b0e6a1562048c91b062a24da046c2dd04c9016e1bf805a80e30f5c24640638742085a02dc449077a0f942bb405988e62a5a015c3cb0a4500a60158029058a027a02bc495083d012e321875306fa1d32023ca7714d609a45358a07136621f449c403f8596008e3938a74802b0b54090400d801a239c429874a801b1d6c42983870c85002600a8aed013200fc00a81b5005203b455b80610012029c57683690c26115404c88e300be00341b2835300d6150c376809d17122afc0ea81cf11be0c7c128848700460d4401c813304a2011c5488a891502102c3d140478ebe1d045c587e70e561c7c4738836807f06d42308b348047049c4d5400d802a2adc0da80610012029c576836906ca03b415880290c262b04023400981da00540da8aed08aa0d4c035806100be2adc2a18029172a00fc02d8059056202643828009004e0034011804b134e26544a5840900762ca418689ba8097117402b88051292251c29683171215008e4a980571379003612e800b0536024410388050a5a008c13d800d0195008e158830f061625ac02b858e801b242c13d89ff0482257a004c015036a016404c8543156e00fc035800d129a25944c089770046030418b8261121614b42948b2104da0024046400d801a02644d8400d802a150c55b8aed08aa00a45ca805b007e00345098a090482031c4e8400d94da00540da806b007e03040458023007609841db826f04da2d1c00684bb09c213f400a8543156e2bb422a8029172a016c0258aa5026613a4530404b802a016415881b515da00a45ca8361156e150c59a8ae90096276410589e9026e24d202cc059013a29a202cc01515da00a45ca8543156e115402c805b869e00e43f684a680b300542a18059013a25f202ccaed06a6015c04e8a6480af117402b851d0682159c01c813309d1015e120801f03a6117428a81ee807f005455b803f00ae01640a8809d1515016604e8a5480af005455b803f00ae06d45768029154a018402f854300c603b4158808b0e0a015c0998b0f00b6016422a8353005a218c18680a102a227745298a5705a61d02031c03f002a2adc04c89c302a226a2025c0ed15da11540ea40478f6a1c9a01fc015008e2adc552803e808f00a400a8aed01da2e540238143161e0d8422a8ab70a8603ca023c015156e00fe01f804702ae054404e8a32808f011c0a5809d1489011e04e8a5e807f00545768353156e00fc02380991346052c4d74047802a2adc0ae815702a226840c48a2e807f016c02c829b16450056014804700e2022c04e8823002a016402d8aed06a60e441b28039166a00fc0a2814110860ab4588823903a220ec025805705362c7c102405780ae29640ab8a3080af052c0a88a428097016c02b8063009629540a58a4080c714844028acf0a5a05c44f9827c807f208c00a8aed06ca0e44038809d006e0e5401c813306a6016c02c8047007e018c0508a8b150a262427d804a8143028404481710c22134453e89810ace13a2050c9ed13ce083c4ad406380b601640ab815100c60284066829b171d03364ee8b1b13b1028604481710c221344590856709ca082c58d897309d228fa031c06302e2135c590852509ca012c1058b1b1481018e4ef8b1b13b5012e22e8ae314fd00fe00a8aed01da208c1b2805b00b2011c01488630906121412b81c4802b208c01b809d00e203b4014804b05ee0334031810d07220e541b28039007e21540a281b70142218c1568069002a11ba050c071009603b40868823072200fc01c8147028a0bdc191808b008e094437d4091819a0a8458f8b1c807f0664076882300c604341c8803906ca0d841ca88b306a6062c02582f7064601c4045885f019a027402380291622075415681d10142210c11c83130122135c2928b1d007d02860768365072a22cc1a982f70646022c42f80cd0dba05e401f80a1029209e409186da833303b44118063021a0e4401c836506c20e540c58037161e2c2c58d814301e70754079406380e2022c59a8aec807f00fc03f884e807f097c066802304de27b442389d113b2102401f81b2809703b4086804b047206641f1804700e20274411835306ce0d84076884304c2022c03180c1038a01f4011826f098213bc1db8525001e08144f4823d12ad130601d804112b109be01e88b6838b03b44118391108600e41b08367013a01c401481d5055a11dc462846f0465018e01481c509da214403181d5887e078c5c441c5847a08ec4b14199809608e4411809d00e2011c57683651086032c0cc800b150a09044c4419994fa09044c040cb942209044b6404b8096032c411809d00e203b4014810d02f3022c076835306ca2cd458888631726263c0cc807f02f22a3c543800b142906662608a5e82f3010401184ef076e14940448ae313d903ce09f80f28197208c01b80710116011c076802915da20f4459836707220e541b2818510aa2c6c0998145028e2cd43fa88db038a10fc431828304a21e0c0cc86fa8097208c04e8071008e03b401483e315da22cc1b38391072a0d8401c804b0fea075442a87af036e0514130813307c6022c428801902f209bc065846e84df07145ab830304de))))) (q (q (q (ReplayFast.packedGroup 6 0x114404e809b039e01740ca8b5101da2bb42378a0f094e00e40a3855304a20bd22edcb430fc5176639b872d05661d0a1e0c0f9013604340ca430988fa0f0418485f08baf183c172879a89f70f2c27d455785c218721e0c3c10aad174635082b50d4d170e1df8aa28b7f069c0d280d5056a16fa2e0c7a5056a1f122dec14104a112ee22c84ba8b770f7c16281f7157a2cec10945b7806e05722d9c1670d4516be0b4867e85c70b9417185fe81ab069c0d285bc80570ae4015404b81aa012a2d5c07f121510ae212842a85fb097c17e459d82f62cc2261c07d0985000e03a80028b1f11dc3724037866600da229c4410df10d0e229834288f300ec57c442b88f210aa03dc07b1631134e06284d285fb031417e44c384ba130a22fc45f05720adc300458b8cfe06a42ed45658cfa06a42ec45438a861a140d485de8a8706940d385c284d700443ac874f04d61cf228fc73d056a1cca276c5430f4912d625a85d1035219d225ac1a103461702242c4850ba2069c3614485833e068c2ee4483858a1afa09ac49902690c261728760860b0c243b28304885b10b430482ed0bf910b617782f10ecd0e0e3ba83c10f910dfe24282b90f85021e0bf808686f71d8c2dd434784ae147a184c7650c0d065e18481970bb90cb63d382b90fd10c860d48678857f1e2417687a4857b0efc35c428f885e0d1a145c28b0d1a0f04347428b87860f3c39041f582f21d1c2f789130d25065e0d4868281a710b4147403783ea2bda014c649078e2dfa008c0d300220a2c0cb4011806e115400880d306ee00a4243848b07a619a41904029806e03e42c5803706ee0cbc1a881e901f6004401482bd071606cc0bc86370c5616cc31d858f079206a445342bd81a61d72014c0f9057e025c01442558916121c19240118022034c12a828b87160e0c40542558022034c0cbc66f06fe19aa075c1970b5d004601b80110a2a00dc075837708aa1342075c377042a004601b80fb006e00441dd848307a60f7c075815d0aca17dc141874509da11643938b710e6503ae01b801109060cd2008c037065e1154069837706a209540308185036a057455f804f03ba03ac0084255806e0ddc197835101a6116415e825506ee07e41458b4b04ce11dc1ff42bd806e0ddc197835103ea0572136c2bd0431034e01b83d901a603e42c54235865a08d2069c0d301f600da069c03701a6228c1bb84550c3e0dec0fa81df03ba015425a885904ce00241fb801101d609b4505437b865e12541ec837706f61554433828907e60fdc5a8882881a700dc2ce80d28b4f26144f780b3142d162e1bb858a8b3b0ddc07c82ad04ae207a2c5c257055a0d421fac3f50f71063e04a818e8a2b07cc0ae44d1801212d2242c7a1056e1e6222fc88f0c0910760278b5108390dee0fc881e81a7034c45142d386ee0ab4169881e86e710d40ce4237846e2284128419d95da0652069c459006e0f64069819d04ab115422f419d86f600da069c09708b200dc069837706e60f6428d86cb10ae28f428c40d38c3e07d4197837708aa034c1b9827907b21204242819d0a922d4c12a437386e60dec22a83d908bf0ddc28d82cb0e4e12d4004812504cd0dee30f832f08aa0ddc0fa8371021600621b9c37708aa0cbc069851904db06dc1364309834a069c2e0430585da17ea10bc009042d0b9e1e58aa6833316dc2c581a3035219ca01bc037033219941c187f683330dec1c4866a81ab0664268863c80bf017c18240d387ee0daa01bcb6d0a2a00dc17380d301aa0c241fb830c8613034c06a8377061a178c1b940d388aa064c0c880d3061a0fdc2f142e796da00dc18485ab06ee0c8c22f856b0a6a16742d385d70cba0b9c40d81e90bcb208c10a45e3821611541bb859506d50c2619183088baf19441c487a486130c242d783890b7723843ce45af8c960adc32643098ec60ad415c8b3e806f11541bb8097006e0c222d5c44b0b4f23543e2459d86ee0c2c45d459987b60a222cac3390031163e31c82b50c6d162e0d385b68aaf2bd402c86028aab12541ed841886e70fdc1b74309858222141b9836b0612146228ac51507120e14337403786ee221418082ff00d200dc54c413b879e04ea2a1c2ef05c2186a291c8e30645148608588ba8a3b06dc034451590020e2c33244fd834e197a27dc1eb069113be24a82f3064913b636881a30bdd06ce0d984ed0bc912ee25d85e489db0bbc172872889af0fe403444d187061d22262c4c505e20bac38f44c58bd60ba42f144c1898208f411d89788983298c120897a8247048c11d8241121112ee2f682b50bcd12ce2258b4e805300a4382449d8052184a237c02910c50ede014885086d300a456e4367805212721a1c02916c10cd60148b44862700a4443430b805220fa133c02904cd0b5601484b285a700a458a42c78052259a156c029066909e601488c884db00a446f425780521bd20bec02902f9083e01484c4841700a456b420780522b22102c029055901a60148068803300a400c41ed8b76175c0d4867a83ab0e1423e81eb03aa109c2148555068500ae17681eb0056109c214855510710756452886c838b0b1c56941b385c217a200ac827002a155a0ccc38906f618fa0bcc4730e8105760148aac82931cc445a874c819300a4064414582362d020a1c3db157904de2398aaa824f125420c4123927a) (ReplayFast.packedGroup 6 0x63a163c7cb056a1eb2144c72f056a1ce20f1c45901aa078c15a858a84eb1c2415a870284e3109c0bf426f8bae0966177855684ab0b5c45682870f2908d611a83c9079a1c3a11ac687078a1a0a119c3f3066e224210fc7d700ad085e3c483cf0d6907d63ab8723043e1cfa0f3c1f503cd07f61e283cd0b8907d60d081a50d8d079e33b819f0d11074e3d585530db101b619c806d06d5062e0c581d30ffd07960f284770465048e09187e883c716fc0d281a70b8d074e1e283cb0f1d063609584c881ab03542b2418b878e0f143c3418988ee10c20bfc443095105ce5af87d480cb16140324157825604020a9c22b0991050e55f821706e104b623a86ea824b04941e483c7078a1a52092c1250d660f3c3c2412587960f3434b41238fb60be43e340238246008c00488ec8247017409180f70046028c09c4123804604e40118335022700e447640e182221912065c1a9008a23da055c30105fe082a051c883003102265a881ce80db10dc0f34025860601b2011c0230bd618c40da849900be0b2c393806c80470094044849700460f4443281cf039605fc05181b705a9028e0488ad9019216dc28b40898046009424b83d1039e10542c2809080db17a45394025814601b4376802308ee027c01281cf038e0284243818d0e4e02ac07d85b70a360222055c00d14e90096051806d0dda008c5a88585004a0cc41e985b7015500962c2800d004a00e407080fd067e22ec0658101966e0242065c2550e4e22a44168a18804b16141eb80f7004a01960488401166e0cf4032402588ee009413340a380da1bb401182cb0b1e02842c280a306620f4c055c53b093d028e03686ed0596008c2c7800d0562179a048c0c902a901b6011847700da073c24983a9074e03e407d846f0256127a036c02308ee16140368091089e0f02036c585004611dc036809187520e9c24f80f908dd01b62c2802308ee118c1e08337071e10fc0658025866e0f5c10281e30299008e0118025092e18c2012c0250046125c0e781cb00da101c04f809101461c9c055840304e60c7a055c4070e4e125c43b86be81470634203812514ea012c07c82d2812306240bf836f07ee1332036c023092e073c0e58865004a026c0368091015604041f18411014609c420140a38046128c432802501460a24281828b0636011c00886cf0ea61d5c39d85ed0e4608d439f41018046125c03680250156128c158855508320f6402585e68157008c0128865092e073c0e5806d01220dbc1fb855e812305fc5768039031606dc1ec861f058e0a2426f8b5d015501b604d8023092e072c0e78b5102fe2194096802503760b2c3788aed0c8a1d64036820f080609c43df82590dba011c0808113123624444948905012203040a9834c82272464491890f17322492080c113144627dc4cf8a290542000a036c419112a038407e801700da040409181fd1266246c49d8911125224c403e835703a603040b941239232248c49089271206243c48e81d304c20d540ab80c108f104060898a2313ee28b4510807504c20d5427c406d87b61e2c3bf8046804b008c24b86310046125c0e7802302f6009404d84970396063426c8481025a2d4420a81f5080a0404187831f02862314186825900da048c39187210e361c7415a83ac820305ec240859d16a2105420b8727024a143c044843d06ea0e942f1815c81132b3421f8369066603f2012c02302f61204096859d16a2105420b81f50376027c165827501120404187895509fe09640124101861e101427f825900db0404036807512c1040613f852d16662b7c054897881130c3c0dd81010a1e0c6c27f8259011224744938157072d0226412895504de27e44e6899113f627f44ae89f501120a8403686e884eb008c0fa809f0596125c0e58415082e028c287831b04ea157e0db820a84df01d42ee84e516662b7c018801d12e10096012866d03fa157c1a6890d122a01cc137455f8cda240447f88fd00fa09ba240c34f01c10d360378b0283fb054c0ad892c83eb008c24b8ae10046118c1cc80cb10ca008a070c8dd03f9008e0118758819700e401fc09b0329008e0fa80230196004422c8ab7014200fa065c1f515ce008c22c80090c620e9c24085f0804707d406580e1069a03ec2af8022869b038406580fb069a157e050831f11c606121a6c0cb01f207d422c83a701c21c9c092834f08de0d340e78b050e8e1c9413b875c869b1c9c1a780fb16a2061402f85e91282261454085a70995038606581f508b20b2c05080e10022157c135c3fb0bbe29ea070c0cb01f607d422c82cb01422d440c2834d069e2af403084ff09821c92065c1f500222b9c070826b013e17f4065818d0bf603f400b828d159917ee24c801115ce038454e851f0bf517f613581f515ce008e0088459004509ae0fa82b104d50a7e533897f04820a7a2fdc0110bcd157e07d81850abe21622f8c56301322dca163c2c703ba03e40fe45eb892618c205cc445017117a63a08b8b0e8d179e399874f0e4a20dc3a043c189262b841d184630781178e17a81e304a10e5e4818073072d0eb64958945075a24fa1cbc90f122e248c1cb89248bbf216c3ae45dd80ea038a2edc5db0fdd07d60fa84a30ebd154e08e869e83eb1d7c2498553089e0fec56183770eba0ef442d88d9074603ec0e7815f081a07d42b045538926)) (q (ReplayFast.packedGroup 6 0x182040c017123e006c59384b10ace14c423f4017944602044b78017144e004c05b8a21016a09744fb8017144e130c296852b100a159c05f80070406013614d804c817f02044b7806113ed02de4fb808112de0904261805f8a5a2014557804d8132267a00bc09d009a288c00989f712de247c12e82b100d6226c27580e1097e14b402f8a21002e09ec05ac239047a020e5758a2480c301ac298804880bf2b7c25881cd095e2c1c00d825d0482132c27484bd04fa03cc05a80b707920332026c0130102020c48f8a1d004e288402f811514560824100804d0901017e0098a230102247c4fb80e1004e28840418a1d04ba01ac03084af096e12e42838221017e09f413f8239061e017c08883e709ce287a070c295054602be001899e80bf0c3c5838209015e289402f8295155102fe58380130102009c5108083143a247c51184050812102c5168a2b041212941a98af10a8e2892013c083143a020448f8a2304ba01ac00e80e109f200c41a984b916660884013840508121294516402793ee020c50e825d004e01ac44e8ac7144a275c01e80bf0b062e1c516835f1435038604081e9010608540704017861e017a009c01314520c544fb40139452288c009896f13ee00ec013825f00d6031400b83f309a61bbc29484eb04f6247c11c823d048202145128a21143a102c515820d015d005e00b825f0462247c0428a1d0296286c0f2852b006613dc51281d7047a088c4eb41e580d6018413d827f161a08e411e840514560794512423184be01ac03084eb0a5a09ec11c823d048228943dc8a20802f097c0358a2d002e2874042891f04620d8e512823d076a09ea118ca2d002e2874042891f13ee009c118836307da0ed6275852c86c7005c50e8085123e097c035806107d2136451084eb0a5a09ec11c87b88463247c4fb803b09a612bc56f40178076009c0a8840907e627da009ca23004e28a40418a1d13ee005c5128041002628b40a8840907e5004e5148a25008227dc0628083143a020448f802706c6286c0a5801304620fca1b1c14101dd08c61a984051625005e4fb80c501062874013825f00d6005c25784b916662c1c1108b87046209ec2d58a1b03a208e45508a2c802f27dc0628083143a009c12f806b00c2005c13d827f161a16ac11c8405145628b40f28a1b170e0ed4402823083cb2a841fe836303c90ed64fb8081123e0ec60038b268463020c50e85ab145a097c035827f080a020448f83b506a62c4a00bc9f70102247c0358001010628740308151029628b450d83b10a6608c400b8b2e8a67020c50e814b14360544516804d16e90006010852d0a522ccc269800100610d7e1d887f306be1f5a057c1dd015d14c605989d680ef14a42708077062e038c0b7886a8a2f097403c827b0a5a20145998b2484030d3c10045098646008a145c37708820e6c1c6845f05162d3227fc36515d913ae5998ade89bf1c9c1658aee893f02cc4bf44878b02176a087c09b021d113639e844d00961d543a787590ebe0ca42e1430987160c22094c129085600620b5c16b0e1e18cc0b4868288bf0eac2248754869b117c1a64369957e0da2209c48716c9103e209840e875f0044138417382e61f1215bc2b7111104fe064813e84a307dc19889b710fe0f7c1d7849f00c220bc12844d984822ad422e4269899e2c1c150826911e220ca0a3c1470305134626885af0e0d12462488a9c83130bcc0c444d182de16ca218c43111d90abe0858519147a0aba199c0f9066609e20b5c16b02ce2b6a0b5c62d02d619820acc7a502b21edc14841598a6614fc0ac87e689931c8c254c5ed0d22059c09d43338666006224cc13d0201124e57e8821061905663e286250dd605643ea44838792173c461447983e20942085c023021604e2173c44305cd0db622a8667154a0db2234c4750cf1119e228848f072611a40cec09b03390b262c382c90045118e247839d08cd116e2bc83f4889f1e4c0f587b28557025404f410b812e0aac1db810b16e5054e1f0815304560504562443783e2054c11585bc81a70f1417680d288630024565407188ee01c2215c47707ae20ec11f440388ee20ec33143f98fea05341fc892e80cf019c20141d584560062069c1d501a505fe1e6817e882f1c4c31a87f90d151006200802287ef0fdc449441182be02820d1c60703461b52203c1eb152910061ca8b6887eb07ac149433d85e209c2069c1eb01a508ce1ca823282a70cf40a943f380fa2ca21e3c20d09a10f061e583c50f2109c6215827087071ed40c3402987060ad401443ad86620f4c0a683f5037d0e5e23887ca81a71104069856b08b6109429840d38a6a034a1c1c383077a0f1c3b9438380520ad41c141858a46061218ec2090639034e069819a86430e5c19085d484e309c45a743978342068c2e4438f80460b7424185f686eb09942f9436f87a20fcc1ca8126825704ac0df436b87b20e6c4344357957e07fa073c4eb01cd0c261e48308868f0d1c33083c70c8d0ace34f86a505661aba1aac3cb0ed10d1e1e58646855b03e415640eb81d6196c32a82b30c9d0ab61568346869b188430682b30c2d0c260b4857685f30be42f081a30d8d0c163fd83bf10dd0be60d3819f0ba50b5616a844906090b56220850908b610b42fa856b0ada0c22169c04f0106087a10bc699042d063e471830d041e) (q (ReplayFast.packedGroup 6 0x281a02fc051009e0f641c681b5156e087a028c323002703ec027805f00260f6424a849300a20e340348067083d01a6595841e80a3004c02f849300a1017e03b801311c6083c24a81ca80a7238c1034013802602ac02f401380a6013c034801300de27c418082ff07b212545378075025e01ca03ac39b156d01be17f804d009e004c24a83d9083e29bc180834b118a23cc0374013871a0c0402683d9092a081c2118085002609b4197851b0edd01a617f8301009e0f6424a817d00d2283410f406985fe0c04034405387c601d4029407780ee008a03ac07700ea2adc02e407787b20e6c093407581f6008c4108afd00c201ce1a5806f84f20c32030c49507b21062029c49507c60f6420f404d95060bcc02783d9092a08a407d8b51009a108a027c4950312013a022c0450c85013e027836b0c8a014c24a804f0732106c1b580fb004607b402a8377008a1a4c2f7845f0ada11040bc872505e20f3c0ba404582f21c8c34885ed0dfa01140b388410951017e1b5802280a7013c028c3d910d1013e02784150b0a06fa027c04f06620f641a888e9024d013e19883d90b0a0532026c3db069e0e3416988d280931c643f880d90c5100d606d807f038500ce008857a80270e3430f843300ba0f1c009403188a211aa017c02f077a0f1410287fd005e0f1423d815306f60562017c3c507921ad2010c16f070e0f142da84f30a1a045c55c8b48803b0044259401b8d5a1aac1e487ea802f14541608210800f008403a8af3000d004e55b8548800300045114007803a2c9a000c007006a0004009889d0036005c4b7804f005e267c04c84ef01f6124410980ae805f00d4513829b000e288403089d68037004c028896f002f00d4513800714420004187825d00a601cc019827b00be247a003c0350002001c5118017144a091c18f40178026001c125896f000200d4513830f04c6005c48f8099133e27dc0378531005d005e1318013000e092c4b78adf097208840184007944600d4513801304ba005c29685291666001c512801b12de2b7c48f8099133e27dc14d80c1001d006e1248050802f288c00d803504ba00041878017123e01e413d823903f207fc1a78218802f288c01a8a2704ba00041878099133e1afc4fb83250536002c060807d108a125400784e11056059400b401b806a289c12e801303ba2894003852d0062247c0da81f113ee014400d84c28063000418780790062006c13d4007806a289c000830f100a2ccc5548297009a28a448f8adf13ee001c4b7403180260144000830f00f200c201ac001013a247c187889d144600d412e80790066288402482390a2e09ec1a9852d166602d456f896f049a0bcc1a78527074901260198a2100f20004187801300a207e44b781dd06c500d6162800080670004187808a806308e4124808104f500be06080df0536003c270400389c2058407140018006289c000831713ed006e11e896e800300bc5108003144e00c44fb807d0002083404c8a231456267c14d825d0182003c27085291056211458681bb080a005e42a8a1c801f2c1c2678203001e023a000c9f7000228a40178a210006289c48f800712de14c400b400780fa004c027805104720924512804104b609ec296852b166600cc5938035000e08945a881410de628741078077143d005e03e801b15be12c42b380490ade08e4041400193ee000c0178a2100620004513899f05320c4417b809f041a288c1548a2b04d2194c29e82bb0a520e2c1f64001818a01f412f8003144e0c440098099123e008400083ed04f6101411c805112de00ec00d8adf002e12bc0dd80b709a50006062807d0a5a14bc0008b3303b22b7c01a85dd12de0584056402f8006289c0178a290622097c4fb807b133e026448f808b815212e4110805307dd01ee12f831105320bf403e81db0a5e014c13d402f93ee07a40018031005e267c04c8212805f275c0458003144e0c5c57d896f00fa20ac029802f123e01ec296827b04c228b408180b280f7000c03d8a268167287c0de80ad96a22872045c003144e139403dc805155e288a017c08b000600bc04f4003944627dc04d899f0182027448f802100fa00c416f889904ba000c150829d145201ec10489d7007a02d425f84db0dde02fc50e8b5112de006c05983b90092090c06e80ad0ade069409b40bf8026160c0a78a2d041e287a05ac91f16662b7c01a896f16a2044203dc09b133e027448f8a21015212bc267817113ad018656884bc806300c44fb4053802608e4028824112dd00c603d809b133e288c03d809d123e014c510801d00ea00c425780b504d2018205bc165030e287205ac053144201ec04e891f003a27dc03a809b133e0b2c14a8031095e133c5bb40af87520034515405380a601ee51389f7062e1d1a029c05313ee026c4cf809d123e0b2c5118003054201861618a2880a7288c14a8053013a247c04d80af13ed014e14a8a23144e018448f8053047227dc12e84c30a5a201459983b10405014e511801303f20774512805300a225ba030c0130369014e0298ade804f07ec0f74017862e03a4593401380c20a540138a2113ee005c48f8013113a288c001899f054e0a941b440778042030c03d807680c3238c009402780c225bc013801280c301844fb408184b62892030c017123e006c0098b270962159c0408a21016a) (ReplayFast.packedGroup 6 0xc53a8939006604cc07b80fb094e00fc526816f0dfa0c2c24e8106807f2d4414f4035803a00b40188645004604e43208003006603ec26f8aed07060442019c1830152293200ec01d02721cf401680310066000c53a872700261254155844d07a229ac029829714ed00ce01680310c8a05e4011801100961bf439880fb0b6e1114264401d805a00c432281790046115400e801106161bf43988445006a12a439185b7006500d600885ed0e620bbc01186fd034e05e407b80fb040a1d3c201873f0eae0a1c1df835916e21c8c277872706260aba00ec455005a00c446b800314ea007407b80fb08de129c3318a6715961c9c0148a9b029100760168a750006235c018801c806700e41b8401d88aa1914011803306da00e43af8335003900b6035854d006a00fc004805d01da0104237809b0cc61654016849d0c3e0b2c01c84e3092a0f74246831b008e004405685ec80d700d401f800900ba0104076803508de026c0c98019005a01b40d9875d0c8a008c2e68ae507fe131c3a7805180421bfa020c19d006b1f3422a845108ae10d43228023013a026c08882cb006a060c0a380fb093202fa01ac45508a2115c0098495009611342a5831b008d00ce0888a0b032100ae1d28013074d003e05a802280171ecc3f8862900be1bda002c0050fca0b2438680050fca11443a084630376002c35480fb00561f52002c00f002210a400287d30f360b7c15c84ad06b9003e32c800f0faa0e241d5856b0faa19641c4854f104e1f8400287d501961aa432c83890f3600cc045870d01b61dea007c0050fa6110407d86a9001e1f8c01a87450fc200441e183ab0ad6244c30e40358e820e6c07d8331098e26dc07783ac801f03ec35480f9000a1f4c32c874102d20c241f182770ef621fc3ed805b02561f82002c6590b4600d43f180050e1a05bc362856b060e003c07d80410d521f8409086e6801f00143868459001e1f52020c0050e1a196401a87e30716168c07d80510d51001602087d50f36196401a87e301f61aa40b4838b0b46020c2b884f50232001406383330e1601843dd40418cb200d43f1838b0b460f140418aa30ad60cac2a785350fc2163c3bd80b30f3500d600987d508b200d4386800f801e1e6a01ac65900261f541c485a3010615ac2a78827006a1f841e5858f0ef500d63a0855b104e1f6c1b787e0805700cc3cd400f8056003a019c00f008200ae3f280350ef60f2c0f580cd113e1eec3a087db04661f84008803300562d8a020c741001e0e742364035847209bc00784050b42004430e81a70cb200d43e98b63092a0bcc1d58a3b0ad6197c59c83bf0d5201c43f040358076069c15c80d906ba142c2b98575059a0bec53880350386097c067816111f1003e13787e3001e1f941c283c50c3a069c138400f8c3a1f8c32c816f078a110c37384a311621f4a005c70d0cb2059c09981830fc6128c3e988bf117a18741e480d912260102001ca6b036a09745038085149a01ac04e8a75062e191404c89b30536002c060800f000501062868830807b0684241403b807600f42b58083089216b4225801106ba167c2cd82b9068616a201ec59b0a8200f402082db0b4900ee070803d008200ec2d285890b260b940d3859b05b6151416780ba81c30b242d840df8606048c53b40dd83722bb40c840db8046035621b8204819b112c59e82b50a25032e099832100220b7c1e68270818b03141e58011019603340d4833c819b031431183cb05d206641d740cb818a172400883cb05e20ebc340802b01a9031635a86650fce1c4431280d902ce2d6c46880ca8187017457481b4817f15fc1cf826a81730554117814c816f0ca41be817e81672d9c217807c815f07ac466807c815b07d436789e10e7d00a616380af015a1f2c057802904de004413a811f0c3102be00e85c0805300742e0837f004604d413787cb0f321de422d82870f75007600e873d01660dfc009802904de004422080fb072e02d40f180af0c321de432b813a816b0614050401d86fe004c059802904de0ad4472801d056a183c0d480fb0ba102ce16380b706fe02d405983bd08e2112c25d802304de004408381a7169d02de1bf80b50e7902ce1bf8013051202cc05ac0fb0b7502ce1bf80130fba09bc01480b3056a182c07d869d03520072059c0130c2a1dd4009844101f619bc351813b02be028426840af969e112c35340ad8022112c2be40ab8c320bbc3cc40a98c8a1d740b488c6811f110c21d408b8796101a041c0110755020622582b680fb0bb41fa407b85c2137203cc33b0a4101de1708a4880eb09cc0c740738672050a037c477093901a624481ce80c30ad42dc405f85c202e2028c3ab0ad615c418384ab06b60514407404f83e61b8a026c39b1705004e026804f00a2017c1bb8061002610b4034874501f601bc47588b910e501be02f838d01f223ea034c02301f6150a009c01308e2017c0268061071a0ddc028804f004603ec0cc806908f60b52034c04d009e0184028802301f611c402f81990515004e00982b1063d018602f839900a21d7a02fc0fb00a2017c02683d90866146c2b1804f092a01843eb80690302108a034c0510045017e1ec8069009a014428d805f00ba10fa034c0510872008c1ec832f009e125407d8423091a27c4129405f80be01441ec8495156e108a033c9e3093e)))) (q (q (ReplayFast.packedGroup 6 0x1760328059005615ac2a78011104e00ac2b5854f002213ec3c6405980ca1db4015856d08820164053800480b3019400080f700960174008802b0ad6153c1a481e9068a0c9c2ad882708fa068c035847707ae11bc0a681410981012e034804b00da0f2c015856d088200142ae805880db012c032876c80970044015856b0a9e209c034806509f6000c202802b0ad614d438085970f1a1c2c2ff804b0f020dbc09c8b010ef1012e0d3857505f615cc16682b901b229c40e081c304be033c0254069892e20740004065802200ac2b5854f0002209c07b8065000601b4014856b0a6a01a4002406d91f6025c1db406b8dae182428887a880d31b043d64065800603540004061840a0106179822b0125009622a833708ee10fc21b828c80030004020802500ca1ae41e884770022143c16e810b0d4e0184350406580820004012802b0ad6153c0088341079a032c00188dd01fa2b642ad834901e207a4029880700c60e5404c821a80a70f442c780b8808300ac2b5854f0022209a000c02b0ad6153c008882700d20f14029802b0ad6153c0088341007203f456c858106920004072804100ca13c4292845d146d0196015856b0a9e16042b884ab09ea0044082810902c60194404406980a6009400885c50d3a0bbc08580610d45014e0348053005615ac2a78011068200e407e8581104e0004072815b021213c4113826107e101a60298011005615ac2b884f50a9e0d04337803901fa209c3fc80650002039408484f1044e0faa029c025002200ac2b580cb079a14d42a78069104e20442c7879100a61ec2034c025019600ac2b884ab08222022012c02500d2032a019c165035900960358199088211a433c8033061e00ac2b585730aea0b9c16682fb0d160b7c047819b004a07f2035c033061e032c33c8033061e032c2e48033061e0d04062802b0aea0bec2b982cd019610140cc868b004b0bac06c858d0c5e070c0e0816102da06bc350802500d500ce0348032808b01140024069805615ac2a78011000a28ec036806900f2209c38a407985ca00ac2b5819908822ce415e804480db28ec015856b033209bc36685c880d30014001802b0ad6153c0cc834100d201b41b7841680d300141728a3b000600ac2b585410ada06641a08b3900d200c433c82170d761a8405282f3092a0a1c16d82d9043a0bdc271831d0b3101b611a806d0e0501c6092803080db0b840184009812e23b400182c10012027a035c2b9063101a62218b8480cf0354001406582a2056c08b40638072225a02ac3d30662015202ec3c506a9015607780b880a707ac147807c806f0e6c1ec89b710fe07dc01b8331083a104c11b402584be0092017c0fb059203dc0018019005e10f421c84350616078407a809901362194031402f80ba03ec029840105920c143c1810b005e2de2029c0f700ba03ec02a886505920eec18283fb06f20e840158a7b11ae15ac058849d0a9e0c0c06f8a77090e014a02ec0c9077611dc02e850f02f601a202ec3bb01ee01740868003003210dc23b849d01f60b24080834706f20e8458585850222019c050809d069a29d202ec3bb00ba03dc00c8065000610dc23b80fb0592100c133842b07f2225c0c58b0b06ca00440338b7d0c4d019600184770942026404d81df0425017607b81c900ba01940e3405d88ee0cdc237814d0b0a071a02ac8650f05014e3fe83e51001014610b819a8097053c03f8024804f009c5bd404780f622b43cb401b80360ae434d404588e60b940cd404181ce108201fc01d000500c6015856b088228ec0cd402b802200ac018808308961f3c01f80fb01561f141e286e104e100fe01580110106112c353835d0a3e0dfc22487c700621094213800f03c602ac00e817f0f8900ee1a18138806300c4015c01100560d72018c03101061124225801106ba00a43e3803586de000a018c01106ba00c401480830892112c22385cb0f8e0e541d9403381961ac2018c01106ba020c22484590ea20cb404b839500f20eda015c2b10861001e01d8006804b00ec47c401d865e0e4403c88bb04ae1792006c7bd1092261c3454003803a000c07f800d06ee19140118025074a03ec3af845f0ae213d408b869302ce1bfa012c003003a002402e802508aa0d8421f828d003a000c1bb80250e7a03fc0068645004600ac01c838d0152045c3af82d108961642015c003003a13fc012800d06ee03ec215874f0e7a1d7c28f844b0d921d62012c01d0a3203b457680c3014500764768003001a0074015889708aa064406880230371007600682cb0e4e0092006c451001a0644011802d03290036006800900ba000c27f80f701f6007456a848f08ca0e8c1b08129093a11bc0988025060617a441a85d8803b003407d874f08a219140118aed07261d7400e848b07c2173437f8021038a131200ec00d00120174576845100460e4c3ae80fb0e9e191424682dd0b9a0142006c451004600340c1839300462bf406e400d80460074011800d08a2000c0188195134a2bb427f8353037228f45278a47017a292c1508b8e8063008c006802d88c22b94266401d88ce02a2006c00d08a200e40c8400d80461544054818311820ccc0118551030602a425183030bd2292a001c01d005a00c401180030022003407d85b7030601540224003806a115400e875d005a00c4322802311ae) (ReplayFast.packedGroup 6 0x4c46e8ad901fa03c4029800f001600040ff80210022013c020811d03d628d2010c00f0062004c000828500e200ba005c0070046004c432802715b203f428480f100a601844558a9b008607fc3bf8a35047628e2003c00b0062007c00d8035034e111402c806700b613f455984f30a1a158429b804500761f6406b802d035614643ec816f00b2019c019802b050a0a4c010806b07021034130800702310086001805908aa00740108000808b069c5a4803a801700b4002804501f6114c000806500b6019c02c81b10502007c00d8287014a01ec005807716e208740f480690562093a022c03500ea017402282f300261254229800d0076059c00f805b00ce152c12c8054808b00340228051006a017416f8067003e00ec222819b0a1a01245ad404585be00d402e8067001a007c01d844502ce01143338005023611cc54f40458076003416f803500ea017403580450002016c05b4045803e11140068067009a006c022850c809b013401d806f16b501f605b806a80eb00ec006801b005e007c222803502ce016c09d405580aa2a7a033c07500ce0f3c006406780ce00ba03ac067005e0f2c07d800080cf01f403a8001077e019c007407d80ea00041e6800c80eb01d400783c300f901d603a8031009a000a03ac3c5000203ec202807480f7111403d407d81f6003203dc2e1110101e60128277005d01d600683c9006100ce0cf803280e70f2c057407185da116a02cc059003501be011804880030004401406d80020aca005c00100150126000804880d7000440640698002113a032c00105f1018600081d280bb00040f3405b80021e7a02bc0010a01015600088f480a300043ef404f80021b7a023c0010f81010e000876a808300043bb403f8002196a01dc0010ce100de00086ae806b000438c403180022052017c0010f2500b600086f6805700043e8402580021fc200fc0010f65006e000862880230004352400f8002204a006c0010d7900261e9833102ad0006004801b001e00041e9833101f203ec0ab4001801e0004006801f003600fc1eb847708b2126c43a4001801e002422c83a100020044001803b058a170453a401f80020034015856d00361104096801f07760f5c25a82bf02e9007e00d800d003e0004006802b0ad600bc15f80010882189413286ea801f00ac2b5801b08ee000422083d1004a03ec007802f0a1e189404686ea801f009401680090006006c57680f7001e01bc1e882c50062015c09e8090806301d418f402d801a009407d801b07a200ac2b585410022002423b80010bf2001409c82f502e60c0c12a8a77043a103c09f40298132043a012c025001a00a401f8019000500a600d83d1000611dc28782dd0052006607c8027003100a6006802b0ad6000422084b5025a0142013c2ad11b9009600d83d1001a004c00fc8dd01de02e419f8018801f21340168372801b006c23b800d1536000c006801b001e03dc0ea83670032050423c400f801a000c015856b0a82002400d8001006e04e40078ad906cd0036001801b01aa006c1ea802b0ada004400484770002116401280b10306003401384ed0742232c00f4027804a16ec00140258036000c015856b0a8215b4008847708820b7c0028473003e0cc41288279043a00940138b6f0bb6011a013c6b101021a9a012c6230102186200fc0010882200435a8b6f0c49003e16f821d000a05cc12a4009803e00a40048025004e04940078031030600040b58034807f00040628788806b000406281970bf222fc3b885050ef900c60078029003e0094013812500120044000812d071e12d41bd8872801f007c0138009001e00a4013801f004a00040cb82bf00e1009e01280090052006c01a8455066e11dc21f8663043a0a0c015856b0a82000400285f900610096001801b07aa002419b845508ee10fc01280410519009616f801b003e002419b845508ee10fc141802b0ad615040148001000a233c0b982d7043a063200fc01b004a007c1eb80610005007e012801b07ae002419b845508ee10fc013801f0562000c01f8523047e081426b8073012a0d945b940278052000415f401f80360cdc22a8477087e0f5c1fc813d00522c2c1ab80250266002414681d10142000c000812d0022121443982c514ca25f4502801f048a009a01fc01b08ee03dc23740258036002419b845508ee10fc141802b0052009416f856b0a820004002817305ae087433187e70f1209dc400403182e60b5a012c01b00120094001402980360f4c00180fb10fe013c02a401b80521d1407d8031007e00ac2b5853505be1104190819b00361a6c3608004807f00a41568002806300a4009803107be0174457800310fe07dc55e8043026a0034015805b0ad60c1c5b5803f0e2d016e35c86bb00b61ada018c02901f600c201fc0290e2a016c01f8712806322e4002832105c600c202ec0fb0051016617280048053004400086250f4a0bbc02c80290b721f1202cc03b002200043f387a505720d742b5853517020012025c013001d00060008059005615ac008806501161b4a000c059005615ac29a854f002202cc000805d08ee0f5c025806900b200ac2b5853500ca0004220810b005e2c041ba406985ba140c16f404b88ea012c015856b00ca11041e08069033e1c2c0cd40698096016400880650e2e1c04069800904e9)) (q (ReplayFast.packedGroup 3 0xf401640058076007c008802f001603ec0008387000a01ca009c2ed02ee05d411685370165001614380048023001c00d8023026a0094002801f005a019c02f400b8062002c00882df000e008c24b8865004e004c03680eb02ba02241a680010072135404381a90a3a016c1fb807c8027004400382df0046219401087a1006e00fc0238013050a000401c84d500320a42010c01f0022001c0118865001a00ec01580130ab2000401c84d5003314e40db822d0ff201ac03183f7041600a2009c0070046219400c4011800e008c008839b002d004600388650225002e003803110ca004c0898007004604d4003803110ca) (q (ReplayFast.packedGroup 2 0xec0048377070e00040068023002e012a006c03b001600241c0806b000e008c1c3800110fe01e2004c03b003e11140058005001a05a4033801107c600240008ad901fa03c402d802d034200540078569002600ba004c007004600140058405003a03e4004805680230014005801f088a00ec006805900b6) (ReplayFast.packedGroup 1 0x2000c5764001800211440ca819101a200140dc4003800222cc001400585920006003800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19389 : (runProg 6 (evenMask 217) (s19389,get4 s19389 0) p19389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h36 h40 h63 h64 h69 h76 h80 h82 h84 h87 h90 h91 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u76 Z1423 76) 90) 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u77 := (R (R (R (R (R Z650 u69 69) u73 73) u78 78) u93 93) u109 109)
  have good : Claims4 f s19389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5861 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7437 u80 80) u99 99),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R (R Z2876 u87 87) u127 127),(R (R Z5012 u78 78) u106 106)⟩,⟨⟨(R u71 Z361 71),(R Z6300 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z7812,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R u126 Z3195 126),Z5240⟩,⟨⟨(R Z938 u27 27),(R Z6716 u80 80),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2434,Z3531,(R (R Z5607 u63 63) u127 127)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R Z7021 u99 99),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2673,Z3876,(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5968 u77 77),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1888,(R (R Z7589 u28 28) u92 92),Z1888,Z1888⟩,(R Z2929 u104 104),(R Z5040 u78 78)⟩,⟨⟨Z605,(R Z6424 u99 99),Z605,Z605⟩,Z2207,Z3322,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨⟨Z1044,Z6810,Z1044,Z1044⟩,(R (R Z2504 u80 80) u104 104),Z3647,(R Z5659 u36 36)⟩,⟨⟨(R u62 Z1509 62),Z7227,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2714 u84 84),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R (R Z5773 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6057,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u40 Z1937 40),(R Z7669 u99 99),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5135 u36 36) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z6496 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u76 Z2277 76),Z3380,(R (R Z5513 u93 93) u109 109)⟩,⟨⟨(R u82 Z1108 82),Z6878,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2560,Z3735,(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127)⟩,⟨⟨(R (R Z1629 u28 28) u64 64),(R Z7274 u99 99),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u62 Z2780 62),(R Z4931 u78 78),Z5800⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6220,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R (R Z3097 u28 28) u64 64),(R Z5180 u84 84)⟩,⟨⟨Z782,Z6580,Z782,Z782⟩,(R u62 Z2354 62),Z3469,(R (R (R Z5558 u63 63) u93 93) u127 127)⟩,⟨⟨Z1187,(R (R (R Z6936 u28 28) u80 80) u92 92),Z1187,Z1187⟩,Z2643,Z3827,(R (R Z5709 u106 106) u109 109)⟩,⟨⟨(R u65 Z1695 65),(R (R (R Z7356 u28 28) u77 77) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2818 126),(R Z4989 u78 78),(R (R (R Z5834 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1858,(R (R Z7461 u80 80) u99 99),Z1858,Z1858⟩,(R u40 Z2888 40),(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R u1 Z398 1),(R Z6316 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z2095 57),(R Z7827 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126),Z5245⟩,⟨⟨(R Z943 u27 27),Z6725,(R Z943 u27 27),(R Z943 u27 27)⟩,(R (R Z2451 u109 109) u127 127),Z3610,(R (R Z5624 u63 63) u127 127)⟩,⟨⟨(R u91 Z1384 91),Z7033,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2681,(R (R (R Z4119 u63 63) u78 78) u127 127),(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1898,(R (R Z7594 u28 28) u92 92),Z1898,Z1898⟩,(R u57 Z2940 57),(R (R (R Z5056 u63 63) u78 78) u127 127)⟩,⟨⟨Z618,Z6452,Z618,Z618⟩,(R Z2237 u99 99),Z3333,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩,⟨⟨Z1056,(R (R Z6819 u28 28) u92 92),Z1056,Z1056⟩,(R u57 Z2509 57),Z3689,(R (R (R Z5664 u36 36) u106 106) u109 109)⟩,⟨⟨(R u62 Z1520 62),(R Z7241 u99 99),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2718 u84 84),(R (R Z4671 u63 63) u127 127),(R Z5783 u106 106)⟩⟩,⟨⟨⟨Z269,Z6080,Z269,Z269⟩,⟨Z1957,(R (R Z7693 u28 28) u92 92),Z1957,Z1957⟩,(R u57 Z3020 57),(R Z5145 u84 84)⟩,⟨⟨(R u7 Z719 7),Z6524,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u76 Z2288 76),Z3386,(R (R (R Z5520 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z6906,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2586 u18 18),Z3756,(R Z5693 u36 36)⟩,⟨⟨(R (R Z1654 u92 92) u94 94),Z7289,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,(R u62 Z2787 62),(R (R (R Z4936 u63 63) u78 78) u127 127),Z5811⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z6236 u77 77) u80 80),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u7 Z1995 7),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3120 u92 92) u122 122),(R Z5185 u84 84)⟩,⟨⟨(R u1 Z828 1),Z6600,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u62 Z2362 62),Z3498,(R (R (R Z5571 u63 63) u93 93) u127 127)⟩,⟨⟨Z1195,(R Z6942 u80 80),Z1195,Z1195⟩,Z2652,Z3854,(R Z5714 u106 106)⟩,⟨⟨Z1712,(R (R Z7377 u77 77) u99 99),Z1712,Z1712⟩,Z2832,(R (R (R Z4994 u36 36) u78 78) u109 109),(R (R Z5846 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5870 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z7467 u80 80),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z2908,(R (R Z5021 u78 78) u109 109)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z6344 u80 80),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z2159 u10 10),Z7849,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z3302 126),(R Z5256 u36 36)⟩,⟨⟨Z977,(R (R Z6754 u28 28) u92 92),Z977,Z977⟩,(R u40 Z2459 40),Z3619,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R Z7189 u80 80),(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,Z2695,(R Z4405 u93 93),(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6008,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1920 u69 69),(R Z7636 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2948 57),(R (R (R Z5107 u84 84) u93 93) u109 109)⟩,⟨⟨Z625,(R Z6468 u99 99),Z625,Z625⟩,Z2242,Z3352,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R Z6840 u28 28) u92 92),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,(R u121 Z2538 121),Z3696,(R (R Z5670 u36 36) u106 106)⟩,⟨⟨(R Z1574 u27 27),(R (R (R Z7250 u28 28) u92 92) u99 99),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2761,(R (R Z4731 u63 63) u127 127),(R (R (R Z5787 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z6176 u80 80),(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R Z1972 u104 104),Z7708,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 (R u91 Z3048 91) 121),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2308,Z3424,(R (R (R (R Z5531 u36 36) u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z6913,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2607 u122 122),Z3778,(R Z5699 u36 36)⟩,⟨⟨Z1659,(R (R (R Z7300 u77 77) u80 80) u99 99),Z1659,Z1659⟩,(R u126 Z2800 126),(R (R Z4973 u78 78) u93 93),(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z6256 u28 28) u77 77) u92 92),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z2019 71),(R (R Z7757 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z6644 u99 99),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u62 Z2368 62),Z3506,(R (R (R Z5580 u63 63) u93 93) u127 127)⟩,⟨⟨Z1203,Z6963,Z1203,Z1203⟩,(R Z2663 u99 99),Z3862,Z5719⟩,⟨⟨Z1739,(R Z7393 u77 77),Z1739,Z1739⟩,(R Z2851 u63 63),(R (R Z5002 u78 78) u106 106),(R (R Z5852 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z5902,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z7484 u80 80),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R Z2925 u104 104),(R (R (R Z5028 u63 63) u78 78) u127 127)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R Z6409 u28 28) u92 92),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,Z2196,(R u126 Z3306 126),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z6780 u80 80),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R Z2477 u64 64),Z3641,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨Z1455,(R Z7198 u80 80),Z1455,Z1455⟩,Z2703,(R (R (R Z4586 u63 63) u106 106) u127 127),(R (R (R Z5760 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z6028,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1924,(R (R Z7646 u28 28) u92 92),Z1924,Z1924⟩,(R u121 Z2958 121),(R (R Z5129 u36 36) u84 84)⟩,⟨⟨(R Z675 u10 10),Z6488,(R Z675 u10 10),(R Z675 u10 10)⟩,Z2254,Z3359,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R Z1098 u18 18),(R (R Z6846 u28 28) u92 92),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u121 Z2547 121),Z3712,(R Z5677 u36 36)⟩,⟨⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z7268,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,Z2770,(R Z4924 u78 78),(R Z5792 u109 109)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z6196 u28 28) u92 92),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1977,(R Z7717 u99 99),Z1977,Z1977⟩,Z3071,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨Z774,(R (R Z6565 u28 28) u92 92),Z774,Z774⟩,Z2318,Z3443,(R (R Z5549 u93 93) u106 106)⟩,⟨⟨(R u7 Z1146 7),(R Z6926 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2625,Z3806,(R (R (R Z5704 u36 36) u63 63) u127 127)⟩,⟨⟨(R u1 Z1674 1),(R (R Z7336 u77 77) u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2809 126),(R (R Z4981 u78 78) u106 106),(R Z5829 u109 109)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R Z6280 u77 77),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u40 Z2046 40),(R (R Z7767 u28 28) u92 92),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u62 Z3181 62),(R (R (R Z5234 u63 63) u93 93) u127 127)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z6704,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2402,Z3517,(R (R Z5588 u36 36) u106 106)⟩,⟨⟨Z1222,(R (R Z6993 u28 28) u92 92),Z1222,Z1222⟩,Z2667,Z3868,(R (R Z5724 u63 63) u127 127)⟩,⟨⟨(R (R Z1760 u66 66) u106 106),(R (R Z7416 u80 80) u99 99),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2863,(R Z5006 u78 78),Z5857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5862 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1787 u36 36),(R Z7443 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2877 u87 87) u127 127),(R (R (R Z5013 u78 78) u106 106) u109 109)⟩,⟨⟨(R u71 Z363 71),(R Z6304 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z2083,Z7813,Z2083,Z2083⟩,(R u126 Z3197 126),Z5241⟩,⟨⟨Z940,Z6718,Z940,Z940⟩,(R (R Z2448 u109 109) u127 127),Z3534,(R (R (R Z5616 u63 63) u106 106) u127 127)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),Z7024,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2675,Z3877,Z5739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5972 u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1893,(R (R (R Z7590 u28 28) u92 92) u99 99),Z1893,Z1893⟩,(R Z2930 u104 104),(R (R (R Z5041 u63 63) u78 78) u127 127)⟩,⟨⟨Z606,Z6428,Z606,Z606⟩,Z2222,Z3324,Z5282⟩,⟨⟨Z1046,(R Z6811 u99 99),Z1046,Z1046⟩,(R (R Z2505 u80 80) u104 104),Z3649,(R Z5661 u36 36)⟩,⟨⟨(R u62 Z1510 62),Z7237,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2715 u84 84),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z5777 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z6064 u28 28) u92 92),Z247,Z247⟩,⟨(R u40 Z1940 40),(R Z7672 u99 99),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5136 u36 36) u84 84)⟩,⟨⟨(R u7 Z713 7),Z6500,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u76 Z2278 76),Z3382,(R Z5515 u93 93)⟩,⟨⟨(R u82 Z1109 82),Z6879,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2581,Z3738,(R Z5689 u36 36)⟩,⟨⟨(R (R Z1632 u28 28) u64 64),(R Z7277 u99 99),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2781 62),(R Z4933 u78 78),(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6224,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1990 7),(R (R Z7742 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3105,(R Z5181 u84 84)⟩,⟨⟨(R Z783 u12 12),Z6588,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u62 Z2356 62),Z3470,(R (R Z5559 u93 93) u109 109)⟩,⟨⟨Z1189,(R Z6938 u80 80),Z1189,Z1189⟩,Z2644,Z3829,(R Z5710 u106 106)⟩,⟨⟨(R u65 Z1703 65),(R (R (R Z7360 u28 28) u77 77) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,(R (R Z4991 u36 36) u78 78),(R (R (R Z5836 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5867 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1859,(R Z7462 u80 80),Z1859,Z1859⟩,(R u40 Z2897 40),(R (R Z5018 u78 78) u106 106)⟩,⟨⟨Z493,(R (R Z6324 u80 80) u99 99),Z493,Z493⟩,⟨(R u121 Z2123 121),(R Z7829 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3207 126),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u91 Z958 91),(R Z6748 u77 77),(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2452 u127 127),Z3613,(R Z5625 u109 109)⟩,⟨⟨(R u91 Z1385 91),(R Z7175 u77 77),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2684,(R (R (R Z4186 u63 63) u84 84) u127 127),Z5747⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5992 u28 28) u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1903,(R (R Z7595 u28 28) u92 92),Z1903,Z1903⟩,(R u57 Z2942 57),(R (R Z5061 u36 36) u84 84)⟩,⟨⟨Z620,(R (R Z6456 u28 28) u92 92),Z620,Z620⟩,(R Z2239 u99 99),Z3335,Z5294⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z6825,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,(R u57 Z2512 57),Z3690,(R (R Z5665 u36 36) u106 106)⟩,⟨⟨Z1553,Z7244,Z1553,Z1553⟩,Z2723,(R (R Z4706 u63 63) u127 127),(R Z5784 u106 106)⟩⟩,⟨⟨⟨Z270,Z6092,Z270,Z270⟩,⟨Z1968,(R (R Z7694 u28 28) u92 92),Z1968,Z1968⟩,(R u57 Z3021 57),(R (R Z5148 u84 84) u106 106)⟩,⟨⟨(R u7 Z720 7),Z6527,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2289 u106 106),Z3388,(R (R (R Z5524 u36 36) u93 93) u109 109)⟩,⟨⟨(R u7 Z1132 7),Z6909,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u82 Z2590 82),Z3762,(R Z5695 u36 36)⟩,⟨⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z7291,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,(R u62 Z2789 62),(R (R Z4966 u78 78) u93 93),(R (R Z5813 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,(R Z6244 u77 77),Z334,Z334⟩,⟨(R u7 Z1996 7),(R (R (R Z7752 u28 28) u92 92) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3121 u92 92) u122 122),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z830 1),(R Z6604 u99 99),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u62 Z2364 62),Z3500,(R (R (R Z5576 u63 63) u93 93) u127 127)⟩,⟨⟨Z1197,(R Z6943 u80 80),Z1197,Z1197⟩,(R Z2660 u99 99),Z3859,(R Z5715 u106 106)⟩,⟨⟨Z1729,(R (R Z7379 u77 77) u99 99),Z1729,Z1729⟩,(R Z2847 u63 63),(R (R Z4995 u36 36) u78 78),Z5847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5871 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z7473 u80 80) u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2909,(R Z5022 u78 78)⟩,⟨⟨(R Z519 u27 27),(R Z6348 u80 80),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z2161 u10 10),Z7850,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z3303 126),(R (R (R Z5257 u36 36) u63 63) u127 127)⟩,⟨⟨Z980,(R Z6757 u99 99),Z980,Z980⟩,Z2461,Z3620,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R Z7191 u80 80),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,Z2697,(R (R Z4467 u63 63) u127 127),(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6016,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1921 u69 69) u109 109),Z7639,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R u121 Z2954 121),(R Z5121 u84 84)⟩,⟨⟨Z654,Z6472,Z654,Z654⟩,Z2243,Z3353,Z5300⟩,⟨⟨Z1076,(R (R (R Z6841 u28 28) u92 92) u99 99),Z1076,Z1076⟩,(R u121 Z2541 121),Z3707,(R (R (R (R Z5671 u36 36) u63 63) u106 106) u127 127)⟩,⟨⟨(R (R Z1578 u27 27) u63 63),(R (R Z7255 u28 28) u92 92),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,Z2764,(R (R (R Z4909 u36 36) u78 78) u84 84),(R (R (R Z5788 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6184,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1973 u104 104),(R Z7712 u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3058 121),(R Z5158 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z6548 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2310,Z3425,(R (R (R Z5541 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z6916,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2613,Z3780,(R Z5700 u36 36)⟩,⟨⟨(R u1 Z1663 1),(R (R Z7304 u77 77) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2803 126),(R (R Z4977 u78 78) u93 93),(R (R (R Z5822 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),(R Z6260 u77 77),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z2023 71),(R (R Z7763 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5222 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z6652 u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u126 Z2388 126),Z3509,(R (R (R Z5583 u63 63) u93 93) u127 127)⟩,⟨⟨Z1205,(R Z6975 u99 99),Z1205,Z1205⟩,(R Z2664 u99 99),Z3863,Z5721⟩,⟨⟨Z1741,(R Z7394 u77 77),Z1741,Z1741⟩,Z2852,(R Z5003 u78 78),Z5854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5926 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1870 u104 104),(R (R Z7568 u28 28) u92 92),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2926,(R (R Z5030 u78 78) u109 109)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z6411 u28 28) u92 92),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,Z2198,(R Z3315 u127 127),(R Z5273 u106 106)⟩,⟨⟨Z1023,(R (R (R Z6783 u28 28) u80 80) u92 92),Z1023,Z1023⟩,Z2481,Z3642,(R (R Z5653 u36 36) u106 106)⟩,⟨⟨Z1461,(R Z7199 u80 80),Z1461,Z1461⟩,Z2704,(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6036,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u40 Z1925 40),(R (R Z7649 u28 28) u92 92),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z2959 121),(R (R (R Z5130 u36 36) u84 84) u109 109)⟩,⟨⟨(R Z677 u10 10),Z6492,(R Z677 u10 10),(R Z677 u10 10)⟩,(R (R Z2267 u12 12) u36 36),Z3372,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R Z1102 u18 18),(R (R Z6847 u28 28) u92 92),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u121 Z2548 121),Z3713,(R Z5678 u36 36)⟩,⟨⟨Z1606,Z7269,Z1606,Z1606⟩,Z2772,(R (R Z4925 u36 36) u78 78),(R (R (R Z5795 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6200,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7719,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R Z3092 u64 64),(R Z5176 u84 84)⟩,⟨⟨Z778,(R (R Z6568 u28 28) u92 92),Z778,Z778⟩,Z2320,Z3445,(R (R Z5551 u93 93) u109 109)⟩,⟨⟨(R u7 Z1148 7),(R Z6931 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2630,Z3823,(R Z5705 u36 36)⟩,⟨⟨(R u1 Z1675 1),(R Z7339 u77 77),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z2812 126),(R Z4982 u78 78),(R (R (R Z5831 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6284 u77 77),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z7768 u28 28) u92 92),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,(R u62 Z3191 62),(R Z5235 u36 36)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6708,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R Z2425 u63 63),Z3519,(R Z5589 u36 36)⟩,⟨⟨Z1223,(R (R Z6995 u28 28) u92 92),Z1223,Z1223⟩,Z2668,Z3873,(R (R (R Z5731 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z1761 u66 66),(R Z7420 u80 80),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z2873 u87 87) u127 127),(R Z5007 u78 78),Z5858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1788 u36 36),(R (R (R Z7449 u28 28) u80 80) u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2878,(R (R Z5014 u78 78) u106 106)⟩,⟨⟨(R u71 Z366 71),(R Z6308 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z2086 57),Z7814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126),Z5243⟩,⟨⟨(R Z941 u27 27),(R (R Z6721 u28 28) u92 92),(R Z941 u27 27),(R Z941 u27 27)⟩,(R Z2449 u109 109),Z3545,Z5618⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z7031,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2677,Z3878,Z5740⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1894,(R (R Z7591 u28 28) u92 92),Z1894,Z1894⟩,(R u57 Z2938 57),(R (R (R Z5046 u63 63) u78 78) u127 127)⟩,⟨⟨Z609,Z6440,Z609,Z609⟩,Z2228,Z3326,Z5283⟩,⟨⟨Z1047,Z6815,Z1047,Z1047⟩,(R (R Z2506 u80 80) u104 104),Z3651,(R (R (R Z5662 u36 36) u63 63) u127 127)⟩,⟨⟨(R u62 Z1515 62),(R (R Z7238 u28 28) u92 92),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2716 u84 84),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z5778 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z267,Z6068,Z267,Z267⟩,⟨Z1943,Z7684,Z1943,Z1943⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5137 u36 36) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z6508 u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u76 Z2286 76),Z3384,(R Z5517 u93 93)⟩,⟨⟨(R u82 Z1114 82),Z6880,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R Z2582 u18 18),Z3741,(R Z5691 u36 36)⟩,⟨⟨Z1641,Z7279,Z1641,Z1641⟩,(R u62 Z2783 62),(R Z4934 u78 78),(R (R Z5806 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6228,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1992 7),(R (R Z7744 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3114,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨Z811,Z6592,Z811,Z811⟩,(R u62 Z2358 62),Z3471,(R (R Z5562 u93 93) u109 109)⟩,⟨⟨Z1191,(R (R Z6939 u80 80) u99 99),Z1191,Z1191⟩,Z2646,Z3830,(R Z5712 u106 106)⟩,⟨⟨(R u65 Z1704 65),(R (R Z7370 u77 77) u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,(R (R (R Z4992 u36 36) u78 78) u106 106),(R (R (R Z5837 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5868 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1860,(R Z7464 u80 80),Z1860,Z1860⟩,(R Z2900 u64 64),(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z6328 u80 80),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R Z2131 u73 73) u106 106) u109 109),(R Z7831 u99 99),(R (R (R Z2131 u73 73) u106 106) u109 109),(R (R (R Z2131 u73 73) u106 106) u109 109)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5247 u36 36)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z6749 u80 80),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R (R Z2453 u109 109) u127 127),Z3615,(R (R (R Z5631 u63 63) u109 109) u127 127)⟩,⟨⟨(R u91 Z1386 91),(R Z7184 u77 77),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2693,(R (R Z4249 u63 63) u127 127),(R (R Z5749 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1918 u109 109),(R (R Z7596 u28 28) u92 92),(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R u57 Z2943 57),(R Z5067 u84 84)⟩,⟨⟨Z621,Z6460,Z621,Z621⟩,(R Z2240 u99 99),Z3337,Z5295⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6828,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u57 Z2518 57),Z3691,(R (R Z5668 u36 36) u106 106)⟩,⟨⟨Z1555,Z7245,Z1555,Z1555⟩,Z2735,(R (R Z4707 u63 63) u127 127),(R (R (R Z5785 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z289,Z6100,Z289,Z289⟩,⟨Z1969,(R (R Z7695 u28 28) u92 92),Z1969,Z1969⟩,(R u57 Z3032 57),(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u7 Z723 7),Z6532,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2299,Z3390,(R (R Z5528 u36 36) u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z6910 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u82 Z2599 82),Z3763,(R Z5696 u36 36)⟩,⟨⟨(R (R Z1656 u80 80) u94 94),(R (R Z7294 u77 77) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u62 Z2790 62),(R (R (R Z4967 u36 36) u78 78) u93 93),Z5814⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6248 u77 77),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3123 u92 92) u122 122),(R Z5190 u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z6632 u99 99),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u62 Z2365 62),Z3501,(R Z5577 u93 93)⟩,⟨⟨Z1199,(R Z6945 u80 80),Z1199,Z1199⟩,Z2661,Z3860,(R (R (R Z5716 u63 63) u106 106) u127 127)⟩,⟨⟨(R Z1734 u36 36),(R (R Z7382 u77 77) u99 99),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2849 u63 63),(R (R Z5000 u36 36) u78 78),Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5872 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z7478 u80 80),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2911,(R Z5026 u78 78)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z6404,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,Z2189,(R u126 Z3304 126),Z5262⟩,⟨⟨Z989,(R (R Z6764 u77 77) u80 80),Z989,Z989⟩,(R u40 Z2463 40),Z3632,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R Z7194 u80 80),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,Z2698,(R (R (R Z4510 u36 36) u63 63) u127 127),(R Z5755 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z6020,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z7644 u28 28) u92 92),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u121 Z2955 121),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨Z666,Z6480,Z666,Z666⟩,Z2245,Z3355,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z1078,(R (R Z6844 u28 28) u92 92),Z1078,Z1078⟩,(R u121 Z2542 121),Z3708,(R Z5673 u36 36)⟩,⟨⟨(R (R Z1579 u27 27) u63 63),(R Z7265 u99 99),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,Z2766,(R (R Z4914 u78 78) u84 84),(R Z5789 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z6188,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R Z1974 u104 104),(R Z7714 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 (R u91 Z3059 91) 121),(R Z5163 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z6560 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2313,Z3427,(R (R Z5546 u93 93) u106 106)⟩,⟨⟨(R u7 Z1143 7),(R Z6920 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2619,Z3782,(R (R (R Z5701 u36 36) u63 63) u127 127)⟩,⟨⟨(R u1 Z1666 1),(R (R Z7306 u77 77) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2806 126),(R (R (R (R Z4978 u63 63) u78 78) u93 93) u127 127),(R (R (R Z5827 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6268 u77 77) u99 99),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7764 u28 28) u92 92),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5229 u93 93)⟩,⟨⟨(R u65 Z853 65),Z6664,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3512,(R (R (R Z5585 u63 63) u93 93) u127 127)⟩,⟨⟨Z1206,Z6976,Z1206,Z1206⟩,(R Z2665 u99 99),Z3864,Z5722⟩,⟨⟨Z1744,(R Z7411 u80 80),Z1744,Z1744⟩,Z2854,(R (R Z5004 u78 78) u109 109),Z5855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5930,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1871,(R (R Z7578 u28 28) u92 92),Z1871,Z1871⟩,(R Z2927 u104 104),(R (R (R (R Z5035 u63 63) u78 78) u109 109) u127 127)⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z6412 u28 28) u92 92),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,Z2204,Z3317,(R Z5274 u106 106)⟩,⟨⟨Z1032,Z6806,Z1032,Z1032⟩,(R Z2501 u104 104),Z3644,(R Z5654 u36 36)⟩,⟨⟨Z1464,(R Z7201 u80 80),Z1464,Z1464⟩,Z2709,(R (R Z4618 u63 63) u127 127),(R Z5768 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6044 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u40 Z1928 40),(R (R Z7650 u28 28) u92 92),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z2961 121),(R (R Z5132 u36 36) u84 84)⟩,⟨⟨Z705,(R (R Z6493 u28 28) u92 92),Z705,Z705⟩,Z2273,Z3373,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u82 Z1103 82),Z6857,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u121 Z2550 121),Z3725,(R (R (R Z5679 u36 36) u63 63) u127 127)⟩,⟨⟨Z1614,Z7271,Z1614,Z1614⟩,(R u62 Z2774 62),(R (R Z4927 u78 78) u106 106),Z5796⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6208 u99 99),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7727,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z779 u12 12),Z6572,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2348,Z3456,(R Z5552 u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z6933 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2632,Z3824,(R (R (R Z5706 u36 36) u63 63) u127 127)⟩,⟨⟨(R u65 Z1692 65),(R (R Z7346 u77 77) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2813 126),(R Z4985 u78 78),(R Z5832 u109 109)⟩⟩,⟨⟨⟨(R u40 (R u7 Z343 7) 40),(R Z6288 u77 77),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7802 u99 99),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,(R u62 Z3193 62),(R Z5237 u106 106)⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),Z6714,(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,(R Z2426 u63 63),Z3524,(R Z5596 u36 36)⟩,⟨⟨Z1224,(R (R Z6997 u28 28) u92 92),Z1224,Z1224⟩,Z2670,Z3874,Z5732⟩,⟨⟨(R (R Z1762 u66 66) u106 106),(R Z7422 u80 80),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R Z2874 u87 87),(R Z5008 u78 78),(R (R Z5859 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5865 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1790 u36 36),(R (R (R Z7451 u28 28) u80 80) u92 92),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u40 Z2881 40),(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z6312 u28 28) u80 80) u92 92),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z2089 57),(R Z7822 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126),Z5244⟩,⟨⟨(R Z942 u27 27),Z6723,(R Z942 u27 27),(R Z942 u27 27)⟩,(R (R Z2450 u109 109) u127 127),Z3550,Z5622⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z7032,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,Z2679,Z3881,Z5741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1897,(R (R Z7593 u28 28) u92 92),Z1897,Z1897⟩,(R u57 Z2939 57),(R (R (R Z5055 u63 63) u78 78) u127 127)⟩,⟨⟨Z615,Z6448,Z615,Z615⟩,Z2234,Z3328,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z1049,Z6817,Z1049,Z1049⟩,Z2507,Z3663,(R (R Z5663 u36 36) u106 106)⟩,⟨⟨(R u62 Z1516 62),Z7240,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2717 u84 84),(R (R Z4670 u63 63) u127 127),(R (R (R Z5782 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z6076 u99 99),Z268,Z268⟩,⟨Z1955,(R (R (R Z7690 u28 28) u92 92) u99 99),Z1955,Z1955⟩,Z3018,(R Z5142 u84 84)⟩,⟨⟨(R u7 Z716 7),Z6512,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u76 Z2287 76),Z3385,(R Z5519 u93 93)⟩,⟨⟨(R u82 Z1115 82),(R Z6902 u80 80),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R Z2585 u18 18),Z3754,(R (R (R Z5692 u36 36) u63 63) u127 127)⟩,⟨⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z7287,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u62 Z2786 62),(R Z4935 u78 78),(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6232,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1993 7),(R (R Z7746 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u92 92) u122 122),(R Z5184 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6596,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z2360 62),Z3472,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127)⟩,⟨⟨Z1193,(R Z6940 u80 80),Z1193,Z1193⟩,Z2648,Z3833,(R Z5713 u106 106)⟩,⟨⟨(R Z1706 u99 99),(R Z7376 u77 77),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2828,(R (R Z4993 u36 36) u78 78),(R (R Z5842 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1864,(R Z7465 u80 80),Z1864,Z1864⟩,Z2905,(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z6340 u80 80),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z2157,Z7839,Z2157,Z2157⟩,(R u126 Z3301 126),(R Z5254 u36 36)⟩,⟨⟨Z976,Z6751,Z976,Z976⟩,Z2454,Z3616,Z5640⟩,⟨⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z7187 u77 77),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,Z2694,(R Z4393 u93 93),Z5750⟩⟩,⟨⟨⟨Z141,(R Z6004 u99 99),Z141,Z141⟩,⟨(R (R Z1919 u69 69) u109 109),Z7634,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u57 Z2945 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z623,Z6464,Z623,Z623⟩,(R Z2241 u99 99),Z3351,Z5296⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R Z6829 u28 28) u92 92),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,(R u121 Z2535 121),Z3692,(R (R Z5669 u36 36) u106 106)⟩,⟨⟨Z1556,Z7247,Z1556,Z1556⟩,Z2740,(R (R Z4730 u63 63) u127 127),(R Z5786 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R Z6172 u77 77),(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R Z1971 u104 104),(R (R Z7696 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3046 121),(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R Z6536 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2304,Z3422,(R (R Z5530 u36 36) u93 93)⟩,⟨⟨(R u7 Z1137 7),Z6911,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u82 Z2602 82),Z3776,(R (R (R Z5697 u36 36) u63 63) u127 127)⟩,⟨⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R Z7296 u77 77) u80 80),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,(R u62 Z2792 62),(R (R (R Z4969 u78 78) u93 93) u106 106),(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6252 u77 77),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z2018 71),(R (R Z7756 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3124,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z6640 u99 99),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u62 Z2367 62),Z3505,(R Z5578 u93 93)⟩,⟨⟨Z1200,(R (R Z6961 u28 28) u92 92),Z1200,Z1200⟩,(R Z2662 u99 99),Z3861,(R Z5717 u109 109)⟩,⟨⟨(R Z1735 u36 36),(R Z7392 u77 77),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2850 u63 63),(R (R (R (R Z5001 u36 36) u63 63) u78 78) u127 127),(R (R Z5851 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5894 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1868 u99 99),(R Z7483 u80 80),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2917,(R Z5027 u78 78)⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z6408,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,Z2194,(R u126 Z3305 126),Z5265⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z6766 u77 77),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u40 Z2472 40),Z3633,(R (R Z5651 u63 63) u127 127)⟩,⟨⟨(R u91 (R Z1393 u89 89) 91),(R (R Z7195 u80 80) u99 99),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2700,(R (R Z4549 u63 63) u127 127),(R Z5758 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6024,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R (R Z7645 u28 28) u92 92) u99 99),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,(R u121 Z2956 121),(R (R (R Z5128 u36 36) u84 84) u106 106)⟩,⟨⟨Z667,Z6484,Z667,Z667⟩,Z2248,Z3357,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨Z1079,(R (R Z6845 u28 28) u92 92),Z1079,Z1079⟩,(R u121 Z2544 121),Z3710,(R Z5676 u36 36)⟩,⟨⟨(R u91 Z1585 91),Z7266,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2767,(R (R Z4923 u78 78) u93 93),(R Z5790 u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6192,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1976 u104 104),(R Z7715 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 (R u91 Z3060 91) 121),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨Z761,(R (R Z6564 u28 28) u92 92),Z761,Z761⟩,Z2316,Z3430,(R (R Z5547 u93 93) u106 106)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6925 u77 77) u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2623,Z3783,(R Z5703 u36 36)⟩,⟨⟨(R u1 Z1672 1),(R (R (R Z7322 u28 28) u77 77) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2807 126),(R (R Z4979 u36 36) u78 78),(R Z5828 u109 109)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6272 u77 77),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u40 Z2044 40),(R (R Z7766 u28 28) u92 92),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5233 u93 93)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6672,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2401,Z3515,(R (R (R Z5586 u63 63) u93 93) u127 127)⟩,⟨⟨Z1207,(R Z6985 u99 99),Z1207,Z1207⟩,Z2666,Z3866,Z5723⟩,⟨⟨Z1750,(R (R (R Z7413 u28 28) u80 80) u92 92),Z1750,Z1750⟩,Z2857,(R Z5005 u78 78),(R (R Z5856 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5956,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1879,(R (R Z7588 u28 28) u92 92),Z1879,Z1879⟩,(R Z2928 u104 104),(R Z5036 u78 78)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z6416,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,Z2206,Z3318,(R Z5275 u106 106)⟩,⟨⟨Z1038,(R (R Z6808 u28 28) u92 92),Z1038,Z1038⟩,(R (R Z2502 u80 80) u104 104),Z3645,(R Z5656 u36 36)⟩,⟨⟨(R u62 Z1504 62),(R (R Z7217 u28 28) u92 92),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2713,(R (R Z4619 u63 63) u127 127),(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1931,(R Z7660 u99 99),Z1931,Z1931⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z5133 u36 36) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z6495 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u76 Z2275 76),Z3375,(R (R Z5511 u93 93) u106 106)⟩,⟨⟨Z1105,Z6870,Z1105,Z1105⟩,(R u121 Z2551 121),Z3733,(R (R Z5685 u36 36) u109 109)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),(R Z7272 u99 99),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u62 Z2777 62),(R Z4928 u78 78),Z5799⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6212,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7729,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R (R Z3094 u28 28) u64 64),(R Z5178 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6576 u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u62 Z2351 62),Z3458,(R Z5557 u93 93)⟩,⟨⟨Z1182,(R Z6935 u80 80),Z1182,Z1182⟩,Z2640,Z3825,(R (R (R Z5707 u36 36) u63 63) u127 127)⟩,⟨⟨(R u65 Z1694 65),(R Z7349 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2815 126),(R Z4987 u78 78),(R Z5833 u109 109)⟩⟩,⟨⟨⟨(R u40 (R u7 Z344 7) 40),(R Z6292 u77 77),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z7804,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,(R (R u62 Z3194 62) u64 64),Z5238⟩,⟨⟨Z917,(R Z6715 u77 77),Z917,Z917⟩,Z2432,Z3528,(R (R (R Z5597 u36 36) u63 63) u127 127)⟩,⟨⟨Z1228,(R (R Z6999 u28 28) u92 92),Z1228,Z1228⟩,Z2671,Z3875,Z5734⟩,⟨⟨(R (R Z1763 u66 66) u106 106),(R Z7436 u80 80),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R (R Z2875 u87 87) u127 127),(R (R (R Z5011 u63 63) u78 78) u127 127),Z5860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19389 ok19389)
