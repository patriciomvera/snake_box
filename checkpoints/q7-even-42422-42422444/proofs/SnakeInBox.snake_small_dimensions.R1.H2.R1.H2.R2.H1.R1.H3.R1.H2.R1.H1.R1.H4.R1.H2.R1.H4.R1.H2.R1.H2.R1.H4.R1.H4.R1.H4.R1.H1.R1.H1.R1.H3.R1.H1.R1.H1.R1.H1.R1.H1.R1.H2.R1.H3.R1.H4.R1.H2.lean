import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s26527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644104312) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 9150566939844758159404) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 7969660049559096819724) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798647)) (node (node (lf 1155211) (lf 954868679756480523) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1116994970222805046) (lf 4228243495) (lf 4228243495)) (node (lf 5973368903) (lf 7010483405318030360596) (lf 5973368903) (lf 5973368903)) (lf 3227925)) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 9372062984415078187066) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 6494019610548032061466) (lf 15101321377) (lf 15101321377)) (lf 3473729)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (node (lf 6644342851) (lf 9371981937213971415130) (lf 6644342851) (lf 6644342851)) (node (lf 15973761226) (lf 1071965575314260038) (lf 15973761226) (lf 15973761226)) (lf 3375481))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 1035926877187260468) (lf 11208532105) (lf 11208532105)) (node (lf 1958095) (lf 6272613637970259607564) (lf 1958095) (lf 1958095)) (lf 16711876792)) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 1144026463994478646) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 882806691967041556) (lf 15101272277) (lf 15101272277)) (lf 3211553)) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532061) (lf 9371954901322555981888) (lf 1532061) (lf 1532061)) (node (lf 57731139264581) (lf 747685506053357600) (lf 57731139264581) (lf 57731139264581)) (lf 3457357)) (node (node (lf 12819095707) (lf 954848888547098652) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 9372026979807314968678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194319) (lf 3359103))) (node (node (node (lf 4630683653) (lf 981883680853491723) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974417) (lf 7453250294686092181516) (lf 1974417) (lf 1974417)) (lf 3162371)) (node (node (lf 1695879) (lf 102265050841116) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 1035953265466703926) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489244874) (lf 7969741119849947774998) (lf 122060489244874) (lf 122060489244874)) (lf 3457325)) (node (node (lf 85232590831888008332066826) (lf 139650862661696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 8486511192379956658252) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 8781442903887011250214) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 8412724189696705167388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (lf 1657386792662138928) (lf 12080701492))) (node (node (node (lf 1237127) (lf 119856096297014) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 9371954894725486215220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972369429) (lf 1071933684510949388) (lf 48933972369429) (lf 48933972369429)) (lf 3260681)) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 9150449853951027707962) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140202699612367) (lf 999881587628425238) (lf 140202699612367) (lf 140202699612367)) (lf 3473719)) (node (node (lf 18143888236565) (lf 126458467762266) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 9150611997831264501844) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 7969786166841337839658) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342697)) (node (node (lf 15235080355) (lf 1008900880973873196) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8781505937789120135176) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 14630838362)))) (node (node (node (node (lf 286727) (lf 17046683659) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 8855473077860397006892) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758931085) (lf 5682272791614206427148) (lf 13758931085) (lf 13758931085)) (lf 17114783975)) (node (node (lf 1155085) (lf 1144019866924613643) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1008911876090232886) (lf 11879702695) (lf 11879702695)) (node (lf 5973270551) (lf 6272631656766815633428) (lf 5973270551) (lf 5973270551)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 12885426230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 8412670166292385923136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7305676349792728727578) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (node (lf 130857051963562) (lf 7969876249829001691198) (lf 130857051963562) (lf 130857051963562)) (lf 3473785))) (node (node (node (lf 1335443) (lf 837764092583575563) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 9371783757939645825076) (lf 12416589989) (lf 12416589989)) (node (lf 14966972615) (lf 7969732107153134878732) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640414)) (node (node (lf 647215) (lf 1144037459110920203) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 1080980466318344246) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007636) (lf 101165002719252) (lf 136354476007636) (lf 136354476007636)) (lf 3211559)) (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482925) (lf 9371972915721065496640) (lf 1482925) (lf 1482925)) (node (lf 13134604255219359170628) (lf 855771897110446112) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3424597)) (node (node (lf 14966841503) (lf 1035913683047727132) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 720652914045222924) (lf 117111747289283) (lf 117111747289283)) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 10000375941) (lf 1026919677798285323) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 8855392017465150701620) (lf 11611234467) (lf 11611234467)) (node (lf 696403) (lf 7969786150348663422988) (lf 696403) (lf 696403)) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 119857237147676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1080990361923141686) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 972878684648833046) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 120407060603027) (lf 131955086458956) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117039) (lf 8855464088253328293964) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 909828290939273254) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 1008911880453062800) (lf 9371972895929856196636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177349128326) (lf 8191029983444245594120) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175186096) (lf 1138742))) (node (node (node (lf 1188959098322862084) (lf 126452897726518) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234469) (lf 8855473082258443518004) (lf 11611234469) (lf 11611234469)) (node (lf 12544308436063486623764) (lf 828744804740546580) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195149)) (node (node (lf 1319057) (lf 131952938975276) (lf 1319057) (lf 1319057)) (node (lf 12416622741) (lf 9371900854828492554298) (lf 12416622741) (lf 12416622741)) (node (lf 1144037465621479582) (lf 6493974574551758274586) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3440955)) (node (node (lf 1279039888305635340) (lf 125359358771296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575609) (lf 9371981933915436531796) (lf 12953575609) (lf 12953575609)) (node (lf 62129454243941) (lf 855777394668585002) (lf 62129454243941) (lf 62129454243941)) (lf 3309935)) (node (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 5534689831825006821388) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958565) (lf 15033171979)))) (node (node (node (node (lf 548899) (lf 85771235541020) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 9372026947921477763116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (lf 13872496543863466164312)) (node (node (lf 81000834017446539126980612) (lf 981901273039798283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1116998268757737526) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856315781190) (lf 828753600833699860) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3244315)) (node (node (lf 46731190509573) (lf 15033172022) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325099) (lf 8412697187890150195264) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 828759098794573850) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 4228112407) (lf 8043591149838238384156) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 9372063005305799114848) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574767) (lf 8781541996272953114686) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1080958476085461003) (lf 1089541) (lf 1089541)) (node (lf 828759099600830600) (lf 8412580087702768582708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1843407) (lf 7305658327697637818380) (lf 1843407) (lf 1843407)) (lf 140204310388927)) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 1035947767908483126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275482) (lf 6272586621870053474326) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 112163071557696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 9372026958916594040896) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 1071944679627227168) (lf 125909316706469) (lf 125909316706469)) (lf 3408215)) (node (node (lf 35736342732817) (lf 9371783744745506291740) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758931077) (lf 87968782811168) (lf 13758931077) (lf 13758931077)) (lf 17114718415) (lf 9328574471))) (node (node (node (lf 13221666949) (lf 1116991671687872523) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 8412697181293080428596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 7453340366678639755276) (lf 14698586323) (lf 14698586323)) (lf 3449251)) (node (node (lf 3288473613) (lf 131951865233436) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1144046255204073526) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 7969849206241004863510) (lf 6510338079) (lf 6510338079)) (lf 3391797)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 9371981929517390020684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 1071957877524906022) (lf 131407143526567) (lf 131407143526567)) (lf 3457381)) (node (node (lf 2886000675) (lf 8043591158634331406380) (lf 2886000675) (lf 2886000675)) (node (lf 1777863) (lf 7010510420318724866056) (lf 1777863) (lf 1777863)) (lf 811091) (lf 12886007872))) (node (node (node (lf 145136608681990) (lf 139646432886795) (lf 145136608681990) (lf 145136608681990)) (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 6125012668180596998164) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 9371954898024021098554) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 7969714100451206758426) (lf 1843297) (lf 1843297)) (lf 3162431)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8486511200076538052698) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621357445551800420) (lf 972874283515314224) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3441009)) (node (node (lf 55528894275589) (lf 8855301941074556616748) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893198019) (lf 6124985642184786214924) (lf 13893198019) (lf 13893198019)) (lf 8523817079) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 918833285130797108) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 7453178237092054122508) (lf 7449862223) (lf 7449862223)) (lf 136905775325369)) (node (node (lf 7527046286980976582794) (lf 1144030862041055243) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1008918473160097846) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 7010528441314304147476) (lf 6510288981) (lf 6510288981)) (lf 3440925)) (node (node (lf 10182981046450943836164) (lf 16643981366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 9371927879724791709760) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 7453376403172240179226) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 10805829783) (lf 8855247889082935050268) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 13503584177088541343790) (lf 999903577860980798) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 98959670804491) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275464) (lf 8043699249423435006004) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679505) (lf 8781397853597086302220) (lf 1679505) (lf 1679505)) (lf 140204243271870)) (node (node (lf 1433739) (lf 1144050654123114616) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 1026943867054456886) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066955) (lf 828750302432985110) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 10604437638) (lf 125357211287616) (lf 10604437638) (lf 10604437638)) (node (lf 35738356211743) (lf 9150539935839179931724) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909249589412) (lf 855785095276511268) (lf 125909249589412) (lf 125909249589412)) (lf 3391835)) (node (node (lf 10625756967207516225552) (lf 8855355975473992138780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 5682227753418909384712) (lf 125908377247941) (lf 125908377247941)) (lf 9372026984762097385646) (lf 10470121500))) (node (node (node (lf 188423) (lf 105557411676171) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8412724202890844700724) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 7453376395475658784780) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 9731940489) (lf 11543167020) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 8191246163922941165590) (lf 140202833862875) (lf 140202833862875)) (lf 3522869)) (node (node (lf 8043618172539944263818) (lf 136353669906516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019871287591070) (lf 8486511196778003169364) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143297191) (lf 8781505954281794551846) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 12013838499) (lf 864785690750533676) (lf 12013838499) (lf 12013838499)) (node (lf 1613961) (lf 7305766411889671651336) (lf 1613961) (lf 1613961)) (lf 2023651) (lf 13691347020))) (node (node (node (lf 106507) (lf 1026922976333217803) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1008908577555300406) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 7010456383720266088468) (lf 118761551708308) (lf 118761551708308)) (lf 3293455)) (node (node (lf 10403094675) (lf 119858847760436) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 9371972912422530613306) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818464) (lf 7453223280784909303834) (lf 193520556818464) (lf 193520556818464)) (lf 3350935)) (node (node (lf 10805813397) (lf 139653278580836) (lf 10805813397) (lf 10805813397)) (node (lf 106115288670369) (lf 8855464095949909688410) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040878283) (lf 104465953521726) (lf 16040878283) (lf 16040878283)) (lf 3391859)) (node (node (lf 125906229436579) (lf 8486457131592242069548) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 7010429357724455305228) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 15436177510))))) (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 8486529189186280128556) (lf 125906229436549) (lf 125906229436549)) (node (lf 182524098150412) (lf 8191020978444014092300) (lf 182524098150412) (lf 182524098150412)) (lf 974903)) (node (node (lf 1269899) (lf 1008911876090232843) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 918839882200645686) (lf 7449468967) (lf 7449468967)) (node (lf 5973368855) (lf 7305631310497920057364) (lf 5973368855) (lf 5973368855)) (lf 3326229)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 8265060184905422045248) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101272225) (lf 828755800259641370) (lf 15101272225) (lf 15101272225)) (lf 3506497)) (node (node (lf 2214846491) (lf 139654083887216) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 9372026973210245202010) (lf 5033746499) (lf 5033746499)) (node (lf 15973761194) (lf 999917876880851032) (lf 15973761194) (lf 15973761194)) (lf 3408249))) (node (node (node (lf 1204363) (lf 1144000075715018763) (lf 1204363) (lf 1204363)) (node (lf 12416589991) (lf 1080962874132054068) (lf 12416589991) (lf 12416589991)) (node (lf 13893198023) (lf 828750301761896460) (lf 13893198023) (lf 13893198023)) (lf 3113076)) (node (node (lf 385035) (lf 1144034161448697946) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 1008922871206674486) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 891813891221798932) (lf 136904298930389) (lf 136904298930389)) (lf 3244321)) (node (node (lf 117110136283269) (lf 119859250413626) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581237) (lf 8486529200181396406336) (lf 1581237) (lf 1581237)) (node (lf 57731139264549) (lf 855785095008075808) (lf 57731139264549) (lf 57731139264549)) (lf 3490125)) (node (node (lf 14966579355) (lf 981870486713974812) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 9372063008604333998182) (lf 13758931139) (lf 13758931139)) (lf 16175194287) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1008905279020367879) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 9371864822732938641460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16175079569) (lf 7969759128750899150860) (lf 16175079569) (lf 16175079569)) (lf 3187075)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 1080989262411497526) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060489244826) (lf 8191102048734865047574) (lf 122060489244826) (lf 122060489244826)) (lf 3506477)) (node (node (lf 85232590957989897477251082) (lf 116561923440716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 9150593979034708475980) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731273252903) (lf 855785095410728998) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 1008911880453079196) (lf 8855446047466539712540) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736546106338197510) (lf 828743704423596040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723713584) (lf 12080734260))) (node (node (node (lf 1368199) (lf 123151745204235) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 8486529193584326639668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 46734814781461) (lf 5682272796012252938260) (lf 46734814781461) (lf 46734814781461)) (lf 3293449)) (node (node (lf 11879456905) (lf 119858310889516) (lf 11879456905) (lf 11879456905)) (node (lf 12148170917) (lf 9371864826031473524794) (lf 12148170917) (lf 12148170917)) (node (lf 140202699612319) (lf 6051252716781923729434) (lf 140202699612319) (lf 140202699612319)) (lf 3522871)) (node (node (lf 18143888236557) (lf 131956025983066) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9371972926716181774420) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 7305766430581369323562) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162479)) (node (node (lf 12013887651) (lf 1026915279751790636) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 8191246156226359771144) (lf 50033081294923) (lf 50033081294923)) (lf 1728691) (lf 14630469643)))) (node (node (node (node (lf 286731) (lf 17046790270) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 7969669056758351577100) (lf 112713499443340) (lf 112713499443340)) (lf 139654621749478)) (node (node (lf 42334217805837) (lf 954875280517398604) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1026926274868150326) (lf 12819243183) (lf 12819243183)) (node (lf 6376022039) (lf 6493992585651732906004) (lf 6376022039) (lf 6376022039)) (lf 3293463)) (node (node (lf 1220629) (lf 13690830902) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 8486457142587358347328) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024067) (lf 7453250302382673575962) (lf 6913024067) (lf 6913024067)) (lf 3195205)) (node (node (lf 2080595991) (lf 810733698457960476) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 9371972933313251541088) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 7969885257028256448574) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 7527136372163099492404) (lf 11879620745) (lf 11879620745)) (node (lf 16040714439) (lf 6272640659568023879692) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640382)) (node (node (lf 81605370723245044590002182) (lf 1144037459983581280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 1117009263874179126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 1071957876316946452) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 954862087049461892) (lf 131953878499386) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482909) (lf 9150620994035402981440) (lf 1482909) (lf 1482909)) (node (lf 13134604255219359170596) (lf 7969876233336327274528) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473749)) (node (node (lf 8191210140627843104918) (lf 1080949679992520732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 855760902866583564) (lf 125908377182403) (lf 125908377182403)) (lf 17114718439) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1080962874132037639) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 9150539922645040398388) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 855785093665898508) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1117019159478976566) (lf 3959873587) (lf 3959873587)) (node (lf 6510338139) (lf 999900282413105174) (lf 6510338139) (lf 6510338139)) (lf 3244337)) (node (node (lf 120409073885339) (lf 136353133035596) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117023) (lf 9150611993433217990732) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798886) (lf 972878685722574886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 5903651732698609958920) (lf 1630405) (lf 1630405)) (lf 974947) (lf 12483354682))) (node (node (node (lf 1188959098322862084) (lf 126453166161974) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686309) (lf 9150620987438333214772) (lf 11879686309) (lf 11879686309)) (node (lf 12544308434414017740820) (lf 7010438369321756573716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244301)) (node (node (lf 1450129) (lf 136350985551916) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 9371954918371161129118) (lf 828750302701420570) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473723)) (node (node (lf 1279038238836817932) (lf 126458870415456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 9150666041026793046100) (lf 12953575585) (lf 12953575585)) (node (lf 66527500755045) (lf 855785096081817648) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 55528894275619) (lf 9371783753541599313964) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 5682263784414951669772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 958549) (lf 15033524320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 9372062976718496792620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 6493947545257412608012) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583272)) (node (node (lf 6346382602072256233604) (lf 981901276328181844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1144019866924613686) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315781142) (lf 7969741118750436147220) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3277083)) (node (node (lf 46732801187861) (lf 15301640246) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758555) (lf 8486484164185122619456) (lf 12550758555) (lf 12550758555)) (node (lf 15369789603) (lf 7453277323980437848090) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 6375596055) (lf 8264952078723155656732) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8855473108646722584676) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 8191327250706466537534) (lf 69826438291535) (lf 69826438291535)) (lf 3375485))) (node (node (node (lf 872488965) (lf 1116987273641295883) (lf 872488965) (lf 872488965)) (node (lf 101166882275492) (lf 8486367063997741006900) (lf 101166882275492) (lf 101166882275492)) (node (lf 1974479) (lf 7453232280287582666764) (lf 1974479) (lf 1974479)) (lf 140204310257855)) (node (node (lf 1433745) (lf 1144039658134208523) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1080983764853276726) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224209946) (lf 828747003898052630) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162411)) (node (node (lf 86871553228934) (lf 116561118134336) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244527) (lf 9372062987713613070400) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369781444) (lf 828753601907441700) (lf 15369781444) (lf 15369781444)) (lf 3424599)) (node (node (lf 53330676293661) (lf 8486367050803601473564) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369674949) (lf 101166210785318) (lf 15369674949) (lf 15369674949)) (lf 17114718383) (lf 136348502523915))) (node (node (node (lf 13221798021) (lf 1144013269854748683) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7969849200743446724620) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 1144050653250650166) (lf 12550824099) (lf 12550824099)) (node (lf 6376087631) (lf 8191210135125922136086) (lf 6376087631) (lf 6376087631)) (lf 3424565)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689390) (lf 9150666036628746534988) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 127008828350631) (lf 7305766428382346068006) (lf 127008828350631) (lf 127008828350631)) (lf 3506533)) (node (node (lf 6644097059) (lf 8412526040109193527340) (lf 6644097059) (lf 6644097059)) (node (lf 1630345) (lf 7010528434717234380808) (lf 1630345) (lf 1630345)) (lf 811059) (lf 12885426187))) (node (node (node (lf 1122437) (lf 139647305891894) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 918836583665713206) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 6272586620770541846548) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 1812127763) (lf 105565196386356) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8486529196882861523002) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 6272631660065350516762) (lf 53332690018337) (lf 53332690018337)) (lf 3244351)) (node (node (lf 10537361557) (lf 126459138850916) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 8855446081551400173658) (lf 12953526449) (lf 12953526449)) (node (lf 1621361843598311524) (lf 891817192172601406) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457393)) (node (node (lf 12148056227) (lf 9371810775139363586092) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 6272559594774731063308) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 15301959780)))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 981883680853508148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 7969687071156861091852) (lf 1695947) (lf 1695947)) (lf 16712122584)) (node (node (lf 7527046286980775231620) (lf 1144030862913814612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1026932871938015286) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 828759098391920660) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 117108525670547) (lf 17046683702) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581243) (lf 8412724209487914467392) (lf 1581243) (lf 1581243)) (node (lf 1859779) (lf 909811794104107034) (lf 1859779) (lf 1859779)) (lf 3244363)) (node (node (lf 12819112095) (lf 837755296490635292) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 9372026978707803340900) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 1071961172301643838) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 837768490630152203) (lf 1409392645) (lf 1409392645)) (node (lf 101166882259080) (lf 8265060178308352278580) (lf 101166882259080) (lf 101166882259080)) (node (lf 16175079629) (lf 6494019602851450667020) (lf 16175079629) (lf 16175079629)) (lf 140204243140798)) (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1035951066443415606) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 8191075027137100775446) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 9371900864724097204300) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369535652) (lf 7969849213937586257956) (lf 15369535652) (lf 15369535652)) (lf 3440987)) (node (node (lf 123708011454623) (lf 9371864809538799108124) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 5903588682303826657288) (lf 117111747289221) (lf 117111747289221)) (lf 1974385) (lf 11543830572))) (node (node (node (lf 319495) (lf 112159514787894) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 981901281160872082) (lf 891789699013197836) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178761)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 8412580091001303466042) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025195679) (lf 891795196571336726) (lf 123710025195679) (lf 123710025195679)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 139652204838996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019321196232862) (lf 8855446078252865290324) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 8191246172719034187814) (lf 135805189808295) (lf 135805189808295)) (lf 3228009)) (node (node (lf 15235063971) (lf 918828887084285996) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 7969849198544423469064) (lf 14564237449) (lf 14564237449)) (lf 2023635) (lf 14228185172))) (node (node (node (lf 221195) (lf 1080966172666970123) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1026922976333217846) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 7969687075554907602964) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326223)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 8855473085556978401338) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556769312) (lf 6272640667264605274138) (lf 193520556769312) (lf 193520556769312)) (lf 3375425)) (node (node (lf 10805813389) (lf 131956831289446) (lf 10805813389) (lf 10805813389)) (node (lf 869299194036617376) (lf 9150612001129799385178) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040878251) (lf 972886383511928902) (lf 16040878251) (lf 16040878251)) (lf 3424627)) (node (node (lf 15369347237) (lf 8855392013067104190508) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (lf 1040503) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980293) (lf 666609717644263436) (lf 13758980293) (lf 13758980293)) (lf 17114800375)) (node (node (lf 1400971) (lf 1026926274868150283) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 954868679756480566) (lf 7449600047) (lf 7449600047)) (node (lf 6376071239) (lf 7969714097152671875092) (lf 6376071239) (lf 6376071239)) (lf 3162391)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8486421113790339317824) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 7010528444612839030810) (lf 123709958062240) (lf 123709958062240)) (lf 3522881)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 9372063002007264231514) (lf 13356277955) (lf 13356277955)) (node (lf 15973564586) (lf 122058139566174) (lf 15973564586) (lf 15973564586)) (lf 3424633))) (node (node (node (lf 1335435) (lf 810742494416699403) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 1144013269854765108) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 7010483400919983849484) (lf 14966972619) (lf 14966972619)) (lf 2089087)) (node (node (lf 647179) (lf 1026943869671735392) (lf 647179) (lf 647179)) (node (lf 62126769446929) (lf 1026937269984591926) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711885013) (lf 972878684514615316) (lf 16711885013) (lf 16711885013)) (lf 3277089)) (node (node (lf 810733704834072708) (lf 123157785346106) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581229) (lf 8855464081656258527296) (lf 1581229) (lf 1581229)) (node (lf 55531981545509) (lf 891813892027105312) (lf 55531981545509) (lf 55531981545509)) (lf 3375445)) (node (node (lf 12819095703) (lf 1008892084880850972) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 9372063014101892137072) (lf 14295802051) (lf 14295802051)) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 10000343173) (lf 1008905279020367883) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 8265096207105371308084) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069697327248) (lf 765688909446594572) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3195139)) (node (node (lf 1695903) (lf 112160655638556) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1117018059967332406) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 7969786155846221561878) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 85232590957989897410068490) (lf 123158993305676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 9371954907919625748556) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808365607) (lf 882806693175001126) (lf 61029808365607) (lf 61029808365607)) (lf 3440993)) (node (node (lf 8265006124671624773776) (lf 8486529180390187106332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503777987) (lf 7969660047360073564168) (lf 15503777987) (lf 15503777987)) (lf 202317723664432) (lf 1105974))) (node (node (node (lf 1630343) (lf 123154631229494) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8855464075059188760628) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 5903633724897170210836) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 1187977) (lf 123156845821996) (lf 1187977) (lf 1187977)) (node (lf 12148170901) (lf 8265096210403906191418) (lf 12148170901) (lf 12148170901)) (node (lf 1144037465621479630) (lf 6125039693076896153626) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359035)) (node (node (lf 15944730714125) (lf 136354072559706) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 8855473099850629562452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 7969849217236121141290) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244399)) (node (node (lf 15235113123) (lf 1080958476085542956) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 8191327221019652587528) (lf 50032947060803) (lf 50032947060803)) (lf 135255098540210) (lf 14630871130)))) (node (node (node (node (lf 548875) (lf 810733698323546123) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 9371981911925203976236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 80999653353768227677749252) (lf 1117004865827602443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1035933474257109046) (lf 16040468655) (lf 16040468655)) (node (lf 5570617367) (lf 828752501322055700) (lf 5570617367) (lf 5570617367)) (lf 3162395)) (node (node (lf 46731190509587) (lf 14227767350) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814563866) (lf 8855392024062220468288) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 765696606027989018) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 4228112411) (lf 7527082315773431414812) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9371981940512506298464) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574823) (lf 8191246185913173721150) (lf 69826572574823) (lf 69826572574823)) (lf 3539321))) (node (node (node (lf 1597603) (lf 1008900880973791243) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 8043645206227906461748) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310)) (node (node (lf 1187979) (lf 1080989262411497483) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 1144030862041055286) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 7969849205141493235732) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 954862087519248516) (lf 136351925076026) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1417373) (lf 9371981922920320254016) (lf 1417373) (lf 1417373)) (node (lf 13134604253569890156580) (lf 891800694129475616) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490133)) (node (node (lf 1318945) (lf 1144000075715231772) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 765696606900404250) (lf 14295867589) (lf 14295867589)) (lf 16040911055) (lf 1105931))) (node (node (node (lf 13221601413) (lf 1080962874132037643) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 9371900851529957670964) (lf 11745452195) (lf 11745452195)) (node (lf 745555) (lf 7231979437793722482700) (lf 745555) (lf 745555)) (lf 3318163)) (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 1144040757645852726) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 101165136936982) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 102815008776339) (lf 139651667968076) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 8855473095452583051340) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214755541699262988326) (lf 999900283486847014) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391845)) (node (node (lf 2617548835) (lf 9371981903129110954012) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 8191075019440519381000) (lf 14564253893) (lf 14564253893)) (lf 974931) (lf 12482723851))) (node (node (node (lf 1188959098322862084) (lf 131948911968267) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 9371981916323250487348) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 7969669061156398088212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260685)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 12148056213) (lf 9150566947541339553850) (lf 12148056213) (lf 12148056213)) (node (lf 1144037465621381278) (lf 7010483408616565243930) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3506491)) (node (node (lf 1279039888305586188) (lf 131956428636256) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 9372026969911710318676) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642343) (lf 7969849220534656024624) (lf 66528037642343) (lf 66528037642343)) (lf 3375473)) (node (node (lf 29140078338053) (lf 7527136367765052981292) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758980291) (lf 5903624713299868942348) (lf 13758980291) (lf 13758980291)) (lf 958517) (lf 15301640199)))) (node (node (node (node (lf 1106053) (lf 864776894657298443) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 837768490630168628) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 828747003226963980) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583256)) (node (node (lf 7526974222789667537028) (lf 1117009263874179083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 954875276826345526) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422855913029654) (lf 6494019607249497178132) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3326235)) (node (node (lf 46732801122309) (lf 15435874358) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276699) (lf 8855419045659984740416) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 7453340374375221149722) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 6375858207) (lf 8412526031313100505116) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 9150621013826612281444) (lf 15235375299) (lf 15235375299)) (node (lf 13503584177088541540398) (lf 972881980096708670) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 8855301945472603127860) (lf 96768164659336) (lf 96768164659336)) (node (lf 1843405) (lf 7969741114352389636108) (lf 1843405) (lf 1843405)) (lf 140203773386943)) (node (node (lf 1695889) (lf 1117019160754192486) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 1117012562409111606) (lf 16174686381) (lf 16174686381)) (node (lf 1558295504352788506) (lf 7010456384819777716246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179)) (node (node (lf 86871553228934) (lf 119859653066816) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 8265096220299510841420) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369781412) (lf 7969759141945038684196) (lf 15369781412) (lf 15369781412)) (lf 3490135)) (node (node (lf 10625612834976808796176) (lf 9371810766343270563868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295801989) (lf 909831586185822270) (lf 14295801989) (lf 14295801989)) (lf 140203773452495) (lf 10470088732))) (node (node (node (lf 1105927) (lf 102263641554998) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 8855419039062914973748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 8191210129628363997196) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 3288473609) (lf 139648446742556) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 8523604059) (lf 855766399552307222) (lf 8523604059) (lf 8523604059)) (lf 3473717)) (node (node (lf 6862900449933387776138) (lf 126458065109076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019871287689374) (lf 9150566961834990714964) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805726941383) (lf 7969849215037097885734) (lf 135805726941383) (lf 135805726941383)) (lf 3539301)) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 11208532131) (lf 11208532131)) (node (lf 14564253833) (lf 7010555456314998652936) (lf 14564253833) (lf 14564253833)) (lf 679987) (lf 12886040640))) (node (node (node (lf 1187977) (lf 864793387331960843) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 954865381221548086) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 6493947549655459119124) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 5570224147) (lf 112162266251316) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 8855464078357723643962) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818520) (lf 6493992588950267789338) (lf 193520556818520) (lf 193520556818520)) (lf 3277119)) (node (node (lf 10537361549) (lf 131956697071716) (lf 10537361549) (lf 10537361549)) (node (lf 12953526433) (lf 9150593986731289870426) (lf 12953526433) (lf 12953526433)) (node (lf 1621361844068098150) (lf 972881985465417790) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3482023)) (node (node (lf 15369281699) (lf 8043735273822407524396) (lf 15369281699) (lf 15369281699)) (node (lf 14698504387) (lf 6493920523659648335884) (lf 14698504387) (lf 14698504387)) (lf 991351) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 1008905279020384308) (lf 11879637157) (lf 11879637157)) (node (lf 1695943) (lf 693631315408535564) (lf 1695943) (lf 1695943)) (lf 16712122552)) (node (node (lf 253969) (lf 1008926172627337306) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 1035940071326974006) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967257) (lf 7010555462912068419604) (lf 8120967257) (lf 8120967257)) (lf 3522845)) (node (node (lf 117110136283283) (lf 105565599039546) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532085) (lf 8486511185782886891584) (lf 1532085) (lf 1532085)) (node (lf 1859747) (lf 7969732118148251156512) (lf 1859747) (lf 1859747)) (lf 3342667)) (node (node (lf 14966595743) (lf 864776894657511452) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 9372063007504822370404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175194343) (lf 972886378143219782) (lf 16175194343) (lf 16175194343)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 864790088797028363) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8412634130898297126964) (lf 1400875) (lf 1400875)) (node (lf 1974497) (lf 7010528436916257636364) (lf 1974497) (lf 1974497)) (lf 140203706269886)) (node (node (lf 1302663) (lf 98966515908636) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 1080987063388209206) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 720658410730946582) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 50031738724379) (lf 131954281152576) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 9150566957436944203852) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 828755801064947750) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 123708011454609) (lf 8412670146501176623132) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 7969624018563054534664) (lf 125908377182341) (lf 125908377182341)) (lf 62129856913457) (lf 11543085067))) (node (node (node (lf 581639) (lf 116557561364534) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 8855446060660679245876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 8781541968785162420236) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 11879456909) (lf 105564659515436) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 8486367067296275890234) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202833862863) (lf 8191327228716233981974) (lf 140202833862863) (lf 140202833862863)) (lf 3408183)) (node (node (lf 8043618172539877081226) (lf 123159932829786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 8486529211176512684116) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 8191327237512327004198) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260777)) (node (node (lf 11476983971) (lf 954857684640120876) (lf 11476983971) (lf 11476983971)) (node (lf 1777801) (lf 8191210127429340741640) (lf 1777801) (lf 1777801)) (lf 2023603) (lf 14227767307))) (node (node (node (lf 352267) (lf 1116994970222805003) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1035930175722176566) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 6272613642368306118676) (lf 117112082825364) (lf 117112082825364)) (lf 3178773)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 9371981919621785370682) (lf 12953526453) (lf 12953526453)) (node (lf 15101321433) (lf 828753601236353050) (lf 15101321433) (lf 15101321433)) (lf 3408193)) (node (node (lf 10537312397) (lf 136354877866086) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 9371972930014716657754) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 999907981276201030) (lf 16040681643) (lf 16040681643)) (lf 3506547)) (node (node (lf 12148056197) (lf 8412697176895033917484) (lf 12148056197) (lf 12148056197)) (node (lf 182524098199620) (lf 7305577262904345001996) (lf 182524098199620) (lf 182524098199620)) (lf 8523800631) (lf 16107044875))))) (node (node (node (node (node (lf 548869) (lf 17046757502) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 8781316788803793485836) (lf 13758980237) (lf 13758980237)) (lf 16712130791)) (node (node (lf 1663115) (lf 1080969471201902603) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 981890277923356726) (lf 11879702699) (lf 11879702699)) (node (lf 6376071191) (lf 720657311219318804) (lf 6376071191) (lf 6376071191)) (lf 3227927)) (node (node (lf 14161240211) (lf 12482723894) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 9371864829330008408128) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7231889373497756303386) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 4228128799) (lf 8043555121041219354652) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 15168258218) (lf 130854232637544) (lf 15168258218) (lf 15168258218)) (lf 3449251))) (node (node (node (lf 1597579) (lf 94561624227851) (lf 1597579) (lf 1597579)) (node (lf 12416508041) (lf 8412553066105004310580) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 7969714092754625363980) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 647199) (lf 1080987063388209163) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1035944469373550646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 999900282278887444) (lf 16711950553) (lf 16711950553)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 125356808634426) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581213) (lf 9150611986836148224064) (lf 1581213) (lf 1581213)) (node (lf 57731139018789) (lf 972878685319921696) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 14966579351) (lf 1026906483658768412) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 666609718516678668) (lf 15369543875) (lf 15369543875)) (lf 140203907735759) (lf 3441023))) (node (node (node (lf 13221568645) (lf 1008905281906409524) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8412670159695316156468) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 7010555458514021908492) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1144039658134208566) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 855785094336987158) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 120407194837147) (lf 125358016593996) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117051) (lf 8486529206778466173004) (lf 140200686117051) (lf 140200686117051)) (node (lf 56631493189671) (lf 891813892429758502) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)) (node (node (lf 1008911880453079184) (lf 8855464061865049227292) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 7969669054559328321544) (lf 15503843527) (lf 15503843527)) (lf 16175194289) (lf 442379))) (node (node (node (lf 1122313) (lf 125351036895243) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9371972909123995729972) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 6272568606372032331796) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3178765)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (node (lf 12416622757) (lf 8855392020763685584954) (lf 12416622757) (lf 12416622757)) (node (lf 1008928926708908190) (lf 6272613645666841002010) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391803)) (node (node (lf 18143888187405) (lf 139652607492186) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 9150621005030519259220) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 8191210146121038413866) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 1144008871808253996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 972852293282758664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991349) (lf 15033491552)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 6125012663782550487052) (lf 5302214727) (lf 5302214727)) (lf 66528440295513)) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1080969471201902646) (lf 11745452199) (lf 11745452199)) (node (lf 6375923735) (lf 6272640663966070390804) (lf 6375923735) (lf 6375923735)) (lf 3195163)) (node (node (lf 46732801122323) (lf 14630469686) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414162721943142426) (lf 9371900858127027437632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876195) (lf 8781415875692177211418) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 6375596059) (lf 7822230220953321111580) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 9372026976508780085344) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574799) (lf 891817186803892286) (lf 69826572574799) (lf 69826572574799)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 8265006135112823734324) (lf 12416589961) (lf 12416589961)) (node (lf 1695949) (lf 7010510422517748121612) (lf 1695949) (lf 1695949)) (lf 140204310388959)) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 1026940568519524406) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 5903651740395191353366) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863)) (node (node (lf 3691241495) (lf 139650460008506) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9150666030031676768320) (lf 1564735) (lf 1564735)) (node (lf 13134604255219358924836) (lf 972865487422292000) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3539285)) (node (node (lf 35736342749213) (lf 7084387479601361141788) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369609413) (lf 855771897982861344) (lf 15369609413) (lf 15369609413)) (lf 16040911023) (lf 85771235328007))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 11074183301) (lf 11074183301)) (node (lf 12550758563) (lf 8265123228703135580212) (lf 12550758563) (lf 12550758563)) (node (lf 680003) (lf 7305766414088694906892) (lf 680003) (lf 680003)) (lf 3416479)) (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1117024657037197366) (lf 12148170915) (lf 12148170915)) (node (lf 8523620447) (lf 7305766419586253045782) (lf 8523620447) (lf 8523620447)) (lf 3375413)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 9150621000632472748108) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143526599) (lf 101166210678822) (lf 131407143526599) (lf 131407143526599)) (lf 3424613)) (node (node (lf 2885984291) (lf 7822230229749414133804) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 828753600028393480) (lf 13356277897) (lf 13356277897)) (lf 974899) (lf 12483387450))) (node (node (node (lf 145136138895364) (lf 139647037456438) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879686285) (lf 9150666023434607001652) (lf 11879686285) (lf 11879686285)) (node (lf 119311307530437) (lf 6051225691885624573972) (lf 119311307530437) (lf 119311307530437)) (lf 3293453)) (node (node (lf 1543675923) (lf 12080037940) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 8412724206189379584058) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1144036915530023070) (lf 7453205266386399789082) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522875)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 8412724223781565628506) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642341) (lf 855780693203468336) (lf 66528037642341) (lf 66528037642341)) (lf 3408241)) (node (node (lf 55528894341157) (lf 8486367059599694495788) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 6051198665889813790732) (lf 14698520779) (lf 14698520779)) (lf 2023543) (lf 15301927012)))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 864790088797044788) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 7010456379322219577356) (lf 7449731143) (lf 7449731143)) (lf 1693419988130267224)) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 981896874993221686) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 828755799856988180) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 10182836931262867980292) (lf 16107044918) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 9150566950839874437184) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 10805829787) (lf 8486313007608072929308) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503521126143398363182) (lf 8781623061066245931070) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1144008871808172043) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 9371810779537410097204) (lf 101166211170440) (lf 101166211170440)) (node (lf 1974477) (lf 747674510937079820) (lf 1974477) (lf 1974477)) (lf 140204243271902)) (node (node (lf 1302667) (lf 1144046255204073483) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 1144034160575987766) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287405265141786) (lf 8191048005539336503318) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244331)) (node (node (lf 10134634630) (lf 123158187999296) (lf 10134634630) (lf 10134634630)) (node (lf 35738356211759) (lf 8855392030659290234956) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 7969786163542802956324) (lf 125909249589412) (lf 125909249589412)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 8486421093999130017820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369543813) (lf 5460866824533992112136) (lf 15369543813) (lf 15369543813)) (lf 140203773452463) (lf 10469212171))) (node (node (node (lf 73735) (lf 102258474139659) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 9150566944242804670516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 855760901994168332) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 7822284280641524072506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8523604047) (lf 7969885235038023893014) (lf 8523604047) (lf 8523604047)) (lf 3506485)) (node (node (lf 8043492070650799079562) (lf 131955623329876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588751483038) (lf 8412724220483030745172) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805726941351) (lf 855775195645329446) (lf 135805726941351) (lf 135805726941351)) (lf 3424615)) (node (node (lf 11476967587) (lf 837764092583657516) (lf 11476967587) (lf 11476967587)) (node (lf 1777861) (lf 8191147077034557440008) (lf 1777861) (lf 1777861)) (lf 13651122103079349665842) (lf 13691314252))) (node (node (node (lf 1138699) (lf 954865381221548043) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 981886979388424246) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 828747003763834900) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150611983537613340730) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 828752501724708890) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309887)) (node (node (lf 88521223348365) (lf 136354743648356) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953460897) (lf 8486529214475047567450) (lf 12953460897) (lf 12953460897)) (node (lf 1621361844068098148) (lf 999903583229689918) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3359091)) (node (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 828743704692031500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 15435874315)))) (node (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 1026919677798301748) (lf 12416508069) (lf 12416508069)) (node (lf 1827023) (lf 8781343810401557757964) (lf 1827023) (lf 1827023)) (lf 136905708208312)) (node (node (lf 385041) (lf 1080983764853276679) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 1080976068271767606) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769429) (lf 7969786154746709934100) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 117108525670533) (lf 112162668904506) (lf 117108525670533) (lf 117108525670533)) (node (lf 1532077) (lf 8855446067257749012544) (lf 1532077) (lf 1532077)) (node (lf 1876069) (lf 828753601639006240) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 10671579287) (lf 918820090991263772) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 9150666050922397696102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114734831) (lf 999917871512141912) (lf 17114734831) (lf 17114734831)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 918833289358835764) (lf 4630618117) (lf 4630618117)) (node (lf 32438613270563) (lf 8486421107193269551156) (lf 32438613270563) (lf 32438613270563)) (node (lf 1843345) (lf 7305676342096147333132) (lf 1843345) (lf 1843345)) (lf 1148553160883421374)) (node (node (lf 1433735) (lf 10469425180) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 1144037459110920246) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 828753600967917590) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 85231410240267290920763402) (lf 136352327729216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 8412724216084984234060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 828759099599880230) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 864779649745649808) (lf 8855392004271011168284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 5682263782215928414216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723713640) (lf 11543863340))) (node (node (node (lf 1122439) (lf 119852807667723) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 9150593965840568942644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933972369477) (lf 909804097522712588) (lf 48933972369477) (lf 48933972369477)) (lf 3227913)) (node (node (lf 1187981) (lf 112161729380396) (lf 1187981) (lf 1187981)) (node (lf 11363716796102272647188) (lf 8855301948771138011194) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202833862815) (lf 972859989864153110) (lf 140202833862815) (lf 140202833862815)) (lf 3424567)) (node (node (lf 1286173) (lf 125358956118106) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8855464092651374805076) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 972868785957175334) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309929)) (node (node (lf 12013854883) (lf 981879282806997036) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 855758702970912776) (lf 118760544960648) (lf 118760544960648)) (lf 1859795) (lf 14228217940))) (node (node (node (lf 614411) (lf 1144016568389681163) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1080966172666970166) (lf 7449468971) (lf 7449468971)) (node (lf 118761551593620) (lf 828750302298767380) (lf 118761551593620) (lf 118761551593620)) (lf 3195157)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 9150666026733141884986) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 7453232287984164061210) (lf 123710025179297) (lf 123710025179297)) (lf 3440961)) (node (node (lf 720662262378037388) (lf 139653412798566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 8855473103149164445786) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 108864000032838) (lf 15235375275) (lf 15235375275)) (lf 3252619)) (node (node (lf 15369412773) (lf 8855419034664868462636) (lf 15369412773) (lf 15369412773)) (node (lf 182524098199564) (lf 7453151215494289850380) (lf 182524098199564) (lf 182524098199564)) (lf 974951) (lf 16107266160))))))
set_option maxRecDepth 524288 in
private def p26527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e6030819902711a1e03d83070502074412286b70efe1a1c740c18d00b60bcc7404dd98a023762763c05700d13b160ce84ff03813b0e27f81c2879301941e44ec189fe3afe0ce84ec9d7b167c31e46f78e821bda75dc5db0c751c7637c871c8d1b1e3c3464eb981de04c275bc02b077d3ad607c802e9d670b246e24133833204ca758c19901913abe2fe8dc48cef17ec711420f80b6083a055c67701553ab60758eab883a0322754c0eb1d4f107c06449af93360cec4d742ad855a0322752c2af01913a8e1af81b49d431c4432d4e9f87060faa3b9c773015538a613d8e289d3b03ac74d47198f221c6274dc085050e0322338c05700db02ac338878f0cb601b40028e2a9d33018c14480c88d5f0bcc35740918066024274bc0d5081e192274ac0d5082a150c324467b8cf602aa749c6270689192602b864893e719c405549e993d227cc19e89d89c5738ac10747798f2e1de42eb4ddf809e377a747c0571d1d3a4632f86ca80e3015c0384e8f806e01a2727c0d304ea1aba71dc0571c8101ae02b803900d538de1af82aa8d5f015c71d87410d5e083400780051c6d38ee02b86630d16393a3b9c77304211bd63b386f48c8b004c0558e3b0c893a3607b8e8b80c2069c09a470d8efe1c32339c6730155045e01a805701a60584035867f022d3a2673c83669d0f39840da4e8580ae0334046806b1d07197c3354e8181e604c273fc44d099612c273ec4cb1715090603e82409ceb179c73a4e7b866a0d82373c7a50d731e5c373466f8d721d043374e798f0a1bfa73bc6130f2b188c3c187970f29195632a872c8e8b1d1427b46c98bda1b2273ac5f10c251ce63cb87388f0b1e1c3c246798cf202aa708c7350e921ea2393c7970e4d37b616482dc8d671acc6f682a68dcb0d8470886e49ce70b2416dc5ed05b539c62fd84cf0c5936a66d486229cdf15ac6e0417785960cf418540db81b605da3d0c7a30f42372233fc67f0f221972736c5e705920c2c37287a30f02184a735c4210191193606c864c9cd301840d281328d930b243644e678f1e1aca732c35d0555398e0e8854904251aae3bf86aa9cc31a8c32fc77f0cbd1b2616d8e0306151ad63d186e485531ad436482a88cd31e443344dc58bae188c6e287769cbf19643164e5d8bce385a72dcdb30e9538be2eb8e2f0e9539666f2852a9cab01f402d81d11caa090c3548e498f221ad23b9ce490d551c4e02d8e548d4f060c0b180ab011e19c43c786668c9b020402180928c871a9c35786430c9a196c38a87728ceb19d40554649815619c433a86430c92196c38987738ee601b272bc77f0e2539560e8820e9ca70694728c0610271393e034800302611b263c886c89c9b021c20d80c89c8f391c0554e4b8efe1a1a724c77f0ce9391e33b8de902611b3632686cc8ee7001c1e14177810205dc3b946858f1e1a12722c059006e390e0698e4180d2389e0558e270cb51a4e3b386929c6b38d43534e3f831604c271ec78f0d4d1a3e3c8868e8e231e3c3884e3b8f2219ca0acc08302b138e607b81328d131a243b386ac9c6f04c403486851c6b1e3c32d4e338d4238c63c8867e9c5f1e8c3bb4e2d8c9a1aba715c6af0156193433c415d81060572714c1d10419057607f815c8d8f0a9c05586c71c4f1e3c33847738092024a329c6530ee538962f8862b1b6a1842711c6590c5536e6041815c86ab17c46dc435386aa030c1a94e218b4a18e2371c3ad08ed195e32b86e29c07380c37241df83be07842f24e1f9c2a13d270ec6051c370c0430e4e19894a186a32ac6550f15385e32c8dc98be218b2327c64f0f2a3722703c7830da31e5c36847998f32372227cc62309f2381c3ca46598f4219643c9c7930c4538566fe87429c2737840174e118cb21bea707c4f71c1b1d1c32a870306c5382e2fe862c8e531bec36dc7a30db5194639486511c131e643114e078f2e1d0a702c7a11c071e8c3674de385ba1b4e3118de30da538060d98dff86c61bf46fec64f0f2a188a30ac5e70c291dee3bd85d69bf71e1c3944df98c0a18e26fbc73d0e921bb239bc7a30e6d37d63c386d29be70a441284df18bb2373e251861a96a71e843d1876c969f184427a87458f0a1e1c3a24b4d8bfa0cec17b4b4b83ae09a41284b49871a373a5a3cb47169215a42b78b4e96932d4c2b58b4c968f2d2c5a4856d168d37be15486a71bdb1e3c3634deb8852069c27346f18f1e1bc26f4c7670d11379e05d80c1005d14be2f4852f1bcb188c3a78de38f0e1e626f0c1d903b617926efc2eb02493776032861b0c0e0f226edc42d0191376620f8dd7833a139a0e4c0af017a07120e1c1c90162070a6eac4a70c41374e302861e9ba30ddc07382c29b9f021c21183f69b9707fc29d44e9810e0e1c6e544e589d203142724dcd833a140420f84ea9b97101420d83f68407188c1b087950f2e1bf20fcc20303f200ba6d4c7990ca21b4c3ca864f0f0636a26e4c5e70c45371e31187371b8b1e8c3c94dc383ba09426e0c5e70c2614ac3c1874d8f2e1d3212ec25d1b7f188c36087750f3536f62ac8da29b7710c421f80c89b73184c6dbc62b1b6b1e046d9c7a30f4136c608381569b5f127424d8b5a9b5b179c2fb86149b57114c22a802e9b5318542e782da9b4f0a8c2e24da585960cc41844da383ba0a3c10d44af899611342574da185460972308c5e70c21) (q (ReplayFast.packedGroup 6 0x14fc1e14fdd833e3f6e07f81349fb3068418b829106a13f5e18b8df29fab037404b4fd39bea1bfa7e8c33d1b5a36d43164fcf8a1214aa7e6c449093211a27e5c3010c4104b607c8154825304b400c81289f9317b43c94fc7866a188c377830c9f8b11443714fc388a211da7e0c4a31f513efe06f84449f7b1a740b54fbb8bd61dda7dcc65108d13ede328846c9f6b3d9c7ab4fb38bda1dda7d8c0df012d3ebe30d85d90a693eb61638fab8db20b6a7d4c45108f13e9e3d184009f4b193c3c18f86896f135425b4fa388921c9c2334fa188a211f27cfc33506193e7603c807d04bd3e6e15e85c89f330ecc23f4f97858e0cec17c4f95877214e27c9c6e91bea37b27c8c4c909853e2624d8f8908d13e3e28785809f1b133c7c5c74309e93e26396878b0c291cee03d807f1ea2112c39d8dfb08d13e1e2f886149f0b1e1423485cd0c2914462898511005d3e0e3d183fe9f0311442604f7f8bb613027bec59f0c6d3dee73c836284bf0a8c12f4f798d821baa7bbc11302d53dd624d8f589ee70fbc2604f71876611da7b7c44d09693db619783629ed71ad434b4f698496160a7b3c69d0c453d9628785349ec717b43c982c90d6a0c3a7b0c7950c213d7e164830e9ebb12742f38f5b8bde3d663ca86149eaf01ec03c8f55836605a27a9c41f088603227a8c44b09693d3e02d87151cae38b433a800b041d345e03f84130e9132de0268094996b32d40c58f4e996b32dc65a81931a2d32de0c8818d032a32da78ac0e91e293d3e0c7818d19a53d361c18f3a9e9706740748ea69e93059c0464f4784ee0d7c19f4f4580723d0e06a8ec69e8314542c04f3f84ee0d7c33c86f7067d3cf601c8f3b87863a847634f398086025279bc0ff02653cd60cf80ff02a936c625d8db09e670d7c798c18700d13cbe0c882f302613cb607c819702de0552795c15502b2041c26042a984aa073c15440db84de036a767c51d1d9d3ca625584e68aab107c276454f8a9e15542f2439185160b0a1c7c391071e1792740c54300de38d671a820e8d130bcc74086890419169e2d386369e4f066c1a84f258a02071a791ce83011d3c8639483609e3f16c431b4f1d8a1e14ca78dc59f0b093ac60308eb09e3314242964f1784fe19d278ac50103893c4e0d483509e23196c0374f0f860e063409f4f0d8cbe01ba785c28b03523aa2784c1a91bb53c1e28a85869e0b16840644f038df21ac2743c1a500c23a1a775c42d1dd53c0621483c89dff09d42a085bd0b2d376e14c8dda9dfb143c2c34efb8d0219aa77cc5150ac53bae31a8eea98bf1a340a0466f84b219ba62ccc590a86317a77bc2db0da21bf41b04ef59bd2004a779c4c709dd3bc63a48edc9ddf0b2c1858eed8d6a1e4a6f7c2750a8216f46f7820e9dd70a642dc4ee980520812773c46502313b960d484e69dc71b4c16d4ee18b0e143c28e82049dbf0e141e44edd8cb601c276dc53d07913ae66f082049d5b10741e44e9f8a12370274bc2991d2b10ac06442a984e60aa41214e858c6a0a641ac4e6d860a0d741a84e6381be102404b4e558cbe01c2727c2f71c8b37f436e466f807a073c046866f04850e2e03e8255039e1aca1c4c38b0712179271bc6db0d9d38ae32f8ec693e71d1c27a47a38e461df2359c2730d651e7e02d8e2a8ee7016c3b9479d8bee39b2353c0cf0d4d1e6e03f8e968f2f09d474a464380ba190a3c8c1851c891e3e13b8e368f0f01fc74f477f80ba398a08bc0f1022d1dee03c8e848eeb061475c476b80ca3ab23b4c1851c9d024603c80908ecf09ec72a406f80ae01ba296c5e90a5904fe03d813e841b016c106424380fa090a0a0c07b0281051603d8144878701741e1408d80f202321f4c07f07d1050e03d81428427016c109421180b60842098c05902610f9e03f83e6811f01e404742df8bda0b7a16ec5ed05b90b862f682e088db17ac236446b8bd611aa234c5eb08d1091603e824487d701fc1f546138bce184a30bc5e70c2d119e2f584668a5317a4294452b8bd214aa3b1c7870ef51d5e3c387568e671e1c39946df8f0e1b7a3a7c7870e9d1c7e3cb871e8d7b1e5c35e46478efe191a3adc77f0eb51a063bf86808e931e3c4f946418f1e190238bc78f0ec51c1e3c787168e0b1c1c38246ef8e0e1bba36cc7070db11b1638386c48d3b1c1c34e47478e921d1a39ec7490e791cd63a487348e5b1d2439647238e921c8a34dc7490d351d663ba87588e431dd439047518eea1d42325c7a30c951be637c876a8ec31be43b0470f8df21c3a3a0c7410ed11d7e3a0875e8d4b1d9c352470b8f221c2a311c79f0c451df63ce86228eef1e6c31145d78efa175a325c7770bad004e32580128c8f191c00946418c82004a034c0d300ae01a276cc307031a09f419f4e2980b638a271fc0f300b238fa768c1831da137b62f68dec9daf181c70c4df3810a37ca5a5c08516950fde04383f68137020404d40978102025a6dec0631b79086e031821a84a302141284dc3810a370a04ac0810129024e04080928133020404c413580c204d26d8c0831b61055e041815682ab020c0aa415b8106056a76ac6070c35368e0318da29d0f0a6473546b38d66090a034ce8700d13b4e0cc8e3980c238e2768c07b01e2058409f4ecf8a3600ba766c0f7026f018409b4ecb84c21b54360c7750d8104ce03081329d9309dc06b835f054d) (ReplayFast.packedGroup 6 0x22862d2889d8c1218da44dcead07bd225e25286e2912717342e78eec911f066c7f345d18be21842231c5d108c614b2445c3ef081521ce286853290d7022c432c7770e42100a3d1c7a307f921861d383b7005d217600c8eb690b70cec1b14847810e021478348358bda3e123b8c74f0ee120867d587548fb30e6423d47bf810e021477e47b18c1216ac31c43e59c6a3b1a086c10d0f9d05a640b861c821b1f240b4810d0f7e0c9c3dc8c0d07ca04f40418081182a022c21a87d887cb30341f28327102e187c25187b0902f021c04285d90b0d1ec60118017024e1f9481180b9016e021c0418c73098a0d6c27f8bac821b05a419387c9021a303441a8821086a021c04080850106223c0458efd0f62211c45047b19162223c05c80b70102009c00b8c6718e6225c1df835b11720e6c19e8c4c82d304340b48c0d0f62205c63388a1106a216c193882090b7223c04080830116211e09e8c14902f021c04083ad08151ec608681690f920b2c44b85eb0f62021c04285870a0e14546e28601116920463048e20901f0cbc31c47b1810e020c223844b098e2282187c5090bd237120b4cc0d061e13243ba873502d11dd6043808309890c3e60687c9061e1cd6302861c861f303405d80b9016e0d6c276830e87cb02e4012821b0783181c30e430f9aee0cf4405416982d2227426788a282d3132c26a88aa8223385427b410d981a408c04380830bce1efc73f8327061e2044432880f10ba04344308c73098a131c43984c9088e176c2ef85f5093632bc3c98dfd0e6a36cc3c184910c5218441e0853f0b161574435410d90ba1ec42f3808100ee0214041813d0c461e4c34e87371ea210d442d808b07ca3044604816b02d208fc088810d1dea1dd2407cc6710c204f40438081002e02140418d03182a096467b83231dc10c3e3df9023181a0c9c40b880f0596179c0408083108e04f4311830f182a32cc377825704b20c2c6888cf705e6087467e484798fa205a40ec56f1ced203e191880f059617dc2f386231bfa1b643c18e7305ba40dc30a81e90216207424b84790bbe14d240bc7bf1cfe179c0438085102e3bf445286230db240dc1918846902f1efc6068327102e021c0408083193a10d4445808b182a04f44498c73098a409c44d50399b6618aa40bcc9d102d40ce1cd85288baf175c39684669cff39fc819503783de39ca819c3270f7140762f38f589cff179c80e903310ba1e4c633873710c204f473f50359bfa1e0c24e8daca06717dc2f38dfd0f06127430a501d893e3dd62f38cfb9bfa1e0c674c5f50c2933962ce85c899c71854658d0170f0532be2f3877c98ef31fc63b816317ed303660683250f7d32762fb85e71ee9326616e8c218db21e3430a4bad984240741838bac991f128423b46d58a561d4436a4c75858e0b72606c7cf064e3032637c65b1d8d318e3a086789877179c3114c0d85fa094c8118087002e02140128c0d06f20dbc3dc8c3b18de008c00b8125010204f41838c8f17f2095c64e4c3b86de0de43e48023002e04940408085010631d409e8c3b191e2fcc12d8c62991f40c463ecc670fc9318e6318c9919120bcc10f8c8e98eb30446588d011a0a0bcc12d8cfb043e33ca637cc7d195e3392606c2fd060220142f38087010a30344078efd103a07bc7c24c0d8046005c17e812504a6021c0408085004a020c6108ce318de31d43e18efd040a1fcc0f78c0c99c70bf40118017024a3084040830706d2320263ac25704b2059c674822919c531be040808317d6095c12c8c75045231ba7decfbd0c452eb60408083175a407261dc081010a30ec0b28c949f0b1b4c7394c7d8102020c12c8255182531ce043808309b21312610c08518e630840b1816518f930866398081010a2fcc0b08c2098e3179c24f877d1c121cb47c24c6b889611a2633c087010631c2631cc6718c60dbc63550318f721f0c08987de98c7318c5f4816318c9319e633830718c53bb623482dd19eb1b643974ce5810202140418c0d19e6095c67a4caf9dfa0812638c451098d2eb65d682f318c632bc0b38c08975b02040418ce518e2059c607430f810a020c1878bad1dd940be3bb87510a5131ce040808501063044673816718e53d362078f4ca05b1ddc32985c2a057021c0428f1aa03b02040418c179902305a676c5f72055320680e8c8102ca309260bcc1719d9371e6e384b098f31b6463c502b85f2185432b878c9d070b246f1409180663b1c7418090a05317dc16582dd1c6e0be2813c4c9067a3972812c3311bfd408e01180b70269195632a8468a0431944233501f8bce3d8263cc78d0c25305e63c8167182d40760b0816317f1406e0b28c26a033013404b50178bda37f280ac1e303ca1792809c07d04e619e2808cfb1201f0cb404a500d89da02c4222500b81d61112804c07f08221d22803c281032a19d2802c0dd04ce025a801c1a1062e0552800c5f90c553ffe0738ffd833603227fdc19d0191099614382651ff3075c128437183360a2c1b883508f431e843c04ff79b4608d27fac5e71fe71e546d64ff18546080a7f7c6530f110bee7bd8dac85eb0bd42e782fa9fdb013c0954feb8ab2086a079c18b01e604fa7f4c28b06a13b9e0208ee69fcf021414880c88cff119433f8ec69fcb03bc0798bea8cff19fc08c4fe380a600ba7f0c273039e09541214fdf882e))) (q (q (ReplayFast.packedGroup 6 0x43e616382da98c70e4c63150f7893611a2200c08b080143d630e82230b9143ce7d68622a1e3176c2615071811641c27d3c08b1f4d43be0258094a1cf0b1c87350ed867637fa875c77d0da60b7439690e98baa11aa873c1e905b5439622c81530985438e2b58612a107420c235465188921942870c5ed1f7311247dc4ac5973a0cec56248938bda224a86fc5ed0226224e4498f58a1bb0e6c2334b19895e2c6286dc4cf1cb92efe1638bbe9ed73ddc7b5906aa1b337b416e82c714f5435e0d98968a1ab021c6d5847708f20e1c08d802ea1a717ec26a8e5ea1a303141ac4eb5810e11dc23c83871d69433e2f88ce2a19b03e40924f2d9e5a1412865c33105f5432619d82fa909f179c2f6884ea18f06841ab4f8b8e723e2a862c10b1bd9430e21c80c89d133a2430a50c18bfa0cec31550b98bee184a741c5ed1d051d4e39687528acf18242b34395872a42e2851c1e5214542fe702862aa17b0ebc43950bb873214ca712c58d0ada389285cc3870a653c1e6fe8e090f0637d47838612a16f142482550b5836605b2859cf6702d942c62848569205d1946328846aa15f17e42c68628a15b06cc27c50ab82262352854c11311850d9e63a8fd306cd429e6d99072a14b06cc0884f8986ce39e43094f5f88923e22701cf5f1c0639ca67dc49d19f51e863d086149f13044c7c44c71822631c2851c1d70a69428624d8cfa9f1317d47c4509f8226159277dcefb1b59427639786d918e9426e2f385eb149540062c69000a133065c06450979bfa1e0c73a50958b161722849c113119542462f58113211f1b4c170508d83f614ea811c1fb0a6911b6811846ca117044c0d98c84a1130f442b050878c0a18ea0e2c19703894216373862aa107175416e50818bd6044c7de507f8be217dc51245d18ba236b4512507d893e240a83dc1b31c292f262b48bc8807b01e401e4fd18bfa3f42359c07d0d6522c62b588b0a00f016c803507981a606da806c41f20191a2614086889bb702046ed4caf831e32ba7ffc28b1ffd3d2601d8f48896f113425b478f81ae1e3a83bc40f0f0d1dfe13f877e86ab179c1aa44eb834613aa823c1a3208d41d62b48fce9fd70a5c7f550738676382a742c1a91d09404606f90109e2b067478a44bb834612ea6d8c1a31b61370e1478dc2a0e336fc130506f8a92190a836c14b098941ae03d807d1ebd41a621682930191419e0f483990a0e14da7cecfb30d823e72832c1ef04c1418e2fa901ea0c3052c829505f8c3a186c2af855d079a087c29b505d8d8a416e2f68622a0b3181c70d501b8bb6186a678c0df0131330e12a8ec88c87330c321421383a2084a579c56f0ada2bca60dcc1b203633c282bc97512920e6c4ab50558a1a15723bdc0330ef512ee08384ba9bb7017c06c8dda9e73036479c505388a2130a096c1a30259414628c802e89d7109425e84eaa09f146c1f68580a09b075410d48b18be61424458504b858e3712458c8b10c25340e2a48d029c2b385427d4f2989fa3ca2824c59d0ac1411e25e81569837059c0b08c1aa08b1864400504386ce13ec3a38702a0830a8c1b34069830a01a281fc5db08f1332e01d80cf199540f62ef847ca0770bcc3b450378b1a0cec80050238e5e1b641704e078c26381c16e4f3d83a21e7a389c27b0e253cee2fb8c7918e930866108dec9e0f173c16e4efb8f061b4463a4ef7803e0054191832702493bb628685348d4f01ec3534eb78e321aa26aec2810d5d15963698c748ac315942ec85609997059c6654d5b8be218a2670c3ef0b0133660e68e209797182475b4bc18be23d621f3c38307cd2efe3c18bbb8da20b6a5dccbb917822edc0b18bbe97732ee45dd816517952ee60b381611771332e0478efb0231330e00880051e750e7e1cf8cbb8e161972233c44908cd2f961638ef697c70df479e4bc990423f3a30ccbc917c6186430d4be3818202f47764bc999960c0430c8063179235740308cdd017e02f43e282f317c6364a5e4c61917ca356c5e48061017a02bc0e38cbb01a61f9c24c87db00c2019466c80631986183406080af00be01c41ef8ce10cc60eb42a1875f088a16ec2ba4d5b8602332a5f2cccb0602122430c8065017a018c6ad80bf0f8a0bcc6c68be391460d625e4c06500c2017c5f28bc909122f8a665c6191e0e01840328d831afa12246654f07818202f430f8eed8c0a13b23d4c7a90c5918667838497018202f43f388070c321f1481184ed206e0cbc77650379aee0cf4813c31b0f95408e3e287e71e0e201c24b87d106763bb670587a993e61ea230ccf07100e18647764fab8676382c7c2c3611e8f1c143d54eed80c6017c17f8e1b0f821f443e282c7067617f431687a50f561b4438282db1dda0d82783c4970e6a0bfc3f387c11deb17b470f4eed83d20a6c11a4ee185e634a275bc06500c616942b24e938a1a158a73fc57d0afe157271ac1871e8d388613a879e8c87190c1074db9893a2702688c1cd1a070a0c10745898a2a162267bc5ad0a2a1572659c38707ed00f601e827f039e096432386b7048512ee25d8db8995f12b40a24c7d832a0a147494c63872a1792626c4bd1691084e13d8212981b040c09a453998c6165a1dec3bd009e14e2455c8ab0dd9302647e88cd0226254a5d6c7b50fb6044c3e048b9922a15ac48948b18f061d3429448ab8e7a12c2451c6050c35) (ReplayFast.packedGroup 6 0x488e28a8f68a42f007c00a84a50255411690b86189b07201c3f384cf208935f66c184891af935ee03280611af6123c6645219a2d21f9a7aec7e71eba4862910c11318e91f8626587e0a43f0b241855219a432200290ece611d8d486e09d8176a4331f9c30c8605242f133c4035215876614ca909c4971ee91d163ed849f0e8948460898de29fdf3fbc3094ef98c0e3be2907c2cb06620bda906c59f1f1d482e7d18782a413019403185609bb706a46ed4f49819e3d22825c5ed2095391e02c8e469e7f061c79f505f8c0e417a903c6ad0cc23b1c002820e9f6f17ac7db52058c0a18dc14c9086a40707ec7765201894214128ffc6090b6e18e28fec5a5102147ee299913b10c147e62c585bea3ef03a473551f5837a47ca7bdcf7b0c2547ce1a58349019147c62668e0aa3df0204043840aa3db0fbc26351eb8bb6177408440d981b2025a8f4c68f0cb9479e2ab85e4a3cb0cd410151db866a241a1abc1a906ad42fe072823896032c045994d61866a42fc7394d3784aa0d8269ac59d0b05310e04391da985330a46b08c4904b234da614cc2904aa096c6214c299852095c69a49d786760cd44eb51e3866228928f0c149236d477e143828d0b0535ae13285829a730a1c1284c4b9ad6312c12d8d38a3bb014c29951db870e00ba8c7c50f0b06161c2d0839507ed0e4e1c983f6a13713542678b749ae302c48c74be78bda426a3b4cd2f17ce35c466f87691abd3e5e2fe8f9696032c041988ad2a3b30cd41b151d78a1e3e3c2c381d723a14756226844916a938de87c8e371f2d2a460a384c295032a0454851d3816602c41ab51d18b0e168c1284e63859e0b44017404d809a398a6dbc5f11b6d2b8614b821a95232b8419e8a90a39f052426351cd866a18b4373830ca36746cc49f51cb9b5600bc08d8478a10b0cd4842830ca393127c53a51c7866224ba8e2c4cf09aa25728e1c4cb12cd470630585e495af2b5c19e8a8495030cec19a8a80a37f051c26351bd8dbe1e9a07dc0fb01fa17928ddc50f204546e619a9000a36f116426151b59cce1a7a8d9c49b12651b560f786d4a36315bc19d8354a35f126c47051ad9b664302534c56b0ade29a28d5c5db08ed46a6085908ea03f02cc05883588cab382480f874f0ca9469e19d8360a34b1e9c86044938bf6124c31451a38c0e440a8c7c0b509dd196619d8659200145d619d8ff08b530d342d486389783179c5e08978a28f179c5e08a669dc70b1c7719146a2d3179c67d48a1893a2282828c10b22a53b8e24b918f08f138462f48ee28b9f173c29545178a2e414228cc51922d1175624d89508927384424944b18baa12c23d0c5f10f41458e1639162a24f07cc0fe802ea0732b4481a8a109fe71cb43c58ce89eb30b1c2fe87629143179c7f99127143d20762fb85e9103916962d288a11e16172232ac5cb0a55185e32a86168edb17d43aac5e91eb11d3681c876c8b831d543a687050ede0d848ba85c0a34317a47f8519f894a228a8c4d0872312139a8cec4c91cbd466e0278ee8a1bb126486e5199865e3fc28cbd0170df941066fe86fd208114b61cc852ca32b41cc70290f8a32746343d251918bd2397a8b1c1ef22c5463e0858de2a31b17a46fe518b9bfa044437e8f6c8e030a8c6d3870106c146266fc842d210d461e21284e6a18710bc8614e9580ca3a52771c1ef1dc53db62648f6d210d461617f8734a3070e3c1e4517fa2fe186a8c0c049025545fe1eb8532a2af455c2634db79b6e1852380c6530e01417e286905ea2fb179c850517b820604da8bcc6090c7145de0628444a2eb162c1978df8a2e737f47c650978bce425a8b8c1e9223d45be15185c088b700b422d429d85420a74055516d83d23b8a8b5c4c909e945a610b8562a2cf126c8a346938e421caa009c69300254596100853aa2c73b2c16d51618bee17cc553515f858e17dc17b514f8a92388222dc02908b6453a8aec499093a25628adc11b08f9456621284272211455e21284eca2ab127447d5153858e378a169c2d305aa00ba719c2a306c1046608c8e33036d45461a3863aa29f0b4c28985e49f17132c7c584aea29b133c2fd914b8cb218a2237c5db08de186a7c2cf850c554526860833b1f09451e2fb8ce29f07022c7c150af8a1a14da6e0c4cf215d2eee3c985f90b1a36cc88e48219b821e0c2e98bba8b9f173c41051458092024a8a1c4cd1cbd13de0d984f69ecf17b47b35141877214ca89fc2af0461378e2f68de2a06b07bc88f4a618bce298481a8a24a27b125c80e4f8983663e223a2c7450c293d560458f54a277144c0fa85348dab1b541705139892e31d489bc10b1f5144d622880532267013c23e51318676080a897cdf521f12d6624e8b58a25b0cec5f251078be6441a38ac7410e29449636c9124a2570e6c888512988964442893c5f519c544962e782daa24717742f0855ca243123c601511f858e17b4771475f8ebe1c52875c5eb21d5194608985eb0ca144762678628a23705441a78ebb098539be28485f31cdd446616386010c95445e2fe833b222b133c72f511383d214d284ed09d1f993ee62f58fb8a22317ac810510f83de2efe5df8daca21b07bc8484ea5857e3a92885c1b311f544263028636a20f15ac73b51058c0a440e253861aa1c717cc87151018096026a87fc49f19c53abe1638eaea1fb162c86050fb83de)) (q (ReplayFast.packedGroup 6 0x4ac1a88c6701761f5440587cf0f861f943e48ded09aa429c36740bb914602ec84347dfa4da1f7c40b861a8fbf02dc05684a7038d1cbe93680b7015a06fc00b8023024a1cbc81884a50fbd1cbe00b8023024a1cbc3efc8a3017202dc04080830f72202c7e587c906b21f5419d8c168e5f1f0c25284a70fbe1fac7e6872f0db231d43e440bb817602dc63384a309cd043605c80b7021a0d420b4c2ff02d149ce3b086b0a4e32fbc2938bfaa4df021c042858682c7058c0db526d86360c9408650a18c121454850503d805a00ac16b4f95877240f47ca522b898e48ac2604de59bca41d2935c8ef121a044c45f526994d2298c2b68a649d4312f46eb4c798bee31e487c4e2f8e3e25aa294ce2f0a511026750806e81bf037c2048cb69ef717dc7bd526792e649962b68974a4c7240c0f78976a4c3127c4b5525f8ad625ea5b3cb6116d615a45b3525d8ad225da92dc56d0ade2d728e2cb5f0ad62d928e1d1c5238625c292cc5fd067a388a926c5150b0542e62cf8d5b0b9140b628a85ab0b051c7e38f8969205a25b492690b912dd49462f48e76a49b416430485150b56494492685830c7208641888f12a4af416430485150b564944926863904323c4a92ac4b909cd459e2d5851522cd42e62b785e9217147f614d8232a2cf18242af5129898e04b4260480f86c2162c40750af83de173a850c5ab0ab9417e024809aa05b1f9c3f591fc8e3f42f438f90a111f51c7e28687e70fd61c7c4b78911205a459c4a8502d876614dc0f481f504022efc6d5849708ed1c7e38f87e70fd647f44b6905f1dae162c4a885eb20591c7e4a287e70fd647f44b6850d24aa24dc3048e1b204625bc47291290646257447d89110bee0b1c38f87830c2a125c24d895107663f0a38fc6d10e3e0b6c0f4825b215e0e6420150b98f2a42e2894c50d21761f9c3f591fd12da143492a89370c12386c4b791290a660ecc4a85129893644a285cd0b912214956151902311c9494e1dc8476a4a316ac884524f860608ca926c6090b56157a6a0c27f04f609cc6a04e919d223a3a4e2c56f1389356e8848f0b1bf12d3e2668d5a823317d42658b4e81df03bc0c2811881b3010c06c524b80963ec2924c05108ed490619e82cb061134d62f585ed11ed33ae28a8d34982b49046758c14a48f03e407e84c2a48b16747a05243810a0a4c8fb524182ce30526b9cd730a86350a91fcd271309343603e807b1a1948f65968add067a2a32837c41720dd0e7e01c837f07f60e7c91dc0cd1d8d1b966d283310dc93fbe8f9863a9e8f3d1c42d4c7b81d21412611cc0118f6058c6424c159846058460a4ceb82ca33aa2e2cfef0b8948e60148124811b00cc04652378a1e477c7545015a02a094291ac1a1062e3caa0abc4ab02ad48ce80a8df29d233a4415352318706103c1e1522f811623aa916c2cb061548ae0d18154a453069c7284c1180fa01ec608438b97ea2fbc1c58bf28d0f2fe45f48beb17e21a1c5f95227805a00ac16b8388a44b07942c252179a8e0bcc6b9520b91f6133c4825209970e2d7424f8b94a3d3108c1c683c89e9f150468886b10ec215c2006cf4f07860034008879ea0b71b6482d51af928225c40d988d48e2b1c542cb444f889e191a410c4d90985173e41085cb0b9d20864108612a3170a5c8264ff39fe6119a8a8c053040942860ff8eec8cab15bc2f48654a0f310941fb502782423ea27dfc8e5093e2382798d1af11d51dc62df87710a513bde577833d1571396e8c687829c6f14542af4d7d9b5611da6bdc3f50981349e8008e5b20e933b60298c4299bb101c7df4cd79146125c8c5469389320ff434984669993126c9058f86998b17f471b4cc1895a33f2632c5490a8235fa610c03501e20584069814123d23b1a5e3c0e500be06a475347e1871a160c28a83c88f67021414780c883cb09440f285808f5b13cc0c490788e8b03fc823467f806a19fa325c0df0836101c04a801d07ed13462d592088703143c2c141d38b3e172202ac59f0b05004e6c1801311461f9c0e980131b063d7402a880119d21e2c3a383810fc230848b5915087031f9c0e98013018202f40578065038e0c0c3e88d271af635f40d984e70f6a0c8461041d3893a200202acd830f8a01840098cc90606018c660805f178e019466b87c1058e3d743f38cdf00aa18ec66e832f06da13446628ced0f661e5a02ac05f00261f140308cc906060d745e387c1058e180c3f380c1017a007c00a84c909ce0154095880118da33b43ed8745022a044c79840559dee3ea2009c7c51b06409c7ae8619099218ec19787e70996134424b860300aa1f043d685ed058e485c25287db089231948a887cb2142057c641810f022a004c16d91111b8a0e640f485070a4a14dc3f7401388920b1c2f686030d9e1b5c36d86b50c961cb417b921f08ce074c0a083810025320e6418deca1431f6c3e08bad2139320e67a8fcc98cb1f9c05f80bd015e019403081c70fa20d4419087b5175a06cc641848f18c9409e24b87c50f82200467487830da2409c18190f903d2018c02f8236a04f125c40087c109521f1430187e12142409a3f0c7e719d21e2c3a387e109e9428624b90a0a04f1f049129026a1430ecc3f7910f064a1eea610c7c110021f2c2f6849d0bea30840858fa921421f6a912c4970c1a3084254921982163e826c1d2191b05) (ReplayFast.packedGroup 6 0x39aa153c0d31d8d060613f8242801b00345fa84d325062eda006cc0509a62edc7a78bed054e2fc40c0827501ae0f741e98c0117fa150c00684151806069c2448be889a730141538bf109a6034c5f68199032e066c5f48beb17f20bcc95286891bd20014330806e89a7134c1538bf1030231bc5fe8543001a0a049558bf898df31bc5ff807f054e2fc474b8c0309a60f4460080710cbe401c5fc81a5090e2fa2637c2a717e2134c0c083cb17f600e47f28c0718de09ec2be8bf298df0a9c5f8805b0302390403d8beb033e06846374fe5850643da71dc5150afa157a269ce3b180e028474b8c03082a2ff42698edc9d2f0a9c5f88181034e06a45f48d5d17f138ee05080a9054e2fc40c084191806069c0d48c6f8d5e2fe2269ce3d01520a9c5f884d30a7a1c4c1088bf318de2fa41798bf90352300c2438e9698df069c60184110d0b15f45ff44d381420a9c5f881810d0a2fe42698c03034e35745f446858352300c269c41123d22ffa153d2a7054e0cde06b80d517da3d3c5db42a7a52e06045fb8227043e2edc6028bef00ae4aa471d866318061b342698bf904ee40245ff82a717d206645f6835f19860aac5f9857d180d0a9e5fb822709a62fe413b8bb72552198c3668c051c76300c32f8057043e2fbc94b868d0d0a31bc9518c0717da0cdc153848f04aa2ff46de8bf289a706949558be917fa31bc60392871fd50cde0c08199032e066c9528be917d63f945fc8337066201ec0a284d30ce94aae0d281a922422fa294bc65b25524a5a155c27905554aa695380d500e14a960cc8197254a2fa271dc1a9033a4a8c5f64c6f9c76066c6378beca52f49c45db4e3ba4e238ec03d8beb032e4a5c5f64e3b976e2fe4142929717da065c0ce8beb18061064954803717de087471d80d517e94aa60ce8c0308320a1402c81811c820354953d27d17e94a5e9518c0498df49c40d48c03083206845f58181176e034c94b8c6ea54749f495152a59c7e2faa951d2a3180e3d365fa8e91976e2fe41af827701a649ec5f780371d2209545f98dbd1b462ff429e857d1e9a2ffa951cbb701a62fe493e8bf50b7a1e3c365927b0cbe4a867478beea4fb088c5fb42ab8b7a0aaa71dc07b030249f471d4c6f891e31bc5fe5297850a2fe40d281a917d2300c247848717fa3a5e1e88c0098df01ec71d8487007230041e68bfa8df31d240028c6e8d63019405d80c91fce09c414a828b17e62fc45fa81d11d2e083c35886f91dfd4a1e0ee8bf303aa2fbc01280212542156494b928717f94a860169299253f2ff494ec48f0912300c6008fe383523f8a94dc559253310ac1e44e6984e2018c05d92990a7a368c10d8bf3005209cc5fa8e6917d2123c0758f0918054a6604f8f4d24fb00dc947475f97f60df43af4f4f9e9e49c61138bf69e9f3d3c1ee8c009e9f30141e98bfd1e9e02ec070805f24e2030c244927ca4e310847a58eb117d2121c6014f4f87b230145f88c0724e249fc7a75271980a16f49424f4f97de49c47a74e978176150c2a08bfd1d2e301a710c07d03a2388294bd29701ca2eda94bc0cb006e3b1c32d8e6701d63f845fa4e6d89e206e21b6c36d1d09090613982551d2239b4120529581964a4e072929180e22eda779c1a90c6a15f4779528f97ee087c5f7528da4fe2fba071c05f01c60322945c18704ee1d2274ec27504f62fd474e8bf29fc7108431a84fd09d90e261c48fe29fb706040c2818317d23f6c5f543c387864a262a18c04a47b064c0c7923d17d14a1e784912086f30de45fb528597ea4a0e1178bf6a503150c107475f8a7e49c47ef875f0ae13cf603e8f3c9ccb2fcc7ec8bea9c2f3c245e3c0bb180915d619785bd0a8202ec13a8eff0b2a10643128c03035215d400281d117e60a445e38bb71d8e198c3668e6506b115d62de854104ea2e9c10786b10ec2385c2ba50f78a820f9487b527f845a2fda93ece5117d10f96000800b07c91abe3578be89e073c0c107527b843e2fda93cc1811ca148f67ee8bea98ef02ec2de8bf505161daa60acf93243d0afe15f80e504752c2646388cb093e234a57ccb1b093e2c2256dcc1518ed2a2e91e8afd06622b3253ecac716520cc457c49eb93d62a2c19e8ada93d70cec19a8a7a93d348f419d833514f9275e4f489d713ce0cc44f551c79602471c4a050aba09a08ea580d0ab12352a065408b00a3932a0493c833521720cec8e4527995ae127c56cca89067a2b6293bc0d3036949d67df88ea917322e448c4ee19dc2256a8f7c8e11176044c46b41e1805a078429a83bea3b70df47ef45a789ba169a048c0cd012143de1418670a1d3181c71bc59d1c6d42ae8ed89089dc342ac4824cbd997a3b8469050b9866a0cec53c41c789fa03a41ba819d038d2c3e082815495d32ab45748331161d429e8ef90318b4617227ccc323064e04a230cc8a32056167c85c9109099213f430c4c23822643a46f14c1b8e0a39ea3ffc5e702211fe622490f68fe7306c61140bb8ffe02ec04287bf0fe633ac2b587f89e8f0ee48f74df789423e62645c5f11c45205e25084788fff02ec3df87f30ade1ffa3efcf4720e5096612c8257191512d615a85c882d337dc25a40bb817605a440247d585fe0f022c4c087010a1622397c0330aee48ec3b086648807022c20140bb900a49b405c80b70102008c00b80830e5e1f7c0bf83210216)))) (q (q (q (ReplayFast.packedGroup 6 0x1c00f8023001a05143398679067e1c6437b848f09122fcc6018c010f0e03242be8bff07060fac2558d7109ce189427f834306be2fb20a2c55b17d2007c011800d081a032407280e9176e40ec5f640ed866e083460380ab17e2156c5f4818b000a2ff400380ed001a031c14c829317f22fcc1798307200e0cfc0a284150956300c2d984ee841b02ac5f8855b17d2062c0028bfd000e152420b820d0aa62fd419b842b05e60f0c5fc4553841a031c0028bfd01562fc42ad8be9031603b4006828705162fcc5fc830705e6123c244877f18063004354868f1e520512106c20d000a2ff420b80ab17e2156c5f4818b00f6016400386791c5a154c5fa8fe51a061be45db45538ab62fa40558bf117ee00145fe84170316001c03d80590cf238b42a482291a222fba215c00517fa105c2ad8be90316001c03d80ab17e215243b9420d800a2ff42ad8be9003e008c00680cb0192107c89040ab805202ac106833717ea0d6e144821a841b02ac106855b17d2062c03d800517fa001c1ad8c0717ee089c2a9435b815600a4570420d800a2ff4014841715c2301a055c13b0ab60014055813b041a0a541ad855b17d2062c03d800517fa0164003801f0046003421080c92526196c3a48415195e18d4601435b800a156c72b80aa867f00145fe855b17d201ec0c580ed000e1224600848f1806016433c86f70ce61a3c78783071db2057c79f835d1d862fb2106c13b000a156c00f8023001a02ac14b820d081a032407480eb01ca3d345f6420d8ab6001409d80ab052e395c29e855b17d2062c03d800517fa001c5fb82270c922eda055d1eb224615742ef8108800b156c5f48059000e0014106853d01560cfc5f88559180e30141ad8beb00f6062c21586790d9a1d043388bf924fa2fd42de82ab0676166a338c55b17d20164055820d067e2fc41ad8beb0316001c03d842b0cf21d046028559180e14f40068c770b2d10ae106833f17e2086400f8023001a032c755435b820a041c1ad433f867e2edc106853d000a156c5f482f308562fe45fb809d030a062c5f68beb06de3f642a7cbf30e2638f476e442b8046156c5f4800505e62fe4003820d0a7a02ac1e1800d08561dac5fa442b867e2edc055820d0a7a001c19b83e50ce10f0e145829117ea2fcc19b8f3c867f00142ad8be9067e003410680ab0ab62fa47a78bed030a0f0c29e828b04320a445fa8bf117e60cdc710433f97f20bcc122d27117e102ae05583d3176d02ae05580a100e102ae206855b17d20834002800d07a2300460284871806038c5fa80ab087e139c2768fa91146457438f40ab8cc61b3432d8e3d014210341068005003e008c00680c9048a2fc42ac82950f66301c5fc8bf305560cc40554245841a14f4002855b17d2007c00682f30e262fe47f38bf281c7156c5f4801f00460034071420d80563ab2071cf0b01d62fe474c82f317e1001620e833f1bd219841e98bb7000a2fc40718bf5066e01c2071c00d01c60a243448244800b0f4c5db833f1bd219843458e2d000e08340028bf50142038a002c007000a3b1a106cf43000b0014106433f8ab62fa4015800d067e2fe421580a7030a062c5f68beb020a041c1e4854f01d2154674e8c068857156c5f480ed02610cfe2ad8be901da064409840e38ab62fa407680e3051a0a241458287180e2fc45fc8bf3180a15041098e2d0d163cba071c55b17d2001c076801f0046003406480e30196039c5db8bed030a04c47238de90002198476340ab867e2fd40558345a4fa2fc2122c551180d02ae2ad8be9032201f402c800705e609142068429085602ac6018c070dea31f219fc55b17d2064403e8059000e00ac3438beb21ee2ffc3f08bf105e6404c76d86f30cea0cfc1a28e3508220d743128bed18063c540a48dcca0271034214842b2026300c60386f718f943de3438beb020e0414015842321ee2fc41ad83c8a1ef108c122c55b17d2001c01581d105e63b6c35b82449db71aac76d82128d0f156c197823d02761a1c3f0c07d047a1f842ad8be90322016400386750cbe2fdc113821f25422eda3f0c02b081a1f842ac83c88fc3103460384130fc22ffa803c6910d5607447f5c2f304193f9619b854919b24a32779cfe518093a763588c048f0f1034215842d084e2ff46018bff095a1e1a72bc01f004600340658e6a8d2b1504602455b801a39422a9cbb70c9214fc602435b8aa6156c2f24007805209c4003835b180e086c34a8be90202040c15b469584e20d6c6038029000e086c2d685ab0d2a2ff4657c00d091e300c24484ed09fa300234ac0070aa20d6c603455180564a6a1adc35b000d0f0e00f802301ca3aaa1adc279254d0ade2a891e6800f2fc413d8bf305022fe415b831706b60a0c603800d000e300c31a8ef308b213ba003cbf104f62fcc1418c070afa2ffc1408bf9056e0c5c5f5830504ea2fd4006802304e20d6c0718bb7003e3ffc5f680a901da12b465786910d2a197c38e83eb000e0a9a15bcbf104ea2fd4006802304e20d6c1408bf9003e032413d8bf3005237cc15b835086b72fc41408bf904e2003474e835b0506301c2138bff08562ff41c1842d180609ec5f9828117f202a40768305062e2fac65786911cae0f0a74ec2830b62301a74bc283180e00342108e9c98df18dc2ec85808d13105c2098bfd17fe021c3b544d3851a) (ReplayFast.packedGroup 6 0x4c45db833700ae08346038549082e1fdc036420d8006019c5f8827502622edc19b8c050a861e6c5ff857d0a9d07369448642828b196c7338fe080cf019c1478bf3052e301c0018337180a16f493d82a917dd019e031800d1c9a2ffc0a2806717f90516031800d083a0512033c063001a019c601841f028b2f1c064410787f20fa2033c063180a000c0988bb7001a02ec0648421180e14fc13c923d0f35000e5fa8c05068a000c05d800d0a82150c6038bfd051a3a52001c131176e000c030806300ca2fa40338bf117fa051443482f317f22fdc1148bef006e3b1c32d8107039a301a0a2cbf70006051403280630ac22ff40308be9039b0db4890414582622edc0318bf100c2019c5fc82810155000e1a281cd180e02ec098800d041a3a6c0648bf300061c4c71e865b0289083614180bb02622edc00680c7081a0834321876b17f908360988bb70ab6019a0e6c0bb001a01c20a2c131252104ce13c867482634a1493f8c050266301c05d805f01ca0034098841d01922fbc1228c050b7a09c419b8f4f17da15040e6820f1bde1aac12a86cb17e61e3c1488bf88267301405d805f01ca0034098841d01920cdc14d8f4f17da0a4c14c8bf906be49fc1c5413181ca301405d8f4f17da017c0068bfd026204cc603842101920a5c149829917e22fcc5fc87130d561b2c661928c82672ff460285bd24fe0f643af413181ca301405d805f001a150c29f8bf1180e0a5c73541079c7a1c4468180111fbd03b619b8e5481572fa40c886ae80cf2fa405d833717ea003403380030ed62ff40698bed019602ac792912081570cdc5fa80d306f22fb2001cbb70ab62fa419b8bf505122fc41458bf905e60a346038541050e2fcc3898e3d0cb61ab46f4809d0262000c03740a1980a02ec1e58bfb176e015c0328005001a2fc474b80a117fe02ac603807117ea3d1432d8e3d01da2fe40838bed24862fcc71482f302662fa2083c337000a00340c381350d5d03b60068c05017601940388bf5066e107414c91f70192430c6dd8bed0882038c60186352019038e0c49008815702845ff806517e22edc1e58bfb180a02ec20e800d082602ac06480cb01d23bcc7ed8bec815730145f8854108262edc01c800d01661ac45fc80ed17e60a1c5fa83371de6064493c8be8814301945f88e97176e0f2c5fd8039180a028460385410156038c5fa828717e603b63898e3d1e21038e6028bf10a822edc19b8f450b7a196c3318e3d0e2e1b34389821105562fcc1488bf906761652055c3cb17f600e460280bb083a019400680c90ed6032c0748bf51d8e2fb42de865b0cc61c5c36685750f1e2fe2050c38d00ca301405d83cb17f62edc006807117ea3d1432d8e3d0afa2fcc389853d253101c607584d2800f2fb45db800700e22fd45fb833f0142029c03180a99aba2fc2003cbc7001a001c1468ea880e30284053800d00c62fc481d8bf900e23a14330835d0d4a06e427880aa800f2fb45db8bf501522fc47488bed176e02a45f8840d001a001c31a84ed001a13f47a98c011dd615642448bfc8153001c05080a70152003481d8bf91d0a0d7405584f11ea606e477586a50a7a481a055c635081a13b2003c29705322fc481d8bf8800b00ac0028bfd01562fac0828107000e103420b8415081e301c6018bff097a0fdc2bc85e50c5e10d4275400786862fc40768c03000a2ff42ad8be9001a12246008007066e08345fa80c709fa038c146828709ce301c5f9854904263adc2a94007800a2ff42ad8be9091230040768c0301562fac00f8023000e06140c88bed17f23d2c27f80b3018e3b046eb834902920712003c34317e200145fe842b17f2001c145829105322fd45f98c0700fa07448a74007800e05142b38c06800f0d0c5f8842b17f200145fe928906862fc40558beb0ab62fa402c800700523cf43cf8bf3039a0c5c7eb8fd917de0994129835d0d8e2fd2215c00517fa156c5f4834317e20bcc2158c07028a4a2400383430ee62fc2215c42b06862fc40028bfd000e15243b98567800a2ff41a18bf10a92162c0768c0301562fac00f8023001a01f403f87f717e62ffc21284bd019235c42bf856688570d0c5f880ed180602ac5f5800517fa0034063842b00fa01fc5f98bff052612f460384ef0afe15242b387f688570d0c5f8855b17d2016400386750d5610ac60382931c522fca215c00517fa001c2a48210868703b46018343051e2fcc03e800705122fd419b855b17d2016414a8bf9032219ec38e85530e921a7c063800d08562fb41af81911cda139a2a9c0ab17d600145fe84ab097a41dc5ff442b86860a3c5f9807d000e0a245fa83370ab62fa402c829517f2064433d871d018e03b460180ab17d600145fe8489180213fc1e18dd717fe12ac83b43c3884a3a821a1c0ed180608340558beb000a2ff42ad8be900b2001c00f8023001a3d2c20f8bed019206142448c0109fa139c25e8bff00fe1d2432d9292841b007c011800d01963a9a0a2c07d00fe1a145f940ab81560834603801f00460034146814501d6032219fc36d17f105161068c070ab62fa40028bfd085a4482076c00517fa156c2478be8815700145fe855b17d2083460380ed01562fc4179929d17f103b65fa80ed17f20834603855b17d2001494f40ed81da0cdc1068c0701562fc42ad8be9031601ec0028bfd00b2)) (q (ReplayFast.packedGroup 6 0x1e7e303855e8f3717b47ac45a5979616923c7c4e322351e1e85582388eff179c2f68a56838f12f40e34773809e384a0b1c0cf02c51dc6092812900a23f0a13ac2752501023612b808c8ed706847f346119cb618423afc1b320851d4e28490dd0ad21d4c819474d899e1ea23a0c8970bb63862394c6df05ed1bde26786f68e3b0cf471247198be6407237cc6071dda087c74946f783661f7a081c0f7020611e237acc0d1c7211e2379c13d1b8d1b2e2b7909686ab16341aa46c78c562d4c2e146b1884200c2357c29704711ab617681288d53022c34acdbf04c50b5e2d58f408203040416b468f8a1e1a2e1d785328d130fbc8948459024e0144024888a8d0f161c2c08685852616e22dfc74d0b7d04ce2c681328cff05e41ba81c28cf7081c8fe43079a7a0c1c6a14671852a086a331c5092065192639482f68c8717dc30bc5e71ced175616587788b6b17b46fe8e5d219e1bf427983628b3712746744595866a39c22bacecf0b0d159e22486168ab706140db44dd8c1213742da86368aa70ebc29d44b18f4a1ae439c84b1061515466568c9f18da2f14642903b1925153e00d8029024d13fe14a8f1289d7233c4aa811311fd134e304863a8857149c0378cbb07410fa620d83f687cb1eb473082a6878703c433f438b809202521c2c45908ae07e21bcce630bc90dbe84d8b9086db00b41288293209d0d162b78354868734742938d2a867f144429b43379eca014c78e43178b3e18e2155d24519d62d2473f428fa3f644ec288886122c90a2687c8e05218109ee2ce922284ab168c7824245805600740924241a4c22d62109c087084a3fea108c4cf16e108365b984cf170507360dc896f093225620e3c1a3230d06e624e85d483272ea485941338ad214243b8412184f63cf2076c3ad08fd02b619089250266244405686090bb603b419e91c31c161e843d284970da211e408581211bda23ea076c911015a0cf409985db01da382c3d087a5092e1b4423c9027218a4552076c911015a0cf409985db01da125c2438479204e4554085902881db176c05680ed122104ce099895081db3e1c3c186b901d904ce0c985db015a244409983210372176485d8cc883732d5c5778ef709363e1c3d0878309921ae490d84c2832704cc056819316ae2dbc24d84d50f420c8477b41938baa02b47c387811b6624440c984d51b920cf4190892483271e0c3688f6503d207fc87c8a4e8323162c11e838083170b1c8b68f64826b357c1798cde826746343c185ef0baa1852098c2f9090e382a076c177067a04ec7c887a0819711e41eb847c815b18244b840ab9ca247aa054c1a909d90286125858680db0fbc2c3403185323ff2006c0d70265001e58091c706760cf448e4005851a171c16140038b72109c2c340018002000c5f8800517f209dc953400580062fc493e800317e204c45db800117ea09e41398005180e2fcc5fe8c051b4639a42ab8e7f17fd000e0008003015e3a5a002c00104e62fcc13c8c0704ea36f45f84001800603a4000813117da001c5fe80a1251e04c45db803117ea000c06580b3001a3a3c32d86631cce1b340368bf3198600145fc406d8cc61b3432d871700622fd4000800717fa000c0658da31b7a14f46038c050b7a0aac3c7835d17f2407c3128594806303ac00140078ab62fa40018131082e10540748c07000e300a002c1cf04810006000855b17d2000c0658131176e015c5d3800506ba01b432d866100621a945f6818524ee1d2403d8fbc80630dbc5fb40058002156c5f48003006200140c280aa80db4a540014005800a000a018c07d00f63992002c0cb02622edc02b8ef08003156c5f48003019604c45db8bf9032202a49538003019604c45db855b17d22fe40c880a90ab62fa45fc819102622edc02b8003019600043a4865b00da2fec0768031006e2fbc0ea8003016602bc0568131176e001410d853d005e310c1c28bff0f362ff2076c55b17d22fe40c88131176e015c00180cb00023902036c131176e00e4076400197f2156c5f48001001601b45f780ed0cb638f47f5927b17e103b600180cb02623b1c5db406d80062fe403680ab81d22fb2036c131176e01ec5f5807f17fe00042ad8be90322000c0658005001a0d7c7998e8f02be196c3308155208e1bc43528305180606e4267834080cf13fc1e1400380da2ff40018067085248f4601406780da2ff4001855b17d206445fc80ab001a062c5f5808300ca064c6018f090aa1000e09a8bf3010a02ac0368bfd00ca000c0338bf104ea04c45db833700ae0034076867500fe2ffc21180c90526301c0e3853d07c9071e0338bf10d2a1fda09ac0ab0006019c5f8827502622edc19b805700fa19d4076c131176e03b400140ab80da2ff4032800300ce2fc413a8131176e0cdc006840d0ab602ac5fc8fe717e604d460383cb17f600e4763865b180a38f42a08712826b04d4601800300ce2fc413a833702622edc2ad80ab17f201b45fe80651c2d04d6001806717e209d419b8131176e156c0558bf900da2ff4032800d083210446038bff05323932036c005001a071c053813500d9071e0988bb700060cdc0338bf104ea0732036c00300ce2fc413a8131176e0cdc5f48bf700da14f41068c070c86105460180070912071c600420d82622edc001806717e209d419b906e80db000c0338bf104ea) (ReplayFast.packedGroup 6 0x74a3e0c08902fd1eee85087b596920b5a38cc5db072612e478f45d5a3be037416144d187de01b491a84c48753004c22b8d7b005d0dd626c85df0bb213042bc81c886d3179417ec0131d9d0ace2d592228393136431b40c18a3641e2057c4d90a09019670684fa80c716ac44e405f832e05bc0df4021875211da00fc0eb1d31004e05780130602007c68e8012803f004c2538621002702bc1938012802b15bc85740139002005400f8063024a004c4278021015e0acc032805f0bea1eec3da87c50392125c06083df01da0e6443587d683931f041638015003e049488781c91931018e19180ae80c30df41ce402180c6017c11c880105fa008466787db0bea0bf46678497015e0c9c30a87830e4e2eb43fc4021815e00841938bad002a007c09580af00c6018402f837506d203042a8402180ca017c1ef8063046a00841d99151064a02ba17ec0af00c6017c17e82388233127408c41c98fde37dc5d641178116098a060c49b0fb502fe6e784a3207d02be0e484d10c1a02bc18140bd83d23d92057c7190fb611243f384d1015e125c3e880c10fea17cc30a878d0e0a1e0436d87830d72179c05f80bd00ca017c16c8ce90f8a1f2c1a8920f066217545c283630a8e045c5ec47e78fce0cac26880af092e333c3e088930fb533a619087e6997338f432d8f42975312ac1fb44d1900202bc26881c88fcf1ed438c80af092e1f445d487e7094e20043ed8ce90f061e3435c87270e0a1fe45d687c51a4205845c28cb89a431f441b1833119730c743e54ba9815e0724278801305fe12a238cc0c10fea02bc2528801015e125c38c486f8bc611f242ac5ed1c11201e04b817e8183072406080af1002134617f8d2c8183134403180650ac2162c05784970fa2030460287c48183125c7fa886e815f02bc2688d211002072469083030182019402f849b093a1f6c3f38cb907bd030606088068ff707fc7b240c180c601942b0858b0fa230146db8335063a2152057c7f5175202bc21e8d58815f02bc3f78ba9114602fc05e83590a7a03042dc87d10ff6201c3e285690b1a0cec6cd4ba997522002057cba9100235743fd805f00ca0f7c1d780af0182111488185d911461f440e480bf00c60bfc81182c3046a07a440387c51a4a1f026aecba9087a20046accf5d0c3534466cd8d590a8636425d4c5f30fa22ea468887fb0ada184c3c486531b4e1fbc8dd87ba9a232ea42f9806500be35743c1861507be34443f783b30fb535763938d5d17520e643f7843d07661f9c3ed849f08cd34de1988d371b493576032805f07bd334e808817e98771b6461d4c7798ee334a698c49d0ffd34ae284904a9a4b16341444cc787323c7264ec32f1d7922c624d8ff28b8317d430b452b8a12170429541c980ca017c64e87db039212841ef8d2b100232743ed839907661fbc45887f509a232743ed81c90942201c66387c499730e641d987ef11621fd421e87fb0ade425c26888068393004c1958d2b10021f9c2cd878b0e8e12743e887b50366072427b4c9d9a56200464e87c48393019403081c91972123c6924c6998d2328c2478ca6999f12840094cc78fa202fc05e833b06b201846678cc7091235d2696c4a70025333e032806300c2333a695c7351baa41143f34ccfa42e333a690c06500c63be268ec7351b05344624f843d0fcd340e1d98f1c99eb17cc2b6861699a331dc6684cdd8bd242c2666c5810b0e0a4c80a4cc983d2154a661c5db094a3dc23b9c0fb08e61dca289c51303aa14d265dcd851afe123c6664caf8106426264fc08b0001306603c807f183112e625c84250725324e2f485eb16c13216250847e98fb36ac23e4adf867a2b7a63bcc77091e121c6c54c779b1a12246c943a188ca01041d04c6d8bca115e22c8457005d13be31c84ee98d734c469685491a4130fe2e1858b1146442424b916a8d6318ec358850498432e3c5d28a7118e22db2124c51d0492160a608cda30b05303676387e1006a0002587c49b12ad26c60a98459021126be0429068862b068418a8b0e933b26bc4ce89b0980f13545c54c059b5a36d48604c03808e0efa600cd8718ca353a5ffcf3119492ff6468811312012fee486849b1231096612c800097472e8c5d2856917392fe62448d468ecf095c3b34bf7806a0a9a5fac07d00f230fa5f9c24b07012fc62428487199d2fbe2f4862297db141c2eb4beb816a03140df4be9884e32ca5e5c32d11a52f1e0f488348c930cc43248362978b33d46354bb78bce3c1a5d4c5e7220d22ae19a88aa968b109c1fb48ab86c639e473a402380460492225c13d089622ac9164a15858e48424cdca151336044c53a49b5935a044c55649af935e26765a289b5067a267247cc94f022623e25d3cc7b037e14125c8c95911a6044c4814a29a3c628a25c2c33124592d1619a833113592cee5a289bb18e22cea5c1ca59132a06cc5184281850209f469e4b7392da24f40d988d096e3368c10d829707012d660b091d885bf33d416f4a7d938e29945af90df173127ae4f58a7c96a70cd490f4b01867a39c2577c33d1c152b4e2fd860315a5293e84d8b8482c7060c0b146b181d21ac244bc18318410f9601c83e4911717ec88e4869833a3c922d2c5a510210f9e20783e6800b03ac00247e1806648ea3d9c41b19b91ea603c8c1082bb067c0ae45d78bd6175a3d0c5ed1b51))) (q (q (ReplayFast.packedGroup 6 0x130a108ca4f042215a42678ea4842308442658b80949f293c2b48c06949f08445c6436f86de132c52747699306245c92c892a826b365409a87688713182c1c444d592ca13544c24d819f0e15042a18d809f0f351c29f8d509eff16b410c8f4107e203227b8c0030b050a4e14982509ebb160c2c2808705f93a56015801d024d070605980c3038100ce01a803300012e3e20f8504841b3a545c784d504193a56265820c9b0f36046a885431b0d38be1d98e949bdb0eb47d04b599c5e25c25a9cb5316b237b27acc2970c712e860f485ce966b14345d04339893a2cd2097c339025e0be27a9c49f12493d3e84b892e9e9b42a44994511823e046c2884bfd97fa255a728c1ff0aa5201e7288fdd1d9a02c40cc88069e97442c45e4dbf919a435c49c4c93868e36fa569c5f515a50236066808c83c307540f043158bba0c52434c0e910d1306603d8c18889f179c64941318bf604c2215c5ed220d03d607a844e806f00dc2154e2b806a38aa7a2c0d72515078600d81e09cdb39b44be4f438bda44626d5c7bf1b553cfe24d8920862b178c18a8820991f178c22a84531afe0bba1d8cf3d191d0e8e1d183b106f1203e309878d0e0a1e2432982a3101e45ba79ec3b5074a3884667881695f7085c119823703ce0a1c03a82c295eb2bec2b58af4974318246364b9b973615ac5d0426d84da3f52081c103026d3cce714901c9e5f497c4ba4f2d9fea245a4e5d17d11ed27164e5856d1389296624e89109397272c2b589c69143228452c4f2b85461aa2522c49d09362912794cac30ad62b2229bc5f5076644f429b4da9a1f22aa23fac431087e36a43fa84df23fe33a2793c49d157916de25080bb0c121ac426f8ce90b6e47fc14a8f050ac2177c1e58c8e9e4b126c5af4f1f8176176c28c8cce9e370b1c53f4f1592f2244c19d89389e2312744b44f0f9c2e15bc5874f0b955215bc5524f099a4218da783c353038606aa782c5612112157c1e591aa9e030ed4027847e9df3049401783a518f93bde2b589e89de7133c6034ef194b2127c5234eeb8bee17cc5604a8b9ce643e453d49e993d22a2a76ec3030f0d173680e85cd0bee17cc8b08a9d22562b02108c4d504213b6e563856b15993b6673c8dfe9d9f09042b58e6a954f2aec24f8aa693630b544d84ec3857a3b0611d8239209a0a5c2e44a79893a29e275bc3b5074a361275ad16917153ab616385f71d53179c31186d905b6148c7548dc4878f0f1c2734eaba2d22afa754c4471dc53a9e3c98db320e60cec2798dfe862b136418a863a9d4b132c5be478186761e02750c6cf0db62d3274ec3991fe5145e28b855e9d3702d41614e99a5323c0431b4e9787023bf4749c5b107ed14de05d85371d2611da74ac4a1191e14dc749c45308aa0802748c457098108061008e8f83ea00ba29bc5370bbe11da73fc0b3018e11122d0c5a119652b9624e8ae49cf3233c0d9896a928f23344a3808b11cd39b624d89549cd725a424f89529cd30e946c64e65893a3a22603cc0716dd398e22891289cc311442f24e5781a62f8a72ac43308820322726cfa30f4935ee7208d7a9c43048c7104e478346131a720d24908f138f624d88f69c73126c4ad4e35893a25c2716c0f902b538a624e896c9c4b45a452e4b1fa2d22c7a710c11d005d385e24d89528de7113426a86f29c2739cc7e98e7a9c1b137c6744e0583d21e826fbc5bd06c10b7e224811305be11a26f4c4cf1a61375e15191e4899b06cc3ff44b1867a47c4266813d096133de2ce8f9a8f0337fc0d68780980b331424391948f0346742824121867a0b2c2f88c051b5a432c3c187810f1a3f440c486b90db61c1420c924105ee39ec06b812098370a8c60d45ad8b5a16bc0644ba78b5a33dc2118f40832706cc045819283cb167c0f283168fff12743ff41e583ca03023c7c78f09b22e9a6e6cccf08f11ac635886369b9311447d4882109b23cb23b8d2470ee118462fa86109b8f3c9c31e4dbf821a36a26dec6051b9d36ee2658e1e8ee7181435891088e030fbc16b46af851a1aba15dc56f0e010ab615d82ac81bb037404c401380261dca63ec01318f926be00989ae995f004c6574c6d802631b222bc01308ad1ac600986b08ed7004c3b54db780263a922bac0130ae90cfe009833e870b004c1c242138026084a28bc0130a2d0de6009837884ab004c12a4db5802639321c4c013071133b60098cec80e3004c0384031802600c2288c0130a210ab600982ac9ab7004c6ad4dab802648da6bec0131af936a600991f29b37004c8fa428f80260a3a621c0131885363600991ca9b0b004c7314d838026430a6bfc013224d0b4e00982d29af7004c75a4d7180264352430c01310c1223e009888e9abf004c74d4d5d80263f9a6acc0131ffd34b60098f4a9a4b004c7844d2180263c2a68ec0131d5107e600981f88193004c0644ce9802636ea017c013005d333e0098daa9933167c12580c10c6d1ffe26587fe98df13647b94bad8b3e3af431b85db0bb2130c7ec8054970b3dfc0e4484f8b3e13640e483751d7a176c02a8fd91041200679584c48ff338246fd90dc8feb004c30484dd1fdd1fbe2ee85e1059e0c5c6f980548fcf0cc47f847db866238023ebc56f0b811f460098f5283cb0a440f287192465030678d80c100a91f2e009859f03a640ac63785811e16176418b47c5856a) (ReplayFast.packedGroup 6 0x48425286208243001c09040758b920f74157807482430d4c2d1807508e21fac05d8d7880eb11dc7e185df1ade49bc72a4073847608dc6d180051eb90146001805106520c742ce8ceb00e6172413282cf05dd0146028800306520cac18e854f00e716746758d390b910146001831d065214542ce8ceb1b863c1200fc3d906b5000e03a8323065601cc6ea8329063a1fec0fe87fb00ea007c195800300e6014426a407580060ed4039807505da07cc569881680eb000c1da801f00e637540f384d4803f01cc03a832306563754194831d0ff607f43fd8515108e01cc03a800306460c74194812105de178c2ee8ba7199a0e8c1c38c03046e08ec693801e82431fec195805180a23a5421a83be80eb000c19483a5108e145475b8f3d03e601d2039c00306520c7419181210faa187431085d907b601ca106c621094a1f5419582ed0a9e0ada090c21902420c8c18e83530ff6001c106834509aa07a458785f5048235d21a2c21909510ade1ed835a841b0cac10c831d0ff63a540018051077e1a241918121000e083210cc00307660864191832b063a27ac0908b7303d2135210cc00302420ed40f3c2e5023a11cc1e24121864604840f3831d06a63a7a0f3c323063a001a090c32900060ecc1d28323063a211c28a8eb700ea07a41768c8f08f2179424b85ef024219543e44121892e079a03ac32305de2bec71040038006188430e85d906460ca43ea831d07ba01ce35785831b861ee411b400380e6000c1918dcb063a10d403a844f068a37f43d2897d127e24b44c091b9130901d625084771f86177c229843107d21a1a039c0031b96211c15b8fbd043201d4191831d06560ca40f4807303e61c7203ac3291b96000c19582190646145403a83f100e6211c15b8fbd089e0c741a982ef15c20b3c6c2858b1dee001c090844b1aea19dc71c4121800e193424b8121089508664238003056e3ef46e5832906560c74191821903fb07cc0fe81e90e390ade28a884706520cac18e832305ca0bb457d8397043201cc03a812707e22b8407e82b7046508664238237047608646938ce8872f048c1d84003872e372c191831d0656000c26a81e916e627aa26ac4d505dd102e437847d03e607f45694003872e0c8c6e5831d06a6042c2d6800317562b5c5408567093e472457840038b5a0bb4172839706460c74194832b024611dc7e18ecd0bbe114c5698ba30c9a01d41f88ae104664a6c001840b0f0d2e8e1a984e51746001c8e183c918ed16b61cb85ad0951159e56b880b0ace2a02570c3f10b06370c11945ad85ca048c08e8471078b182c2f2851d17f50e5e191831d072e0f1423f8ea4878b211c1cb83c503e607f463e84a8878b0e5c43784a8872f0bb41728329063a0c8c423851515f60e5c1e28ea487e3477c16143c5824635f21cbc4a906520bb419182e50a2a2bec423832b063a048c6678e21078a2e6c1b683971ade0fc457080751efe16b2570d00b0475079e80e8a80800715f4001821503cd1356194831d0646178416784d50166477c5708c11046521be43782ee9f7b323c23e4e6d9cda0cf419d8ad49cdb29cc19a8a82841b0d4c1064c07a3be03ac1614bfb85fa301c0428f5c9747031c05a8f71058607741184b0f97f624644c2833b127d2b8672b8ae104650d162e68ba31cda2c3c71c858d06893ede5d18fa3868a312e33b8984868b2c3c70b83451c712e8e5d18a808243001c1a98c4b02413e467ba8a809f0f18840e64d53818e4342231c5410a7e354a1f6c7771f6e44443a8846286db0db41f64e9f89522eaa578caf116420cc455f4e9b816602d42dc4c0785fa15ec05c8c069a53146c6944e57851a0b0a120ce9f04811e1e2108e568d5f1abc2dc8e9b0f0d395e222807507bd1ca62fe862b0e521e9a20ac4151cad2e5669d8d890a4e36525b5caf717322c9c5ce91b917292ba68e28b6a95af2ba456b8335067629d2796c2cf06b708ec1ad82369e0f17646944ef780560fd422b922a9783161c149858085772c3c15d8e168e3b001c227871d130223ac49f898511a6112c40282a30bf6397c22b86a909923dcc4a5471d8caa2c3c70b86cb1c71195679686551781048646d88e911da237446c871d02412fee4c0897d247e25da5d7cff113012e8e8d98bfb067638e25becb7d17452d960e18bae93f32d944fc8da116150836272820c9d3f3b3c74f8e6a9d4b001c1a98baa96e72dcc716897d1cfb15a44c04e2d8ade3cba4f5c00713d52ebe2f48dbf175d35be7668e2d09ca3c1a4f5c353038627aa5d5c1cd1ae90ec666783b095a7177c9378cce93d736fc69148cd9ad235bc12b8c56901727ac77b8a808fd70bf42ce91c08b5b3b3471684e51e0e16b23f2c0b122ed16b6710851b0b5a47023e7c96f036624fa258cc6709611f264b7898515a61d32379c947119a249c4bc895f17561bca3dcc265047112c63e487eb10161f3c3dc84b10fc935de0408083000e305c3dc420d9af208346bb4e79818e3a6a72cc5e91cb134a68e885809a4f030c05882c296e70d4c0e180071a5246bc5b98dbf1a4e398e73c893a9bcf25bc4ac897712fa252c3a9898097370fd47314b7d973615b42b78b96842339f45be420d842208322d6c5ad0ac113561288f708897234c26a896512322564225892c980f146c7ae8de70b710fb61f68586970341d44bb4a4fa2ae)) (q (ReplayFast.packedGroup 6 0x134626f8350896317a44bb44738756372a225c2511be6030c06385b309de18fa21cc5830b0a146c1fb4431925a0cc448c415986521fec0ac440b984e31245de8c35181640ec62943db84b232221abc62f20f2160215fc2550b050ade8638357098508c62cf902b041b0c5c31b8d2103a5056618e82bf02b210dc0f2c21903e601940f283db0789056615f8065064640ac2cf820d063a1fbc177832b02b2048c08e8f5d05fa370c2c08231086e0ada118c59f2056048c08e82fd0b023d7418e832317362eb41f98e2109c609346db80c901ca08c20acce950a9e056421b83c482b340ac0ac43db8bb234a415b8054878b07941f48f06877f34e40e943b185fa00bc63185810b0e16cc128407598ce01d21d1c5cb1cb10e26284854a857f0c741918065057e0dd630485ab0a2a157c2d5860900c613fc31c436d958615b4560435b9ea62b921a2c5f30bee2a9a1a1caf315e90836106831d0613086403282ed886e0ba62cf81e50bb20b2e02a8581056f074c69c802d07d10866032902b064605665d684e309c20562106c20d0646019410c8f750656048424b82b70f760afe2fa82bb8576499c30b42bb8bea38b430b42b78f1e3722154c5f524a109062508dc8843308347ba849705d203b2106c06502b718340ad902b0b4a083410c81cd0b9907962cf81e50c6d086621b815a841b10f40ad41fd9c2e3dd20efc4d906ea31bc2688eba82b73dd42fa8f0f0c2d05666db81d28157087c8b340658ff6019421e8329015505162f38ea6826f2bc485c8ad881570cac00182ff06460c741a980650b7602ac09b8a8116ca25dc4968dfd0c461b74377891905960c2411e8ceb12fa142430082f7127e37fc10191af01ae0aa471185411cb104de09b85f5028a202c30b41458bea0d4c67881450bce185c2b58ed9127505160e18dbf128e309209bd2450b3a33ac6e18561169238ec2f7901d092e07341e58fc2815710dc032407585fa3982032c7fb00ca0c8c00182ff063a02ac194813717322e942f48074826f2a0409b8b9d0432284a09bc0750bd22dac57b8a05164e306c3d540ab865201942fa832300060bfc0a280ab026e25d42b59096828b0c8c00182ff00ca33d409bc145026e25ea0a2c5f5015504de2f386cb026d01d65408075028a37f470486230bf21b7437e87a50e9e1bbc7119001141e2cbc5678aff241e34dc2a08fce828b2cac5cf8acb22ea282a09bca0317262c8c8ba8ac0824317d4090901c81572df430b4073873642c2032c32b0652019403984a1092e000c191831d04820bfc055858b06a63e445b282b68157145409b855f0ac2176c1e6847c80e70c8c00182ff04820194039831d000e33c4055858b1f5208341a98c4b0bd21bca055c515015604de6e18582815740fc2af407386460eb46428fa108fa211c0e184e50bb6115409b831d06a6056c0d580730b5e360a039c5150b06370c2af40658646000c17f831d00ca125c055858b000e113c15b4065815616bc2c58323063a0d4c120853d00060bfc0328cf102b201cc114821f1ff2001c6aa8d6d18a61d9c6b240738b1633c40ac835300e6088c1138dc31852275c6b68bdb1a76359406a8145181901ce2c58cf102b216bc1a9851500e608bc1e983d90ac6176c2f781fd0afa0944014800724562e543794159889e3eda039c0050469019605585af0b160c8c18e8353048214f400182ff00e6019411682291ff2001c0ac8d55195a35b45ed8d65006a32e43894159889e3e8a039c515042e089c2ac8bc1080a0f7a032c0030a2a0c74055858b06460bfc2278435057607342b180730bde0f640038e2300c902ae28a8583063a02ac6e1908881570c74055815906460d4c00182ff0452087c00385610796077c6ca8d6d1b2e36242de905683bf113c0ef41598a2a0c7419185831b8615841e98c07046902ae2c4831d048214541b68ce11e82160c6e18e3b0ac20afc7fc8d7f0186056405542bf86460aee1e9843907e208d215bcf7518950abe83d893e84830ba40014219a3422cca106c5f50bce388c30b89790ade1da20fecc2913ae113c80e8e23130901960e191af1a5e0d0c03241df9e6246cc15d8bae824338a43eb8f1080cb2e2c0328b2880eb281403a8ac5164d01d65cc8ff1164d01ce11a80050ac101464c08ff1127d007e3e788d28007000c00f8073086e0142039c1ff0a6a1784177405180060ca41958073003e0144191831d06a6048442e80751baa18840e183db1aee077c6bf81f319da34a203ac003087a0484039885d00060ca418e8075180600b41c38d2880eb0c8c19581c300e6007c028831d06a635dc0ef81f300e9077e79682ee8243000c00f832b087a0c742588c8f019501d6171838880e7000c21b80730c420f74001832b00a210dc0398621063a007c30e85dd05de0f441918dd506a6001c6bc8ec1043a070c6b98e631a4501ce03980031b96007c028832906560c7419181df087a0d4c003844f038635e403a877d0d3604820efd101057e0262090c8d312de252c475893f19023d52039c40b003f0cac03982ed00a204842a7801e824301cc1ec805100e6083423982ed046e0d6c30581de80e7000c21e832b00e6153c176805106460c741ad812103cf0f74310412186a6001c74f40759d9e3dd2039c003087a0cac091832900060bb408e82e500a20c74191807300ea) (ReplayFast.packedGroup 6 0x6ba2a5d169145d14be50b8a1d131628840d985a51bd22892294c3730a52425c04d84e1215e2edc1cc852f0c86042c7d0854b099a074c15a89e10232277a266c10b1f422afc4d684cd156d152e54987c513b114be270839b215e425c32189dd0f8a2ab2294d0970136190c0018a17143a262c51284dd83a60a6c24e875e86e710f4001852906e615bc520856f153e26e47af8ead166d0dce29484dd0006152c85786430136276c18f852f212e0dca2a5c529000614e63218a188a5f026c032452989ba000c2e08f650bea026c28885290a5e13442b785b715a114be2b785f50136179c6fe8e090f26134437e8df50e9e1ad454789ab16a629fc18f89e503de14b617082db0216174c2968c848a5315bc04d853d1332288c51a884d109606bc0d8c5b714e106be2f390ed0676080c0d781b10646397413c84190a7114462b785f50bce144428d84f71e162db416387b122ce0cbc1038e4e8a3715bc2f38fa51bfa382436e87a51bea37ec28d8b0d1e160cec16381308a370e6c8418c2308c226ac825852321f1144652484f7873622c2032c31f00c913862f392510b9640ba26ec0031eca1834154856f1e5249a44e285f5142a2ba4268c2c71d510dce5218aa1160e26ec57185f7058e0cc47bd879d02c2381a15fc0c305220afa090ceeb2039026e04d83731eca0ac4090409b86e63d9404d8eb51f4a0dcc7b28f11013713842b5856f013613441928f6509ba33dc81c44dd8ad63b6c81a8a0c81370c941b984dd09c215bc04d84f719ee38a227bc5e71c1237d42b5856f00063d9427b9269159243ec50444f78bce1e4c6d9860f092e000c1b98f9b0b16452c26482b912d62d3c4b044e1a12e13741b98e3489bb418c2b7856b1f4a260c67b897e89a3000c5388cf714d90bfe2f38e1481370dcc0018f650136137417f84e10ade39ac60484d089c336bc5fe84d085ff0bfc26ec3730136000c7b284e109ba15bc778914689bb36bc26e409b80060dcc7b284f70a223e6c2ce832501363b3c28d8c091df6224c552451b825215ac2758fa500022cec476808b1399144617f84f780060dcc7b284e11f36167476788fd0ad63e9453644e180063d9471e85d11cb623f226aceeb0c2d0dce001843d1eca170426a84e109ee15b4250897311fa244c05d85e71c1237d463a8ee30216115423f83b51e3e3be41e78217046a0dcc11b44f79eca25d2270c325096215bc48b903511d113767d28a7089ab10f47b285c11e1e135460484d111f9135621e85c11eca3c3c2b78bfd09a212c20f2d0a103ca1ed2268cefb11263c2a258c56f12010086229802088e7330c70c444f8bd214a21d4c003249d03d602c80f48697000c75c42e98eea0ea2160c5fb0e990ae63b88fa885631f2c0e982b905620b046da834b1d7a138c18d82e887470e8c30b43f593ee274c4c4922113c50f1e81e8c62878b310c74843b1893a2d021cbc50f0b0e16841c043918e3216021a2c5df0a2211f2191c5e719150c560d39052862713742d5860905ae072465943098b3e0e0217fc643212e26d45db42efa0fe185a172c1a301910b8e1278313021200ba168c3811f1e09440638cb2859f16ac1c042cb84960c2464c426d8b6616c40644241809609b20acc6090b56018c31c81591dc90866304889d0c7215740d483c683ff418c1a2861683e72d0c24c8b3883cb31cc3fa4193893a24920acc42505ad048e30185ff1595043627b81b3099232741b14003863a000a032c5ab249a018c8bc824709a1000e032800306460dd2001c00305fe1cd403240dd89c6053c8db400381ba10dc00140dd86520c8c0ac80dd12ee260426a88eb231a1dbc6d3893e81bb39440014073872218f2001c32b063a0374039800280eb161c2c085b31ff101ce086807505a2178c0ac83290fde01cc18a922b010e0fd46bf8f65230a379a039c32900ea0b3c2ee844b02461fbc0868159230a01ca091cdcb023b3a5c1c38efc821b01d406e810d18ce0b8c1728eb710dd043606e873500ea0b940ac8075059e17842ee85e301ba0ca43f7844b021a04740f484b10a5d0476666858310de16c4659410d88e63a5a03ad185021a08640ac854b021a0ca40ac832303ca042c82f811d024601d43028241032507963fd810d01ba0ca439a8fa107320564270410d83ca043474a87fb0a9e037419483c502b21cd4039410d83ca048c08e80dd065207cc6e9860508e2128c2f282fd016e04348c441f383ca0ca40ff81f306460564085880520be0e5c0c941ff83ca04740918159100a0bf419481ff0b3e0b2a0ffc32302b2079408588050652417c0c9811d02460bf419482ef07621794016847103fe1ac41268e0c85df047409182fd01ba0e5c016835703fe368c12682331ba248020ffcf5d1d26161a0f2c0dd05de07fc0f4832902b21cd417481e51302135428d41e583fe07a40ac81e5089e14be704874f0a5d146e06e815912ee146c72c83990a1222d47de452f93022e044be451b92ee146c2974559843619c47ac40dd86520c7406e43098bb2015206ec30901b9152e3fd8073889e26044a5897d12b201cc4bb4193838624fc475894b11a6064c4b744e18962138228dc4d513011386475894b10d6234a26ad25d12f903760ac82ff0ff60c8c4c088eb127e25dc15185e904060c74218409ba20203743268099013608d4059801b0435))))) (q (q (q (ReplayFast.packedGroup 6 0x26a2e7c7ab0b2917360f78f188b97444c12e45b98bda423a2d7c5e905461a522d6c04b2021084677982108b4325c4488833b126d0e3e1c78e988b0b2fc463b44ff9bf213fc88445678b8e356a23dd01b08f5157e21085b88a97498c4754539918a250c16f88f48a5f251c00045298a5223aa296c39903d214ea294c94b02522e4404c8c9f11a5146e28791408a2308148a891328a0f17ac2f68a4687db17a41f642598002096412d8c9489a3047c1da847c862b3f7418a84d0877700846c683bb023e11fa270ca6f0ad229aa26ece4d1115134e52f907d149513462288a4e899b482c27a88fa8673126c19c44b19cd235f2174d1e105d111ae19381ae855310d421b82a90ade38a43b64369999e0da2230cc370a92316a1fecd8f0a92355a1d8c11922bd0bfe11e902c836314247a141af8bea04342e08435086e15bc79941459962184a08cc32f0f61043628f8003013604340d881190ade04340a2809b03d2179c21e90f3153d046608c810d828a286441f83b1145606bc086856f0ad629042b3833b0a5d06be0a2810d0ade10f45204145828a06bc04d81b183d21e8488f8a58835f026c1fe8145087a07a40d785cf06ba179c28887770c461d4436c852c835f173c2b78e6f0bce11aa0a2c3fd06ba04340d7814505fd06be1fe835d021a15bc04d81e91cde10f453489991446213442581af036214421fec10d01360ff423084b103d2179c7048df521f2152a258c1e90ad612c42b7843d151e3ab428844b18bce43cc546446ba1e62b22230c3fd021a15bc04d81e908c211ac3d085e71c1237d487c8f2688d730ec67b860d21f222e2230c10d0ade0ff421e809b03d2179c7048df521f2245a1fec10d0ade0ec451a843d02890ec608683b10ad615bc7128cf711fd0ec6086843d09610e8e02783919dd2049210cc2c91e3504665d0809a821b026c0f483a281373d940868119013645a459f409b8006026a08cc0030136118408c83b11eca04342fa85e71c121ddc8be861722d240746fa872116ae2ae45b7849718ea0b1c226810b08d6412c5c5850707222e242b68b870b5608621c8c59f07fa0e443ec43b182323d9408685f501360ec21fac65d00dd0ec62f38e0922fa45a480e8df516ae44e455c41199eca0434450809b88c2043404d8f650bea133408c84d11ebe10f426984dd12f202ec2fa85e719c638248a984971bea042c1d8881708fe0ed46679267042e459a1d8c5e7076215b45ae80650f6246641fa44dd88c204642fa843d0c86134e04d810d1eca179c5618ac70c2e0db403287b12332278a268c1191eca026c08684610bce287c533843d14ca190c93480650f6246644e941199eca04342308119122513367b2810d08c226540868f65134e0b1c04d85e708d62724321843d138e271403287b123322622235c5e71f4a0cec09887928723177c1c8446181363d94086893888570f8411e8586826336cc36d8130876318347928a7c86e70e6c23541198bee407424b85e70f010436086811906e615bc4a4437382320dcc00185390762190c54c899f036631c42708bb7152a0e640858fa10ffe2a5a1d8c09b0c862a0a08cc09b06e60434001811905fe0ec42158ead01363d942b782ff08c20b1c2fb860d0a3640d42668a150366308457489fb22ce0acc103864915cd133687f89be88c317dc2b789c3142a13445ad442b8ade245a1d8c09b0ade2c7a17fc56b0ade29a4511884b14ba266451a884d035e06cc53882fb893a34c417d84c9065e134a08cc64301360dcc270839b0732425c00183b108c22edc08584cd0856046417f8aa315763e843dd4119934a04644d08fa1134513362668aac88c3000c50e898b05ff06cc24e82fe8763285c5448a85176e042c7d08119150d043604d837308c2043405d856b09ba14a42fb855f129a16940e98b41136e0a6c0d983b11d11159e51f85a51485157e58385a5160914a654e85a51541137604d80030c1a179c26e8529067614bc163903511be0ad41d482070a9f39145a6452fa1b628ea294c00314562c0c81a88df063e39b486d44dd95322a0c4cf81b31bd104361b984610c86026c001810d215e2a64541899f13b606cc15a831f14e622ac0e98aa0821b28ac50c8a3b131a17dc0d986131ef61e2c3c6833b0e8e1c14521849d02191186294856b0176026c1b98f65028a1374230852f08c215ac2f38e090efa40d46fa872321f2149c1fe854f0abd0ff61fe87ca8abf18342f38b8d139a2834700831f101514be04d85f70bce1e4c80e903522a61cdc24b810b0a5e49142d283e11c722c847d48b188a5f2cb43e289ee88c30b1c2f38fa51bfa382481a91530dba1bf43d28df5021643e429181eb0f361184297833b234e2d348608dff01ae37ba297c5e71c1237d487c85270efa1c8c24b90350bee15ac297854fa48a0ff61f083fc8a5f189430685e716162c744f78fa9063e2c4c405914289bb026c1b98529028a15ac05d852f09ba169475544dd81362b345468abb09ba26a2297c5e71f4a37f470487930c461bf46fa86b50d8a152c2a78ceb047a157c5a98a79063e14bc8b489e08abf45a44d2454f8ad645a455d454ba2d22a22297c08b20c905162b580bb000614bc2fb81450a96153c2d281d3132e296c14d81b31cc9153e0018a608a97000c51b85a5146505162dd8fa50a9605144c98843108a) (q (ReplayFast.packedGroup 6 0x351c1be80371a6600b41f49049048a167c0e982b11b0209ac2e8897c848b013c2388315197e123c6a680a91a86182c1a5831f064a001a016c36f1a960f745e7845d042235146a783d11a8e0df401b8d331e3a11c40168003048a0cb4288439389ca470c6a6436f8042106c10884971f860e4c23b421188ea0f2c6a58d4701b712242428cbf1d1a3532030ce470aa9008603080db1a8e0f2c20e802101ca351423b8fc30bb6177c30f83d307922f3c85e8d4f1e0a02ec1b78deb1d0e08421b7c5db0c3e178c2ef8cbf06de179468f436f81ca376401882119a9a18ec1b782a90421036e0308d4b075a3f0c2428d4d085e139c0d38489197d01861fc845d07ba11d45e78d45007217841e88d4700c21c3c33287e11d8e30b406a80db1a7d17866a283dd179e178468f45e5885e352c1fc845d00720a9c32e870b00c20e746a3837f2306352478284870afa353481684e48bc3034c01c83d11d8e351c32e870b00c1170e2478d468b0b14046a685759a9615ce1e98561890a351a2aec4851a991546094812501fa11da29cc241046d14b66ac82388a2f123c65f4507890e352a27fc003025104ae001812a89f7225c67e44f98e6a12a2277c65f0fc113867ee8cfc89b73f7465f40918122095c2be8d3c81cb0394075823889a306240c38d4d1fc6350a258c60522123c4c31c447b88ae473c01743d5914644246fc84ff0ac2138c7f483d5046911b6151912c888335744d784ee87b743ac296909087771a3c8c74385865e18ec31c84c90b1613e41af85c285d3040431142c5835a3852160c58519a10996253877284470e6478e9056843f010c21a9010843b177c2f08108826723f448281331201046e08d82e900060b8a10aca1f0ad2288a0f0c6710631046e16280bb043a000c16084371b460e1419681e1094a11cc70c85db0bde390421e80cb0962201c190811b042a39541a98f5d0cfe05cc2c581ab0992241431482650f490786001821f0582089c111843707b60e1405d83bb0e8e07842e4440b893223ea0f0c43d1b460a5c72a821b003600a401681e1025615d444d88fb07d2125c27d8147035a334a1edc53b07ae3eba1ddc0030efa0e1e2f48506870b000c1c282c5043a10f447d88f31a6a22f490590ac870b0b041138003094a38642ed85d908660e141ef83b508f2049401490a704350e161e583c9048a11ea160c00305810de68c990c085d3087c7b242c5843e3d9416242e79fe2235a162c003058a0b8e47e88ff0ad22402162c22303a50b0610e830284cb463447e421d843e09942358f65043909d6270821c84b309641ed4269803648e2132c0030602240a10ec00311f907e603e8f1683b312ac272419d8c1e14d20a7cf8f1692415209bc1e90cf504d62f38623224a185a082c5fd05ee46f470541018e0a1b643778b5281f70b4c18c4053887a021c20d850f1eca3c74659838700a6053c08280fb1e3a3d94029850f020104161c28378820304141698100820b07d4636410183b2040207dcf1d07ae053c30d8f65026a106c659850f242a014c0f4838707320aac043810501f644ec676845705d231b44d88379058a07e41c0858b033a2b5c4ce81370932137445882df14522cca0cec4410a1e48540ce41f98afa07de13285c8833b0b147b281e91e3a0e6419281cd0a5214e40ce82e317ce22c443588e0833b22c448640fb870e143c04380fb03f23fb2082cf1d029e3d942878053070e021c08280fb1d1d041678e8f65026a106c6598441020a014c80c90ef03ee0ba2082cf1d026a106c659814f0a1e3d94029808703ea33b422b819d020a08742be85c91362099210eccb51e3a0f5c1ec83cb07021ea42e385851aaa2f6c6c58d931b2a1e5c6b6414f8a1e3c747b2813503ea176c20d8cb3010e33b4261814f03a3429c72a419d843a07546728b70820b17946f0810519d904d6043850f026a0aac2aa90a70fa104d620d8f1d196612f47b2805303d20e1c1cc850f09720aac04385bb0a3e030c0ce81a709b60f2c1ec83d7242a09a42e4858b0b3a15f4808904d0776183430d86210bba0b9c18c8135058209d40e886ad182d09d67e582748583057c19381d104eb2b5c24c813683a30b046278c2f188e30f462b85430ae60744939827485830b045ec8bd517be2f445e985430ecd0b063bd872f119904d630685bb026a102c160817f064e042c236872f17b511b656b813709ba11b45148a36858304a42a887f31dc222fc46088cb067a0b021ddc05303d20e1c043860b1bc20de467680fb19a607342a887f3172222fc171cbbf117909a678e8f6500a6143c2e3858304d22d2c30782d30d5a0b8a155cebd0b3e109478e85c91966138c6d541dd80ba01fc2078674823f2c944e381b3171102b605680bb0a2a33ac922859d023e38dc2ae81dd071a0eec15482aa8777114426884b1005e0f348ad411f8bde047c3aa40ad8c22125c28a926f0b3a491467583bb0159047e24b8ceb248a0aa4056c43d023e35c40ee8e37093a02b208fc11f1c823ea42ed82aa87770eec00d802903ba145c2ed86e28ba7014c1d985d28c930fa43e5463f80060c0a307c3210be7075c12882652061174e0eb8003040917462cf902b0f96074c075841b0ba2174c02a85d91e120c5a2e9cd5f09c62eb22e8c7cb0836074c001859f07d210e4016801d072a0a1c12882050642) (ReplayFast.packedGroup 6 0x352c0108c9107b23514232855d10d2188423f895908d63c744a9419587c215d40c6cbcf019a02420bec40707a62f3c06a85391a7d02460488d4882df00846488199033e13ec68f40919a9600846488bcf006a05bc0488ec70cb61c5c2438cbf02fa0f2c2b0417d883603942228d4b004232446a28465090a351c5a48fa902fa347c279895082fb16ec04380e51d6209c42d18d5108321664313852d1a85024620d8021192200d407283f9080e30b476381430cb6057c0b381650de2347c67e8487195e071465f827106ba0ddc1b58f351a7e350c1828091032a0d043138d5082df10d42648d4b090e32fc2428d4716923f740b1d17b098505761e58d46827f2fa4168408d804232440b280f10cb619743468669011a0502096c021192233f40b28bcf019a00d402b80f100f603946a283c31a96106c1e88503088a351c1be877b0fc2353c32d865d0e221a3432086691fbe072c0468d51027e15e4182823f214e094469e408d804232440b280e5031e06346a68d43084a223c6ac808c824f0c840ae403980720f745e74039825a351c0108c9101a6058c32d86610e221a94093815f02ce30b432584bd00723532093c41b01ca0f5c6a2816f088a353c8ed8d510b8e134407e8d3f1b6a00fc093416f89e213f40db81891a99058e0108bf7192104b60108c9107ba2f3c01a80d3243a0f745e780d30042324467e818302c2125c1f081b71f16225a07bc021192205840788d4b01ee3b9c02c8bce820f03946da841b004232443488ed1020e34fc6af828b060d041e0108c9101e2060c3488141095603946da80fd1aa2035c0db81071a9604b41e88d46825b060c03d805d082e0032083c4f1083613cc2738d4c81fb0a3414c8d3f007e350a07bc0211922034c1e18d4509d212ac44b40db8306008464880f101b62f3c0698e2b07861a446a2814101e712ac27440db997e1224024c3d31a8d00fe06b8ea28073123c26d402181b6351c0838d4500420f4c5e7803908b90086072803f004210d41c58c2d0cc21a940248cbf09e23b4c68f816309c1012602480f7020e03f423b80f2809300fc0968cfd02de01240be8bce8093347c0838d45007e008427880e5025619843528163185a01248a28329024905be010816f0a0235320bec04500060492096c12d1a9a05be07b8506825b041c07b803f1b6204b423b831d025104ae01c82a6824f06846a141078796351c06dc0db01ef008425080f3807e13fa047c4a109fd00fe01f817d185901a61ec8bce807f03cc67e808f1a3e01a45e7803f1a8a008407b83d71a9503de04180cd02be13c407287e10cba198433486a5036e1eb40c38d4d1a86107c3b58d21011b34f40468d3e81e7023c68f8069179e0084278816309de1a8a047c02107d2140428185071a9901a601f805987b2351201fc021007e03340678bcf1a3e0f742c2403f804200fc6a58059197e0f740af84f1179e140c68f80690ab5016601f8d4b0042057c27880f71d16353402c8bcf0a06347c0c481b700d30d2c3514059894204aa01fc497007e32fc02c8069179e040c095406999fa008427887e10cc21a940b18ed31a3d016626d803f892e00fc0af802109e212242438d471a9a01640b78d1f0ab61a84334808f07f20fec6268d4880b300fc0af802109e201641fc808f0cda1a942ad812680b333f40108327007e057c2788bb300b2023c33586670cda392c34686a51c7e03cc2ad902512610166193803f0732057c5d983fb1a920f4c2808b49179e347c05783211f8610f43bd80690446001c7f84021804210bc6a280590726057c08383f9080e30b401f8143179e0f741e9812b048a352a0a1c7e1019a3c8a083c393020e049e0bc8d1e820f353c02c841b01ca11140838c2d0726057c2178d450042042c0938d4706fa11c46a583dd179e1f843bd865b04a61c447ef8d510b8e34fc12d82571a66183c69e4127985a057c1e883d31692352c3108bcf09561f841f2865b1a9a1a346268cfd0306050c1958141059a378c52284d2820f05f41c94059885e35140108d4900b203dc0958bcf1a9e0e7c0938049009e041c616439f885e3514010805902562f3c01c8d4902be0e7c61687e1019a0fec791439f80b203dc01080032301016665f8d4900b211c46a541079a66149c1cf405987a2351c20783dd179e353c02c807f085e3514010848f1a9a107c083815f0666347c27c8ebe8667107c01c8d470176016407280d3030a01a40358be30cb6360434687491fc609c46a180c90666068c0798cfc820f107c1e88d47081e10bc6a283dd179e00e46a7837f00fe039422e865b0e221c1c9188d811fc6350c7628d1f1e8a34fc2e38107088911c624b80211f0d11760378bce885f00841eb8f871a950fa67698cbe825703dc022812a8727008427f436f8a2e35321a5c65f00d50c561638ea118e9036e06d8d4a84d725a44b7856f021a02b47144211842249944bb42118ad639f2030cd4d005b351c2428d4a804308440168d4900c23f0c6a58d4500420e4c6e9826b185a0fec4a2849d129509ae01080e500920e2c1968fb0848b2fe465f4061842235140168d4906fe008422e83dd08e212945e78d4f006e34cc0308f1d1a9e35243e59167168e08e41fd8241185901861c980611f0100b61088d4500421174072841b088a0dbc6a583dd07a212945e78f1d1a9e))) (q (q (ReplayFast.packedGroup 6 0x104016804907ba0f445e78d4701a63b1c32f81dc8093352c00e8d4900fe00ec6a2803908220624016804b0ae62f3a016c049179e00e41e983dd0059012604f82710076351400e8d490072104402c8d4717c6123c65f804900ae353c69f80bb00e2360202cc0e507a210746a58d4f090e02ec65f80c900af00746a4819f198205ba024c0e504ee09cc13c8d431a7a35440428e86807700ec0248cfd010601640cf8069003a352401c84110312008464880e500ae00d40698ec70cb6198438380e30d4a09c40db80c9083a351c1c184cb07d5016601c8cbf091e0572024c039003a35240108c91095a225c034403b804232440af816701be30b201cc01d1a9200ec2078d470072010e1e58d448073353401c801d1a9200ec2098d511a9600846488043179e00d415386610d4a1974385865b1cce029c20680e508ca0dfc1ce83f907f60f8c6168897010233f40d189af019201c469e80fd1a7e057c7f090ef1a65010e00e8d490076103c024403b80b2354401d8d43030e00e46a58d4d003a352403f8021192203940218bcf006a034c15380670cba198413b82810cd21a9469f89af011a068c6168cfd04ce05841e1804d1a89010e02c8d510076350c01c8d4b1a9a00746a4802119220394035805d008609dc1408d3f135e08ac0d18d3319fa03c40b083d91a9e3514293837f1dce0e84387868280d7353421680391a96008464880cf01ae30b469f85c71a9e08ac1ec821f1a6614ec6a2900b0a4e03b423289528087353402c8d51085a00ec6a181870072352c00e8d4900fe008464880e50ce619e43a486690d9a1a7c0468c2d0102010c035815f02c2024c67e8253034603241468ec91a7d01ae0c3801d1a9201fc33986690e921a7c0468c2d0cea1c3401f8d3f07b2353c0358d44811b061c0108c9102ce3d2401f81b504a634fc1ae800480cf015c03340598076350c1428187003a352403f8021192201645e78057006a390a033ce27054d016602c803b1a860a140c3801d1a9201fc0258bcf00ce017602e804880cf00746a4807f0072352c01d8d43030e0a140258bcf00ce033c06b8c2d1a7e353c03587090e22476c024406b803a35241bf80211922119402083a1073a149c1fc82411a65019e00e8d4900fe061c142804b179e0dfc0108c9108ca010433a86731a2e1a043868e490d3e0e741fc83fb185a010c79c80d902be094c01f8ee71a7e003c80281811a79012e02b80d31c4e04aa01dc0391a96353400e8d490042324407281a9083e357469e803b1a8a0104232837f00962f3c02b80d30256197432f870b073a0fec61680811a4a35440fc8183030a33f40668cbe8097008464880391a9600ec6a284651a9a00746a480e5009635446ed8d25185a020c1fd8ccb00c303c467e404b8042324401d8d45008235340d480e5083e357469e81ad003a352413f804b1a42020c0408cfd02fe2b6c61687af07f61a9a025cd3f1a7a09fc6a28d4f0b7a01248ed853f0e2900ee6a681a901ca107c6ae8d3d003a35241e58d470706353c05d8d251a4235446a08d811a7e3f7c2de8714807335341eb801d1a920f446a3840f00ba01fc0108c9101ca351420f83dd179e353c0698be300d602ec6c0865b09a21d2413880c90346069c67e8cbf02c20cca00ec01d07a20184616804b1a3e0084648816700763514020801d00720fe41ee8143179d0186203804b1a3e00741e8803880970084648803b1a8a010400e80e5009630b420d84070a060f442228d4707ba353c03080c3011a354403391da811b021c12a406788122f3a030c01d08360f446a3808701ca084c758836e8097008400e803b1922012c67e816507ba2f3c6a28041010e050c3bd83f904a604b2025c01d1e6e32fc0338d4d0b860f4400e403b87ae00760258061003a0f3c6a2401d8122057c030838d0846023467e801d1a9a063c0108c9101e200ec6168d4b1dce19f434681410956101c1fb4091807630b4025804301ca101c04a4061803a0182025c01d1a9a00ec6168d4b07c202440be8560803b007401d84071859007621280211922023467e80f1007630b46a580e501aa35140258099012e03640af801d179e3b9c1e183f70cfa02742558c5e8097008464880d51a8a0104212808d19fa03c403d803b185a039412980db003a010c02583f7179e34cc2558057112e347c1098271048e34f40e782430d6e197c3238ec706fa05f46a340db807630b4072900e81ab00ec61680e520320cb465b40cd81fe3a2a046c03b185a0f84203808d1a9a03340af8f3919e22f3c04880d504de34fa066c0cd097e00ec616808d1a9a101c6a580db1522065c79c80df1a3e2f3c1f28d4481b7039401d8c2d080e36d406d809519e2006418f815481b7033401d8c2d011a35342038d4b010e0f840b891e11a3e062406d80ef179e034c04840ef84e2010c06c802f04a6091c0e582491a7a090c8da80fc81b70e342b040cd807630b40468d4d080e352c5a48560811b12f40ba864a8077352c0108c910076023468f80cf02ce06546a680cd19fa12f42748d4508ca036c65f80ef09e2071a06dc4bd024e1d12066c08d1a3e06546a680211922059c6a580db034e033434080f6819b1a8c083408d9a96021c0108c9103322f3c06687e1031a33f40b283c3011a03cc6a2418d83320f840c68d4d097a37620ccc3d31a8e) (ReplayFast.packedGroup 6 0x480421e83d707ba0f4401b8f1d00e618c40648035006103266548ca7178632846518c7f04221052039c1ab028e01ca038c00301320c0c07080db18e601c407190bf0191038e2d980e1813213640e4863d0bb617644108fd90b05037e2308c6081b7136420d84211709023e01680af011e036c2ed81731041036e195802d015e0f7401ac32d03920264002803518e613641328edc805b02644278c7309b200b431d863d0bb620840cb80e904d901ce6348031972206bc604402d81b6136401680b301bd00b60cd809918e6136401680310532109c0708350805b066c197807301b6038c14a834d09b202648848003060608e426c91090006026418181c90bb620847ee813b098247a4119802d197607a44be80430d920d0a071c4d90392176c410809918e6038c06440db8132039c06d837103360c840df40e1a0da06fa06dc0e709b218ec31e85db051a130421380da80e7026426c843d01c2039c039831f06e218f4146832d17d6036a039ce5700e5038604c84d901c2131426085db0c763f6477e40e189b2038404c863d0392176c4108fd90701038e0638beb0296371a070c4d9084e16cc06d80df98f60384253800301323b7206dcc7309b232bc0188ebb1041026663984d901b602640dd8d9b037a03242d9863c813310fc19380af03be02641eb8f1c813302bc25080db064a324c26c908700060c9c294846b1f32037c21a809881bf000c60484350a5d036e26c831b018a106c1938800815b000c90984a5094225bc24b8059015a3bd2067c4a5242602b4250896f092e27ca056d213094a125c250896f015a057c26484cb12ca000c02c9061125a17b47c083e120a604ec2288f73129638543d187930eee3d8c31183990d6a1c8436c847d243e0ffc085827d019e19bc17040ada4261294250896f092e234c05689770bd2037c06d84c90006038c19282ae81c701644bb85e90a96038c8d48dec81c723ac4698f8107c217a47c1894a81b7484c25280ad12ee17a425080db12dd037e90984a512ca484c25284a112de132c05689770bd2036e24b8e1e815b484c25284a112de125c056896501b3132c06ac0031dea0162056c3b3242612947d0810b1232000c040d15300b101a629b906280c315ac154810d015a25aa02ec00300b3012c02c805d11f90166030890308e60184481806900961cd4180805911e501a6882804a80c3340c4e540578c0e373a025c0690102241402b88f501b223f403089030096035206cc05711ea34d406d8f651e3a07ec193839901b2235a06dc8f31a6a0204480890511de0cec17388f3120a23bc04089011a6a480c32c88fe81b321ac45e4057920a10d402b404b8096034e2538fca810301a4040890480d3241406d80691206018468188fc80d311cc25288fd01b201a406940db8e82240c030851b11f903667e5804a810310f402bc8f71a6a23ec205844900ae020447e9021073610dc47a40819f1a1c9c663846680af015c06c80610102240a06cc68f11f9015e47b840b0c4a23ec47a84cd0e861c9c86e805708cd020628f88f71a6a23ec3128901241617ec20584490102416447f82e311de14242c68dc109261e943d387790eae0bc41c4408191ee102c312920b1a6a23ec47990a5117a02044798d351fe20cb446b40d58a3e189447b839b026623fc0699059010223ca069c5fb0c4a482c8c8406980c2240c477833b1f9623ca025c8f3234623f447f804b120a10f448082e30b1a01a2025ce1d0095017603089031c3a012c03089030c0a186c24b8061120623cc252805c80c311ac06980610b81034e3eb890080c315ac030404b81a623fc4798dbd0095034e88285e90f2a438c481406180c223fa066ccd51b1e12246ca40a793360b8204fc8f71266256c144890c813b477429a4097929648bc469409583ee0e02049cd81180102468a083b91e8e0d12046c4990bd645ca042c3131e3901ae3e584e91e3901a647a806b00d223fc2fc85bf01030cec477406b920646c447740699dae181c8d188f70c3623ec1cd849709b9012e2d5804a80cf143429983cd0df1012e6fc832f221213248d188fb11ee102c0258e0e80c323cc3e185a5120a23bc19d843d21b623ea02ec8fb00ba45a4481405d9a6a016447d91731209016647d8d350096335a02bc39900b1012e02588f106423d2a025c8fb1a6a23dc3c98dfd1b661e0c0258595120a228c02b8cd6809741f402540579a6a23dc7a584970efa1cb4233839900ae23d41cd80599e3a23f202bc4971bfa1e0c02587931b66165448286050ede0cb446b843712020e147f8404b920636b447740499762335a021d26904e901065e38f64807745c47b2403986763e1201bcfdd2452058a01ac4d903920a6431d402d807631946c34021816e068c10e802e803b00e40218021192200ec5e7803507ea008464880411a96119401d8bcf003a35241bf80351a9e00dc699802d1a3e03943858e31073a0fe41fd8c2d21de057c0b880611dcd01061e8803880770f4c01cc02d1a3e04e46a38cbf007200846488bcf006a00ec65f801d1a92351c0168d1f091e35346ec84ab07ce3c3438d403b997e00746a48d47005a347c07283f9007635141fd8c2d010200e42478d4d083e140469684450b5a44fa01cc3dd007100ee65f8d4707ae00e62448d4a805b00e40c4801d1a920084648803b1a8a)) (q (ReplayFast.packedGroup 6 0x1e40c78d39050e03ac00d82c301321fdc0b984071f61063e0c785c90f65063e00580a5014601ec03c8c0f183e3074609818d9dfe1504781418780f601e403e88831152249441688a71f3e3de412f41838f520cb403d807d080e3ec4925804d066e33cc6838d0d0a4e1fc20c0c07b00f201f444188a9124a20b48428f9f0bf21bac3fb86c10132097c453417b8302060c0bd91090afa1ea42cf87b282f7060c0c0832d0c0a061c0c68df900fa01ec68287a900060c5c2bc817b0baa339c680835f10ea3d8c41e418d83020cb40c181870c6a01f403d8d0f0b0601ec03e85150fee47a4684853f1a19061e8ac86050afa37e40d492552465060e0c081c7210e48140d0835083030cb40c0817503060cb403d807f00fa342c148922500fe01ec03e8d0b065a060c6f981e31b8633fc2d587f70c0a01ec03f838f1a32150c68d4183865a0604302800300f601fc03e8df90306342c68a82930af60c5c0eb817b0baa33e46778d1306be20ac41e81ef214622120c1c32d02ea0606302807f00f201f46208c190302421c6fc84bb0af633320c0c07900fe01f46208fd9183105f6001883c82d30cb4023800302d105ce6078c1f0a8230720b4c16900b105c6413816f8bfa47320b4c32100f201f43e987bd0f9a41ac37586c104be052e21e87fc828f01ec03c8f7700b1011e023880300063f2c3f18147094a1f720a3c05900fe01ec7a8873f0dde3f2c24b873b022641ac3e683210f6d037e7c9906a808f011c18d80031f96037c0a384a510ed051e41d807b00f24204193881281bf018402c40d18fee01e403e80d1028e30ac618857d0a7e30e2068c7f701a201e403e8c450afa037a0a3c0790a82150c62e857d17e9034603f807918b230ca023c047103e000c4288061064221f2030c07b00fa3d8a023c04700062142023c07b00f217b403088330c461df4840869d0d8a1c8c44a816b008e4862030c07b00fa0c7c7b1887c808f0e6403f807900fa4194457840107722232022c04522d22442022d16900620aa42fb851f0c1a4074321806104d60502018c2a900620ce47ba40318bce13dc67d895080470c840d740098ade052a000c31b087a0c9c0228cf7057a0c9476183d90c9a3c741ee800902d217cc09480311936325c0008ca504ae49d200bc017004501161e081e71d8500f631186170db2051c87c92688023160c5a28586801f20d402c4009846608ec022822700063f2c1ae8327063649b41928dc302de05c410d8047052e08941108f650c9a034401880090022003c0008c97195600f46464171864a0c6c6e18327008a0894113800304423f2c1ae81cb0a26034632681710002096464d8c9701a21aca0b8c03107b211fa0b7c217008a49b402383250636370c1128227000608840b7404788fe011c6e6416f9dda0c94193864d1f9600c412c83251f962ffa022c04500060c9c7cc83d9021905a623f80450219059e6d88e41219a11e20b2c4291bb9058e41a8a7a82c327340898b6882bb18fc11b4155a336377a0a5c0031201051e794856f06d9050e574925b16cd0506108897b12e615bc4be4133917623740d988e4815717ac7dd82030ca60e12024c0ab00922494016892f011a02b449040ab825a02ac7e5891c8157241c0248925005a24bc00180590bda445a024c12d094e3f2c024843d1255012609691a3125200b4497891d00921964483402d805a2494882812c809317b402e402d81562304278802d025a04cc48e81c303660122099ce1d025902ae0968619125602ac494812d005a04cc48f83270d1e0cb448e8003124e236c02c82a303de14aa099c0ab125204b4099919f124104ce01687530932249c28785330732119c349872b07c2194c8fc8f8e8157495c096402d825a02ac00180590bda02b476b88a30c42241c494892f0602247400390d312463ea40858315005a31d2055c133124e2484096800300b202ac4958619125e241c16385fd087a24942f5844909323e3439387790a42119a055c133124e24840968569125241648d18141125e1cd42d5815901560f520a0c12d1252468c04689248267000c02c803b120d04b64968133125604b42b78907124e3d940018d0303d2016479f8bbe8267048c497892d0266249c2358007087a436c4924133887a24b47b281e90326241c097cbbf00b904b64968f4f024724b400180590246249c2f3818b120d04ae2f3818a824f3d946fa90e6824724b42fa800300b2048c0c98ce2824717d40028923089a01642f38907058e37143218e090a4644ba086c55108fd036e6fe87a50dfa382436f833b22620d8c15280da820f2f1463a40998b3a026201fc187007d02e605c82be81ff17d409140fd89be1f4207bc5d906ad03c63ba83c481df180c09740e78bda335a072c6bd070208f46d040e3817a44b2070c5ed2299036e16390c120e6447c5a684190312336204ac0951ec9032609e81691f3d02be2d5902d0566091c25840998c0e43d4874408f8ada01ce30987830f121af432980719b4206448b74037a0e210ac7d34035a0ba07bc15182630bda1b4c1708167208100b636785412359001626c8063000a00b425380ae800b026400180e1011e00b40578c7309b20c0c01a82972316086c00d8029240210f41eb83dd07a20cfc855800501920cb401840358006026418180e1005a023c05784d900e2) (ReplayFast.packedGroup 6 0x4044694057927e007c1b1404f815a03b2023c2eb002e013c023812904d235f2023c2eb076604a2005c0d10f06011c030800b00ee17dc6d686130ada1fdc03c807b00ae0acc68190bd010a3efa02bc05700f601e48dd883680af011c06f807701a21e0c2fb861300f63d940f48079001601843d2833b2182162c2de8bf317ca015a03dc0790016011c06f807701a21e0c2fb86130ada1fdc2b780610f4a20bc159922321fa22ca03cc00b008e037c03b80d10f0617dc309856d0fee15bc37e82a3234e0d8419780790f6222ca03cc04701be034437e807700160a8c1b0832f0f06469c03c807d04be1afc2fb86130ada1fdc09387b102e501de005806101be000c41c831f1f3a209a00ec43d0089002e005886d01a21e0c023843d0b36218a005c0d10f4a1e0c02380df06ba18342fb861300ee0cec86090730b16002c29e854100f60e046d1863f0039002e0688783008e36b436e800b014a028c2cb87650d56083c03fc48705e901ee02380d10f0617dc30986dd21c615048af814680ef011c06f80d10f060d7403b87f721c601fc03d88b3086e03260e982b50ba101ee030831f008e037c1ae814b00f6032441b414b81be0d740238173019310dc2e8407b80f63d9203fc04701a21e0c03b87f721c6000c456890123763d94418807b83d201fa03bc04701a21b7403b88b70006459c4808207076101de28a80df00c201dc13d8ceb0b4a20dc0b980c9116610f40ce81271152208c34c8f5680c3011c06f814b00c2215c06887830bee184c43f86fd00f60d84197816b10f6167c40880950fee438c43c416b808e037c0a5806110ae03443c185f70c2621fc1ae856d06ea1fda03dc0df008e0a6c0e9887b054615bc41491bb10f1018606887830dba011c06f807d00f617dc90786e50c26081c14d806102e6000c0e99167109a15b43fb407b800620e4835807d00f6380c0f486ef1eca2fbc433414b81a21e0c023814b1cea05ac03d807d01be011c2f890850b16034437e8e7b053616f42e4886c82d701ec03e80df008e17c484280d10f061b7400580a50146483c372818d1ce9052e023860d0259051e001884881bf011c06f846b028e1fc203fc07900fa01fa0a3c0470296051c30985370296051c023861509361f720a5c5f5008d051e3c28799008d037e0be885900f201f406f882b0192221409386bf017a098206fc2d910b2011c06f812b1109037e02388590bee037c443856f0c261e0c35c831f02e9037e21e804701be02f4022888481bf05f406f881500f601f4701832110e9037e06f815f008e06bc347888481bf037c21e888281bf011c0af809b03d2000c41e849d008e2efc42c40d18c9e011e023817080af000c412404780ae011c3de405780ae000c0b580590fd217b47da40578f8e200c03c807b00ba05ac03e814b04be1b0c34d8f770fba015c3fb84a30d7636cc81b88a31011032603c807d22c501fe76590f8808f034403f80df0006051c023881910362034257873f0dde41ac18f8812808f037c3f180470fa603240a388030fd201ec03f8f5703661a5c34d87370e063db425941479006032430280df00ee01ec03f814709461ac4264816f0e7e12cc3f1416f8192000c18f86ef005a41ac02c414780f601fc0a386990d2e37d439b8f6f0006037c0688819108222440898c7510bd051e00180d10f6e051c3ee40c99012037c3f1816f00f601fc25b873f0dde1134023807d06520c7c0ba80c9009105d641e906b10e905be0ba873d02dd05d606f80d102ea20620b7c6ed063e05ba0bac07b00fe12da06fc0df063e01220b5c0d10f6d037e06880df0006018440640df82d6200c0ba817702f622a47e0810b01be0ca4429417b800a1fa20bbc17500f601e40bb8003000a01647b5895082ef05ac03d8079113205dc376869b1eee05ca0bbc16b20d605ca0bac1711eae1a5c35a906b00b905ce001885282d705ac068831f02e205cc409816f0dde173a0b9c07b00fa3d5c34b86b51f3e1f320b8c0470fa505ae40180d1008e01ec03c8171102a220c18f832910ea20f483586ed0d363ddc0b5888082e30c7c40180d102e2204c4928329107617b403d80790efa420434d887702d705ac0858fc082e301ec03e8f9f0d6a3f2402e416f81a2011c03d807d10263e7c40a416989323e32068c803008e05a419080d102f601ec03f807906a605bc0b8887f10ae0cec0b9417182f603440b7835300f601fc03c817110e20cc40b9cd1502ea31420b8c17b01a205bc1a9807f066a2ed403d807d1f8d05be03d88751112220c42c81770dde1eac58040d180f60344264817302de21d442c81770dce2bba0b7c00302e60344264807b00fa05c441d816f107105c619680d1099205cc0b887cd00f601f48e68e030bf217f40f481ef0fee3bb4433417180f601f40b8882882e705ec40440d182f620243e6817b02e601f4068807b0bf6473403e835310b20cf46b3417383061fdc068817b065a05cc675818682e70cb40bd80d103061fdc0b984cf00f601e403e8889106e21fc18686eb0d82097c67588b682e705ec1968173099e189c0c0418382f60cb40c18181099e20220c1c53d23d203440bd818f030601f46b1853f1ad1063e0bd83528307189c0b9c88910fe0cc443840d1865a05cc2bf857d1b861e7c6e191e901a105ce0ba81830afa060c1968dc300f6)))) (q (q (q (ReplayFast.packedGroup 6 0x14c8eb40c9a1ca03c203ed0c120e6106419d82c70e0a1b6432b836106c643e45a680d7031201f2000c301000102e623183fc81430dd416a8b34812b167c7cd8095241a0e5478e83b90c920c2490682ab1fb20a4482980df1e2502560018309012a3d943078128812b48341ca859f241a143c3df8f650a66028404a81d30402101420d89b11b6e069402940a189d214ca005c00b01b50036005800c812f002c07a409380161912047c00b053901f60058cd880f3002c3c8406b95be2cc2030c6250059010649a81b312b900b6016896312ce00b4020800300d6186452b8b7b00c22d5421e8b7500f210dc59e82cb0736280424c81ef07d901e630c8003205616944be8a5715da14248ea85ff00f1018630c902b0b4a25f42cf84370f96074c21984e9169210e46d180ad012608bc1ef404180c2010403dc43705610186020831b15d601847b2846b16f101860018bc714a90106001806100f6032452a8aeb00822de403e81e903de026c19689fe80fb39bc1ba8b7e80f71a3c03e406180c201ec03ec43705522de203dc68f00c30c7c2e88962805b01ec8dd896700f600b403e8061011e259c04b856f0bea051204bc0650141023e022916916dd01f68dd846b12bd00b64b3802d12c901ee4b3802d00f601f458b808f012e280415180030efe0e0411e8f6503d20972052c50f1e3a1a2c6594097962e025c2878efd1e3a1a2c5f440978af6280411e82a300061dfc2e5408f805a28040308b7b206a2ad203ec96700f60184471808f00fa00545888aaf0b56025c2b68b7680fb3d940f4850f1e3a16ac345811d047a01f2047c015011e2c4455782a3012e15b45bb80a3a2ce081c08c8f2122bd025e2fb82a30b89023e7b2850f1f1e0e040f4868b169208f4850807d80fa2a1c55885f5011d01f60938c790d7e15b46d08b1280f7259c030802d0636259c03d8f6503ea3c742878075075e04fa03dc96700fa2dec4b380970ada01ec5bb40a196ee15b404bc643155d01f62358ab5058e28040f78bc912fa01ee30485ab22ce18e492683471b850186001802d14ae01ec001856f0ada01845288a53217a18240a7407b805a000c52b85f5000600b430b8a5680c3000c2b685ab14a500b68cf86051c3624d400180590c0a440c4518497000617b4030802d129e25744878c83066201dc7f8832d11c50186030832100ef23e446440619f72253a02bc557043501462f3803c806b107c172401f803e24fc01a800300b220d418d812c806b07a47b2801f127e000c192854a803f000c02c85ed00a2252c02b812d00c2260400f80351eca07a418f88eb05461aa403d403592fa000c02c85ed130225dc6f2831f0a95007e00f805100ae04b40308981000601642f686230d8a00d44bb80770a2a2d247b28efd014207a411e8da111d500d628a800300b2007c02880611302015c096807716920284475803500f70c844694077801614f400180590bda42844c280db1231018602b812d003e000c02c85ed00c2491413d88eb1c1237d403b807b12ed01de274887280c325f402b812d063e007c028806111d6000c02c85ed129638243a789770a9617342dc83990736042c4ac80ad08fd0186475894b000601642f6850f1eca14cc0f48399072e00dc30788d280af000c02c80a3106a152c03b80571302018415a81d3130901de0018059014620d42a58bcb0006028c00f805912ee25945f7813d02023d8c17f898480af16ec001805900a2252c05189771d06042c2f68e090e9e1df44be814119ba198c1cc8959019e11fa028c00300b2015c024883500ae012402881e90862007c4b288d3027a000c02c82c9182a0c2c0858b910dde3e5403b405180ae10dc218800300b20d742f6832d00a223aa02bc32100ae256400180590bda0c7c475851b12ee188c36c807ba1f6246202bc8d30006016402b8977221a01f202bc00300b2044c1ed401f86ba000c02c8057130a00144b780b90246007c4ac80d1064212a403d401f803e025c4bb8451015a494a00fc01f12b2015c4c2800512de0d740018059039a12a403d8057130a02e4052401f80ae261405c8123012e25dc18f88eb01be260415180ad226e015c4c280b9024600141ae800300b20c8448c801f06cd037e184920d06220aaa068c005039902e604b89770147000c0208058812f015c4c2800512de000c02c85ed0146252c04b87f912b1025e02b8985000601642288097015a11e40858e83014b0c840914097815a234c0518057130a00144b7800300b23ea40858f67216a025c18f8e830091028e05180ad1f89028e02b8985000a25bc001805906ba256438081cd095225f422485090bfe01e4091832100f7234c0e18129211501e62f68eb280af01e4096831f00ae260447582a300f60d8419d891880f7000c8cb805880af01e4096800300b20d742f68437129601ec21e896f014623ac31187050d3a0c844698097003e015c7aa816d065e04ec5c8845100a6131a051c079063e04b203dc079025a01ec03ec31f11d501ee4bb800300b207bc03d90f9123101ee001905b00b101e6312800300b20d74030807900f6260403e854b106901f6182880522760a3c00c802b0292116423d91ed0a1e014c8e980b9056d01ee475800300b20a8c70981e91eca152a03cc00300b217b417488d280ef2fbc4bb4061800601642f68623065a) (ReplayFast.packedGroup 6 0x4c49a40719eca257a009c07f0026027403881fb013501c6347809c8027004c04e800300ee1dfc70487771bea1c8478e8f650a1e0e641d783a703d2004411e807121f226442018a388027000c00989d113be261c50a89f48027027400989670a6e425a04ec1af12bd01fe00f80779f961294253802d0c4a1394001807702520c044ae84cf194d01c64d189df20e22a5a002c00500df06bc49c404f800628c2002c5f7000a013c30b81af0ada10dc4ba404f809e026c03780710b3e40ac18f820d03a617646b54071800a06bc2fb85e724ca39da037c09b03d2183400180050a7a179c037807100fe43cc021407f813607a400181af0bee184c63c878313a628f448086bd0546045a037c5d1009f06bc0378978800b01bc0d78005139201fc0018a671ebe2d8c828804e80ff06bc03780050bce026c0f4800321e6299a03dc00314cd0016037807b05ae0f848508003035e001403f8995138236e42cd8bbf0f0607a439c809b095e0fbc016407f80fe2d62002c005086a2d2203fc1b305f501ee0d7897280df17dc2f38e7700f61834037807f0536027405082070b92162c04f828881430b1c14d833b212a1ca204ec1af00f6000c037807f05363394531407f8b760cec0d785f71f5600e48d386ff0f0a1b7c6d6809d050601fa04ec4190b2e1d943ad857080df179c898833b00de06bc4ba407b813a0cec03d81af087a25d204ec5f7035e0274321409f83d20ea204ec33b013a026c0f4812f013e1f7c42d86ff0df61b7c6d9862b0a8201fa04fc003223e2e0a04ec33b00f63c448648437023d021636786d11b661bf46fb862a80fb384c2de8d6080f715b41aa407592a2424c02c406f8b7a0c8a036c4651d0501a6503856f14210196563858d1585014e19d82c708920b7436786d702621cb4234404d9bfa188c3d2807c808f17a46fe87a50dba17e4284904b1f2e122c83940318006179c0c58058801717b432c800a804f0144013806f009a011c00181af00622294034859f041900c60138013009a01440d7806f1dd600c4029806d00ca127c57c8b5f137a3e24151831f13ed01c60d789a7138a31e44ca406d804e01440d7806f024101a60d7805912a22ae45c489c1170e044c2b68f3a804f3d940f4806d004e01a2036c06f00da458480e406d9d3a3c72013c027049e0144023850f08b601b40fa809a804f143c02387bf004e0e0477e85b1013a0e541698c6d0149009e2fa805104961834026850f0bce3d940f485330d160e6480e8fbf004e00dc584406f808e056c16785ab0b12004c77690bd10e6075c0a783b701422182028c32100630134018806f0bea0142037cf651eea07a4034c04d00060d6c41a8a4480cb183403292090ada2e22032c60d093e050c0ff4053808e08c2026c04d065a17d4032917d00a61efc2878003000a011c80e84971eca3c743588075244e1a2c83c406586420132029c0530026011c00189330bea019455289f716be291c151880f0c1a014c051814280cb014c00186171e1615bc480903513f5014e02385a7000a167c21d86370872137c2218440809b06bc0fe868f009a014c03285c1000610f4480850f013607a42f38f1d0ada02141cc89d5147e00dc4cb4065835e026c0f480030026179c4e98a31132a28f4354829b0546074c480405380ca126c0294065835e026c0f485e700ca43cc55240658026026c0f4804d000a179c21e81351e3a021408e823d0c463824362812713f215b455440539c0a026a026c005008e013418b85a72056167c31b84df01fa10ec06080b31ab901368dd80130c1a01940a081af09a9011e023804d093601a4023404d80de18140298aab00060134525405380f600ac037843d000a000c3028be70c1217bc009893300a63d940f480711e3a047411e8e090eee37d436089f90ada36a4480405380a601ba038c6130f061e2435e8653026a273c038890080f701bc2ec902280df00ac00280030c0a2f9c30485ef00de25f48ea8a4b155642dc5b0406f8bde185c01586090c0a10f40a1402b808e00ac034c0030c0a2f9c7ad404d97ce062a023c605003d00ae30281cc804f0ce40f94013808e46ec023868f004e011c00980031eca0c6c28780750e320f1c6f0844b1d2d009e023804d004e00ac147404d808e01a4009831b1d2e011c0348f6500263fe40eb829306920132034c04700a7176434540519cd64072026c0f70c79011e1938047087a013404d81e903ca17d40018050809b10d4023c07b002605642358eeb0575004e002801308d600ce7888f748027004c7ba80050371004e7b2831b226a319c2288005000600cc7d48fc3075614c400983272252049415c804701ba0fcc3178633055a0e041bd81c1169500ce24b8068804306741dd401980061864019843d0aaa00cc0d481a7034602dc89d843d08e61a3c14784e500a600640158457237e04a401091eb22fd00fe05c8d10806700cc01f82291ec900fe30e85d90a660f5c31040339e3a0f5c30d85d9214e228c3df8faf1f96000c21b84731caa0a3c067814d00660c8409440338c36176429991bb009a18842ee85db1f5e08b40f488a31f96000c2e4858b0c1a10f428f85bb0212394c09c90f1013e470c06885a1006615dc24c8d9e80671d743b086a50cca00cc5eb8bb9007e2f32019c03300dd034662a8bdd0e5e3662067d1bb06a6)) (q (ReplayFast.packedGroup 6 0x1c88a4021807a0084252803f0bd215a44518fcb15762a34566800314423f246d984cf1ce242b44f48321135100fe25288a3004216ec01e83b315822ae456380650006038410a4021807a0f2c1cc83d900720f5c1d988a31f9600842f48569007e2cb45c68b51000629b402089e915fa3a0c8128eef0fb6219408581ad02761f044e64043806611e2020cb2d06420c7c4e68a0d03de022c2d7403f8ad217a445185bb1f9600e43f28e7f06b202ec2fe803f0b1e16f42c88043160a01044f48321063e26cc43589ee8083010472f40438676010483987a70f561b7c382804306ca017489680791f2d010e5ee8d1d17a9010626486f5058100fe2b488a30b763f2c3f28e7f06b2157c01f8379008900fe2b485e9058e00fc19d828922921ca46c88be103d607c414f8e80807f3f2c8a68b1c8043228c2dd8fcb00721f9473f8359004217b401f8b1b16522eec591403f8bda228c01f804d172d00fe01c88a30b7639fc2af87e51f960d6416389790b1a0cec3948207007d00862dd855f009e000c03d8a6306760104010811b053642aa020c03f067601ea01ec03d000a01040214045800628ca021d1050006012a020c0050bda02fc0858564807b0ecc21e8915122615a448b403788362ea200ac0330029004e2628012806b131c009403187de004a015c1510025009e0a98012804317e4010402385d60552000c0030001007e14b8056803b2b743318ad480230074008831f03a6007c1a785c70c7a02dc10685dd0162030c01a831b0632002401580950bb6159c0118003049e14440ae4023803e0d3c05b800903a6171c106863d09c61f2c27483dd0bb611dc015401f803e16a42ec90a6803f074c3e580eb1b6900763e2801d003e1764118401f80aa0efc02a902b049a007c75e84e31ca9007e02a824d0052167c2c08437003e18cc25c9014803f00247be802b20a62eb41939002803b1f1417640118022368c02a85d90a3a1562008d02b0b4900268828005803e0044002803701350016002843d008100160f48041007a0044011801d001200c400280391572174424e8026808300c400e80390022026c0f4803d0046002400285e700de269c56189e31e562a6a01ec31f0022008c01b809b03f600140f480030012058c50f403780720072019c451002500461968031001200cc21e83210046002400180310c1a00dc0088a27120200f403d83750086135201ec0090006274c2f38dd68023007401884a1064200f40088012807b007400484511f52042c7718e8314f5004600e80390062008c00483210c1a179c2558e091bea18fc86c8a8b021607a440b8c850bea176c2ef85e308aa114c1da8617002202ec0a08dc306d214641e78236806f008c00489388063340c00e402780123e943d0807a80470c9c00e80230bea00e493683251c5e000c250809b03d23c0410281d5072204340ed84790bb6000c2f3843d0796158c01e4023803a340c020401d803a46ec022401d808a00c40228f6503d201743d08a5922fa0114013801d00ba04ac556401d803a24cc18d805d008a0074499832700063d940f48c3b00450076022850f0be210f402e85e7003a3d943478f1d03d20e6455489dd152a01cc01b807d13420c8453a401d866e017421e812706761ba43d390c120e6162c26483811f1e08f46d28f6503d207d400e8f1d15ce03242744045801207f2011d0f91ce6029a00ec5f121f2021463c4009835e0cb400440158982004a004c46b008a0074004801503de008c10c8c3b05b5018682980128013007400485c0808b011400e851f00ee01842b7806900e22792030c0450c2e17c42fb89e6808b011400e8061004d01de0d7800906560bba038c02d206a27c2030c51f0006016403090af002a16dc797406191b2207447440519bfa188c41a86fd0dde34da023c2a3015500e63a0801f0bce000c02390bd0a6e00e407f84971ec1011e21a8041003d00e601c83ad08ee03b408685df077900e621a8038808301140194039803e01140488032801f003c02440218b1a1b1a009c013064e24d4010805c805b17b403f4021805a010403088e303de00e4010809912c2011c487404180c2238c010895f00e2243c00c81e908da258a01cc96308da243a010c02d0072004c028807704a600840018a51008210f45b74041802600e400f804100ee094c010805116222abc19d85b480ef004c19680510072004c01089fc80a3007c00e80398082007c001803900a22c545bc8a5500c227fc0f78ab3005a30148874051803e014484b802c80c30cb40094051803e00e42b78aaf000629440208061162100e60018041003e179c01c809d145900e601c8ab30072007c009808f1eca07a403b80510a6e04d400f40779eca07a401c808f12ce027c1518e1300ee29da04fd1bb13bd023e0018a1a807300b400f80132376000c0af833b0072227c52a89ff024e038c37f87a705420d8c86090730312106404786a5017a33145df84f30ab500e619d801f0bee46ec001809f01c6274471980391eca1bf42c581e901c9027e00f91bb00060a8c4e881271eca1e9c0f490c10b7a31e203bc3210025010619380128043143c01040138026258c21e80408027000c0098059126a243c030c06100ed02760c58a8680ef002c4b3404180c2232448780130082259c03b91c30fbd01fe023804c80ef) (ReplayFast.packedGroup 6 0x6ac1888586802f001c18e8007015a0c7c059803708f2340c13483a3002e36dc00f8234803700dc056847701e602cc2ec80bf0072111474d8580802b02b401b8e4108ee0e9423c80f9010600bc059800101e61764003824f0b0d000601b8007009a00040308015004e00ac8f480ad00720f7c1da80bf1af60bf40e88e7f00350006034803d006e01340118007063a00fc01a91e900ca13b405481a71a0602b41ef8e4108f20e9401280fb021615f46d180590002038c65e89148003008c0038c6b01a2000428486d4807f001c015806509d900f61908006806f176c06040338092013c474402191b23ecc80b82a30ca61d0c065400780ca001a00ec0ad07b20072003c0070041008e05680370039008605280ad020602b405985db08ee0f2c01f80cc803b008c23b400d801a163448b801d00060034312858b003212d401985091cb2015c025401d801a162c01080330bd2007429e86250866172421e829b008200946fe82030e86189c07084f509322432012c0ad00aa0092019c01912250086006858d122d0076045800d801a000c312804a801b008400e85490a82003428482c70bda17e401e862705e600cc3bc8731092900f616385f9202e1b743d282f9007a122c316403d801a14242f68eae804300b4006401d858e17b42a78051001a142416385ed0b1a17e43128021007a0cf402d8437006606c43a5801d014e03042ed8042803b14f4331801d063e0212021c0ad08ee0e642274033889a112405380ad008600cc766805f1b3a120c66d405f891a120466f403d8bf20bdc36e86e10cae1de43ac87ab0a9a39c4246844d0892120401e80a719be3b340214021801a142416385ed0bf2017c17b86dd0ef2111c0108449014d008629e80ad004211da02fc0510b1a18942c5805b096a022202dc087063e01aa028d035001b003404f800d0b1a006404d400d858e17b42fc805f0a8a018c7cb88550ec600342458faa801b01442fc859300be21546fa90f903da016c2a2820900c63e5c16385ed0ec60cec6ff8185012e0032031c5ed1c89017e16385ed0a9d01462c6858b00a2006425a88e680a325d48dd88e8806f00dc23c80238bb602ca007c023001d0106117800e806f00dc07480c700be018201bc3a5007200dc05985d902f2033c05f8041014610f434340418162010406180a2808302c4061832d00fe000c02880ad070e125c0d680050082018c26481110e3d010600180ad070e125c70a8003008200f2028c00f00ce01fa020c09500b217ac020896d001625c2020cabd2082278201ec0b5015a2542014c20b04f21ca2012c03f07bd003e0128029007a01c402880ad03d2006403b8003001e01cc02c806f0b72044c020400f807a07a40018321001d00f67b28029804a039c03880e50052026448840298006016402885fb070e125c1638029007a023c075c509012a029c22487791f1900a60018059013e25a4267802881cf02b402840e58006016402880ad00ee03944ad8979123611243008d2a81cb01dc038897e813302344864029858e0cec8ca8fab026e0412012c0b500a1006e00d802500520bf41278f7080e717ac2f6807280ab0f2476f845308ed00060008054803b000400e400581320012071c0011cc5006600c800480d70004035406780ce0012057c005000202ba070c0010b41037e0008f1481bb00041f840db8002354a069c0011e9903460008dbe819f00045f5405f8002017a065cc3f0009001e00080068193373c00240c7800221a2061d1030009030670c8004817f228c00240bd80023a1205dcfaf000902e676b8004816f37c400240b5894e0012059c61b000902c630380048157181400240a7800224ca052c00106a5028e00081c281430004498409f800224e204ec0011185026e000893c812b000449b409180022502047c0011275022e00089088113000446e4087800227c2042c00113d90206251800480ff3b54002407da2a64384486407b800239e203cc041118d01ce020898e80d3031405a80c7083e01a2019c005006611dc1d28ed502ca47a400a4065a33e001202ec0bf00090106020805d000224cc4a886f712190176001805900020014020895b126625440d980e6808300148828041155a000c52682c71dc2378a020c001000a24cc020801900ba243401689528083000c02c8957121a0004005893280030014180807900820c9c02e85ed0002232c84f89108003001403c832700060194039807700ba3f2c24b844900023b8448d897f11aa3f34163872505be07a40d88f6512f10006002807900e60c9c7e584970006019400084eb1f710006000805d0bda2eea03cc00100ca0104039807700ba17b44a889551776256a000c00100ca255c020832700ba000c0328bfd122e42744b6401f803e172203bc73500090006000800480e74164002407187820012037c8cf11a223545dd88ca80db132c4b640699b6a0052032c005094a3f2a02bc8d903de244a02ac31f064204ca028c62100090136041804c809f17b4028401380260f841ff87a3011201b4162817e809b021c01a404581f2055a020c0d3000900fe010800507ae3b52010c005004211bc00180cb0216020201ec003005a0162010c021122e00f41ec83011d8500f600c8913007a244400885e91c3217bc01f891b121222fc26790ac807f004419085e91236))) (q (q (ReplayFast.packedGroup 5 0xc00380090026000400d800f00060164005801d03d2447c46c890d054642447098017117d00767b280088017006c0078003003a000402c832d001649aa00ec009000601640fd80bb065a125c87080148037002400180590076245a009c0590076246a007c0010006002469a80590316022a004c001000634d402c800f013e0024044862303de3eb4045400f801e00261968008801f003c00480070006004c00bc3210091004e02c883500ae002c02788ec801f001c00180591306245c4ba802d01350026001800f0012001c000801500b2044c094801312f2027c0298912802700540898651086a028c84891530a4e022c48881b3190d003e468800711aa02740018059001622fa004c015000601640038009013a22fc46a800b11a1002600080031a6a0164328811321c2117c70491531bf6244c1b9890a800f000405f84970006016400b8013002a4384089926b058e180c224800f118a007460480070002000c05f8009092e016400a801b21c2044c03a80ab008e22ea00ec001002a000c02c8113001201d405f849707361d4c1f688cf03de02bc8f7400f800202fc00980150006016424b90e1022611249358603058e003c3478c0900620b5c18788ce8037000400a808b012a034c84e4013817e125c009810b0002000c03e80588027000400180bf1a6a016424b832100920b2400980a70116180c224801b014244ac41a91111b8a419c04f401b800601641968089106a07a40f78553013d004e00080bf0642012400180171a6a016424b8013065a006c19886031fe22384224800111c220d4825911103d214942a988e680370b2446c8e11106a332448940138002005c05f800f064201240018d3500b2125c004801312220cb4010401386623fc4196800111ca237c4708e1f0efa3bbc26487230276004a00bc00100060164004895712da245c84e8bfd0136245c0018059065a0c84019400f817e125c004800f00da03544b6400f817e125c004800f01b20252007c001000602fc69a8059092e002400789511222041c03a832d064223943f38048802b000403c400f8002000c05f84971a6a36ea003d08d20460e645f640018172000406485dd0102008c5c785050012001c21e8015001e02f434280030642059c18c4015800210fc21e80b7000e0c7c06e400f9a06008c0008081006e11dc1ec80c90bba02dc02e8505000e000c7b4803d02ce09a400782351fee0782000c01d006e02b423c8001000e005406284330642011405680bf0166036c2ee803708ee001c18f831900f6174c7fb4015804602b401b847901663b3423b800101e602fc0ec85d9000e005400d8321002e) (ReplayFast.packedGroup 3 0x10f44b8400d8002001c009800f0022003402c40158002004c00780070022016400c800d814e256c00a800d051207bc19688e0803300040038601058e00442f68019012210f4075401988921424300801708920b1c00885d7073610dc4a64017801a1e6c8d24013801e001c008800900b2004c0008601058e254c4bc809f0fda037c006914921821ca401484490f4a1e9c3d582090f361b4436f87330e0a142c2a38c7501de0d8c2488115021e035c26b8092802700040038953093210f44b4400f801e0004486400f800e10f400380590bda003c6fe81691221003e008891a800b0014003400b887a001a004c019000f)) (q (ReplayFast.packedGroup 2 0x44004800121c1002602c8009001e0cb450681ef106a0c8457e40098012003c5cb4007802e001c21e8014802f125c05f4015892e01fc008849917190036001800c800300040b0401380022552008c00116d1003e0088006801b0054009850900b2003c003800d0892126400c8017087a025200cc0070022) (ReplayFast.packedGroup 0 0xa002c006800112d602340094001801a000c02c8007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26527 : (runProg 6 (evenMask 217) (s26527,get4 s26527 0) p26527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s26527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4042 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),Z5290,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6897,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4431,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5429 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2191 43),Z7073,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R (R Z4796 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),Z5586,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2489 104),Z7332,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3617⟩,⟨⟨Z705,(R (R Z4901 u12 12) u76 76),Z705,Z705⟩,⟨(R u1 Z1669 1),Z5831,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7753 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),(R Z5322 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6934,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R Z5463 u91 91),Z1196,Z1196⟩,⟨(R u100 Z2279 100),(R Z7129 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3470⟩,⟨⟨Z485,(R (R Z4816 u12 12) u76 76),Z485,Z485⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5637,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2563,(R Z7421 u116 116),Z2563,Z2563⟩,Z3675⟩,⟨⟨(R u71 Z745 71),(R Z4956 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u36 36),Z5867,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u117 Z2854 117),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4283,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6976,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3317⟩,⟨⟨(R u71 Z329 71),(R (R Z4737 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R Z5494 u91 91),Z1228,Z1228⟩,⟨(R (R Z2342 u110 110) u125 125),Z7223,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3531⟩,⟨⟨Z621,(R (R Z4837 u12 12) u76 76),Z621,Z621⟩,⟨Z1577,Z5733,Z1577,Z1577⟩,⟨Z2620,Z7587,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R Z806 u76 76),Z5036,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,(R (R Z2900 u54 54) u64 64),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5402,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2140,(R Z7036 u116 116),Z2140,Z2140⟩,Z3355⟩,⟨⟨(R u71 Z365 71),(R (R Z4774 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5519,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2441,(R Z7290 u116 116),Z2441,Z2441⟩,Z3577⟩,⟨⟨Z653,(R (R Z4878 u12 12) u76 76),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5777,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z7639,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3800⟩,⟨⟨(R u65 Z853 65),(R Z5215 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6855,Z1871,Z1871⟩,(R u121 Z2962 121),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4047 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z5304,Z932,Z932⟩,⟨(R u104 Z1963 104),Z6901,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3055 121)⟩,⟨⟨Z247,Z4467,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5436 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2198 43),Z7083,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3427⟩,⟨⟨Z436,(R (R (R Z4800 u12 12) u76 76) u91 91),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z5611,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7336,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5840,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7772,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),Z5339,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2021 71),Z6955,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4671,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5470 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7135 u28 28) u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3500⟩,⟨⟨(R Z489 u76 76),(R (R Z4821 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5642,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2581 u54 54),(R Z7459 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3710⟩,⟨⟨(R u71 Z751 71),(R Z4961 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6041,Z1743,Z1743⟩,Z2860,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4291,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),Z5379,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6988,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3322⟩,⟨⟨(R u71 Z333 71),(R (R Z4743 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5500 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z7253 u28 28),Z2401,Z2401⟩,Z3546⟩,⟨⟨Z632,(R (R Z4856 u12 12) u76 76),Z632,Z632⟩,⟨Z1588,Z5740,Z1588,Z1588⟩,⟨Z2632,(R Z7591 u28 28),Z2632,Z2632⟩,Z3763⟩,⟨⟨(R Z810 u76 76),Z5046,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u107 107),Z6761,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4350 u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u94 Z1107 94),Z5409,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2159 u46 46),(R Z7043 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4781 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u94 Z1326 94),Z5550,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2450 u107 107),Z7296,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3593⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4883 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1633 94),Z5782,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2667,(R Z7658 u116 116),Z2667,Z2667⟩,Z3824⟩,⟨⟨Z864,Z5222,Z864,Z864⟩,⟨(R Z1894 u53 53),Z6884,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5311,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3092 u64 64)⟩,⟨⟨Z270,Z4559,Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z5441 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2210 43),(R Z7097 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3445⟩,⟨⟨Z458,(R (R (R Z4806 u12 12) u76 76) u91 91),Z458,Z458⟩,⟨(R u94 Z1475 94),Z5626,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2541 121),(R Z7343 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u7 Z722 7),Z4944,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5852,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2834,Z7781,Z2834,Z2834⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4243,Z35,Z35⟩,⟨(R u84 Z1017 84),Z5346,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6964,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3255⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5483 u91 91),Z1217,Z1217⟩,⟨(R (R Z2318 u46 46) u61 61),Z7176,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R Z514 u12 12),(R (R Z4827 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,Z5651,Z1554,Z1554⟩,⟨Z2596,(R Z7488 u116 116),Z2596,Z2596⟩,Z3718⟩,⟨⟨Z772,Z4978,Z772,Z772⟩,⟨(R u100 Z1751 100),(R Z6341 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u117 Z2865 117),(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4307,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5391,Z1070,Z1070⟩,⟨(R u121 Z2115 121),Z7003,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3333⟩,⟨⟨(R u7 Z337 7),(R (R Z4748 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z5507 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2408 43),Z7261,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3564⟩,⟨⟨Z641,(R (R Z4861 u12 12) u76 76),Z641,Z641⟩,⟨(R Z1600 u91 91),Z5746,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2652,(R Z7596 u28 28),Z2652,Z2652⟩,Z3780⟩,⟨⟨(R u1 Z823 1),Z5200,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6809,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u57 Z2945 57),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4367 u91 91),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1129,Z5416,Z1129,Z1129⟩,⟨Z2166,Z7055,Z2166,Z2166⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R (R Z4785 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5571,Z1355,Z1355⟩,⟨Z2454,Z7303,Z2454,Z2454⟩,Z3606⟩,⟨⟨Z680,(R (R Z4888 u12 12) u76 76),Z680,Z680⟩,⟨Z1640,Z5818,Z1640,Z1640⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7728 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3828⟩,⟨⟨Z884,Z5244,Z884,Z884⟩,⟨(R u117 Z1909 117),Z6888,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3019 57),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z5316 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1997 7),Z6926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3107⟩,⟨⟨Z297,Z4587,Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5457 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2243 43),Z7109,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3454⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1499 u125 125),Z5631,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),Z7377,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u71 Z736 71),Z4949,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨(R Z2849 u53 53),(R Z7794 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4255 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5365,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6970,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4732,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,(R Z5488 u91 91),Z1223,Z1223⟩,⟨Z2332,(R Z7192 u28 28),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4832 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1559,Z5715,Z1559,Z1559⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7522 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3735⟩,⟨⟨(R Z783 u12 12),Z5009,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1755,Z6715,Z1755,Z1755⟩,Z2876,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4319 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5397,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z7016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5514,Z1288,Z1288⟩,⟨Z2430,Z7275,Z2430,Z2430⟩,Z3570⟩,⟨⟨Z649,(R (R Z4866 u12 12) u76 76),Z649,Z649⟩,⟨(R Z1604 u91 91),Z5769,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2658,Z7604,Z2658,Z2658⟩,Z3789⟩,⟨⟨(R u65 Z845 65),(R Z5209 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6849,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 Z2955 121),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4399,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5424 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7059,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z4791 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5576,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7314,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u94 Z690 94),(R (R Z4893 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1649,Z5825,Z1649,Z1649⟩,⟨(R u117 Z2757 117),(R (R Z7739 u28 28) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3835⟩,⟨⟨Z899,Z5272,Z899,Z899⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,(R u57 Z3029 57),(R (R Z4032 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4043 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5298,Z910,Z910⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6898,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4443,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5432 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2193 43),Z7075,(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z3420⟩,⟨⟨(R u65 Z428 65),(R (R Z4797 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5601,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u104 Z2498 104),(R Z7333 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3618⟩,⟨⟨(R u7 Z707 7),(R (R Z4902 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5836,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7763 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),(R Z5324 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2016 71),(R Z6936 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4648,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z5466 u91 91),Z1197,Z1197⟩,⟨Z2280,(R Z7130 u28 28),Z2280,Z2280⟩,Z3471⟩,⟨⟨Z486,(R (R Z4818 u12 12) u76 76),Z486,Z486⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5638,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2564,(R Z7444 u28 28),Z2564,Z2564⟩,Z3677⟩,⟨⟨(R u71 Z746 71),(R Z4958 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),Z5868,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u117 Z2855 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4285,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),Z5372,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z2076 104),Z6978,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3318⟩,⟨⟨(R u71 Z330 71),(R (R Z4738 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R Z5496 u91 91),Z1232,Z1232⟩,⟨(R (R Z2344 u110 110) u125 125),Z7224,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3533⟩,⟨⟨Z623,(R (R Z4849 u12 12) u76 76),Z623,Z623⟩,⟨Z1578,Z5736,Z1578,Z1578⟩,⟨Z2623,(R Z7588 u28 28),Z2623,Z2623⟩,Z3759⟩,⟨⟨(R Z807 u76 76),Z5039,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1788 u36 36),(R Z6738 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5403,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2145,Z7037,Z2145,Z2145⟩,Z3357⟩,⟨⟨(R u71 Z366 71),(R (R Z4776 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1319 94),Z5541,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2443,Z7293,Z2443,Z2443⟩,Z3579⟩,⟨⟨Z654,(R (R Z4880 u12 12) u76 76),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5778,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z7653,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3818⟩,⟨⟨(R u65 Z854 65),(R Z5216 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z6866,Z1873,Z1873⟩,(R u121 Z2963 121),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4048 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨(R (R Z1975 u110 110) u118 118),Z6913,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨Z267,Z4516,Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5437 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2202 43),Z7084,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3428⟩,⟨⟨Z440,(R (R (R Z4802 u12 12) u76 76) u91 91),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z5612,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z7337,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R Z4937 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5842,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7778,Z2825,Z2825⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5341,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2022 71),Z6959,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4672,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R Z5471 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,(R Z7136 u28 28),Z2295,Z2295⟩,Z3501⟩,⟨⟨(R Z490 u76 76),(R (R Z4823 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5645,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2582 u54 54),Z7464,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3712⟩,⟨⟨Z754,(R Z4963 u91 91),Z754,Z754⟩,⟨Z1746,Z6065,Z1746,Z1746⟩,(R u117 Z2862 117),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4301,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),Z5380,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),(R Z6992 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨Z334,(R (R Z4744 u12 12) u76 76),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5501 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2402 43),(R Z7254 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3547⟩,⟨⟨Z635,(R (R Z4857 u12 12) u76 76),Z635,Z635⟩,⟨Z1589,Z5741,Z1589,Z1589⟩,⟨Z2635,(R Z7593 u28 28),Z2635,Z2635⟩,Z3775⟩,⟨⟨Z811,Z5048,Z811,Z811⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6764,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u57 Z2939 57),(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4352 u91 91),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u94 Z1113 94),Z5410,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2161 u46 46),Z7044,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3375⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4782 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1328,Z5563,Z1328,Z1328⟩,⟨Z2451,(R Z7297 u28 28),Z2451,Z2451⟩,Z3594⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4884 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1635 94),Z5786,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2668,(R Z7688 u28 28),Z2668,Z2668⟩,Z3825⟩,⟨⟨Z873,Z5234,Z873,Z873⟩,⟨(R Z1897 u53 53),Z6885,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4067,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5312,Z943,Z943⟩,⟨(R u7 Z1993 7),Z6921,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z294,Z4560,Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5442 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2212 43),Z7103,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3446⟩,⟨⟨Z459,(R (R (R Z4807 u12 12) u76 76) u91 91),Z459,Z459⟩,⟨(R u94 Z1481 94),Z5627,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2542 121),Z7347,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R u7 Z723 7),Z4945,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5854,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,Z7791,Z2842,Z2842⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5347,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6965,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3256⟩,⟨⟨(R u71 Z321 71),Z4691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R Z5485 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7178 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4828 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1555,Z5652,Z1555,Z1555⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7491 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3719⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨(R u100 Z1752 100),(R Z6409 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u117 Z2866 117),Z3967⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4311,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z7005,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨(R u7 Z339 7),(R (R Z4749 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5508 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2412 43),Z7262,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3566⟩,⟨⟨Z644,(R (R Z4862 u12 12) u76 76),Z644,Z644⟩,⟨(R Z1601 u91 91),Z5750,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2655,Z7598,Z2655,Z2655⟩,Z3782⟩,⟨⟨(R u1 Z827 1),Z5202,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6820,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u57 Z2946 57),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4368 u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1132 7),(R Z5420 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z7056,Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z4786 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨Z2461,Z7308,Z2461,Z2461⟩,Z3609⟩,⟨⟨(R u94 Z684 94),(R (R Z4889 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1643 94),Z5820,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7734 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3829⟩,⟨⟨(R u84 Z892 84),Z5246,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1911 117),Z6889,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3020 57),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z5319 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6928,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z298,Z4588,Z298,Z298⟩,⟨Z1182,(R Z5458 u91 91),Z1182,Z1182⟩,⟨(R u43 Z2245 43),(R Z7118 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3456⟩,⟨⟨Z473,(R (R (R Z4812 u12 12) u76 76) u91 91),Z473,Z473⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5632,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7386 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3665⟩,⟨⟨(R u71 Z739 71),(R Z4952 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5861,Z1729,Z1729⟩,⟨Z2850,(R Z7796 u116 116),Z2850,Z2850⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4259,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5366,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2070 104),Z6971,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R Z4734 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R Z5489 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,Z7199,Z2334,Z2334⟩,Z3527⟩,⟨⟨Z599,(R (R Z4833 u12 12) u76 76),Z599,Z599⟩,⟨Z1560,Z5716,Z1560,Z1560⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7535,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3737⟩,⟨⟨Z794,Z5011,Z794,Z794⟩,⟨Z1756,Z6716,Z1756,Z1756⟩,Z2878,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4328 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨(R Z2131 u107 107),(R Z7020 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3351⟩,⟨⟨(R u71 Z362 71),(R (R Z4770 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5515,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2431,(R Z7276 u116 116),Z2431,Z2431⟩,Z3572⟩,⟨⟨Z650,(R (R Z4867 u12 12) u76 76),Z650,Z650⟩,⟨(R Z1605 u91 91),Z5771,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2659,Z7615,Z2659,Z2659⟩,Z3795⟩,⟨⟨(R u65 Z847 65),(R Z5211 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),Z6852,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2956 121),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4411,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5425 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z7064,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R Z4792 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),Z5578,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7320,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3614⟩,⟨⟨(R u94 Z692 94),(R (R Z4895 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1657 u128 128),Z5826,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 Z2758 117),(R Z7750 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3837⟩,⟨⟨(R u84 Z903 84),Z5274,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z4038 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4044 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨(R u104 Z1951 104),(R Z6899 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5433 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2194 43),Z7078,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3422⟩,⟨⟨(R u65 Z430 65),(R (R Z4798 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5603,Z1447,Z1447⟩,⟨(R (R Z2503 u110 110) u128 128),Z7334,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),(R (R Z4903 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5837,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7766 u28 28) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4191,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R Z5326 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),Z6937,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211⟩,⟨⟨(R u7 Z310 7),Z4652,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1202,(R Z5467 u91 91),Z1202,Z1202⟩,⟨(R u100 Z2282 100),(R Z7133 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3472⟩,⟨⟨(R Z487 u76 76),(R (R Z4819 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5640,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2570,(R Z7446 u28 28),Z2570,Z2570⟩,Z3707⟩,⟨⟨(R u71 Z748 71),(R Z4959 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z5872,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2856,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4287,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),Z5375,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2080 104),(R Z6980 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3319⟩,⟨⟨(R u71 Z331 71),(R (R Z4740 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5497 u91 91),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),Z7244,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨Z625,(R (R Z4852 u12 12) u76 76),Z625,Z625⟩,⟨Z1579,Z5737,Z1579,Z1579⟩,⟨Z2626,(R Z7589 u28 28),Z2626,Z2626⟩,Z3760⟩,⟨⟨Z808,Z5042,Z808,Z808⟩,⟨(R u100 Z1794 100),Z6744,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4344 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5405,Z1103,Z1103⟩,⟨Z2151,Z7038,Z2151,Z2151⟩,Z3359⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4777 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u94 Z1320 94),Z5544,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2448 u107 107),Z7294,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3589⟩,⟨⟨Z657,(R (R Z4881 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),Z5780,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2664 u116 116),Z7656,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3821⟩,⟨⟨(R u65 Z856 65),(R Z5219 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6878,Z1876,Z1876⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z5306,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,Z6918,Z1977,Z1977⟩,Z3071⟩,⟨⟨Z268,Z4547,Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5438 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2204 43),(R Z7085 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3441⟩,⟨⟨Z447,(R (R (R Z4803 u12 12) u76 76) u91 91),Z447,Z447⟩,⟨(R (R Z1471 u30 30) u61 61),Z5614,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7341 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u7 Z719 7),Z4941,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5846,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2830,Z7779,Z2830,Z2830⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4227,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z5344,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z318 71),Z4683,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),(R Z5472 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,Z7141,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R Z492 u76 76),(R (R Z4824 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5646,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2585 u54 54),(R Z7472 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3713⟩,⟨⟨Z758,(R Z4965 u91 91),Z758,Z758⟩,⟨(R u100 Z1749 100),Z6245,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u117 Z2863 117),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4303,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),Z5381,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7001,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3326⟩,⟨⟨(R u7 Z335 7),(R (R Z4745 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R Z5502 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,(R (R Z7255 u28 28) u116 116),Z2404,Z2404⟩,Z3550⟩,⟨⟨Z637,(R (R Z4858 u12 12) u76 76),Z637,Z637⟩,⟨Z1594,Z5744,Z1594,Z1594⟩,⟨Z2637,(R Z7594 u28 28),Z2637,Z2637⟩,Z3776⟩,⟨⟨(R u1 Z814 1),Z5050,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),Z6790,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2940 57),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4359 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1114,Z5411,Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z7049,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3376⟩,⟨⟨Z387,(R (R Z4783 u12 12) u76 76),Z387,Z387⟩,⟨(R u94 Z1331 94),Z5564,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2452 u107 107),Z7298,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3595⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4886 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,Z5787,Z1637,Z1637⟩,⟨Z2671,Z7701,Z2671,Z2671⟩,Z3826⟩,⟨⟨Z881,Z5236,Z881,Z881⟩,⟨(R u117 Z1903 117),Z6886,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4025 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z944 84),(R Z5313 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1995 7),(R Z6922 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z295,Z4583,Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5454 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2215 43),Z7107,(R u43 Z2215 43),(R u43 Z2215 43)⟩,Z3449⟩,⟨⟨Z460,(R (R (R Z4808 u12 12) u76 76) u91 91),Z460,Z460⟩,⟨Z1485,Z5629,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7364,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),Z4946,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5855,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2847 u53 53),(R Z7792 u116 116),(R Z2847 u53 53),(R Z2847 u53 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5349,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6967,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3257⟩,⟨⟨(R u71 Z322 71),Z4704,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),(R Z5486 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7179,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4830 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1557,Z5710,Z1557,Z1557⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7508,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3722⟩,⟨⟨(R Z779 u12 12),Z4990,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1753 100),Z6577,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2868,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4314 u91 91),Z88,Z88⟩,⟨Z1077,Z5394,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7006,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨(R u7 Z340 7),(R (R Z4750 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5510,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2413 43),(R Z7263 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3568⟩,⟨⟨Z646,(R (R Z4863 u12 12) u76 76),Z646,Z646⟩,⟨(R Z1602 u91 91),Z5766,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2656,Z7601,Z2656,Z2656⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5203,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1853 100),Z6830,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2947 57),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4371,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1135 7),(R Z5421 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z7057,Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R (R Z4788 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),Z5574,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7309,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u94 Z686 94),(R (R Z4891 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1644 94),Z5821,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7737 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3830⟩,⟨⟨(R u84 Z894 84),Z5269,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1914 117),Z6890,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),(R Z5320 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6930 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z304 7),Z4624,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z5459 u91 91),Z1184,Z1184⟩,⟨(R u43 Z2248 43),Z7119,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3458⟩,⟨⟨Z476,(R (R Z4813 u12 12) u76 76),Z476,Z476⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5633,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7407,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3670⟩,⟨⟨(R u71 Z740 71),(R Z4953 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),Z5862,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2852 117),(R Z7828 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5367,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6973,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),(R (R Z4735 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R Z5491 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,(R Z7200 u116 116),Z2336,Z2336⟩,Z3528⟩,⟨⟨Z609,(R (R Z4835 u12 12) u76 76),Z609,Z609⟩,⟨Z1566,Z5730,Z1566,Z1566⟩,⟨Z2613,(R Z7568 u28 28),Z2613,Z2613⟩,Z3739⟩,⟨⟨Z804,Z5015,Z804,Z804⟩,⟨Z1758,Z6727,Z1758,Z1758⟩,Z2885,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4332 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5400,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,Z7021,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u71 Z363 71),(R (R Z4771 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5516,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2435,Z7287,Z2435,Z2435⟩,Z3574⟩,⟨⟨Z651,(R (R Z4876 u12 12) u76 76),Z651,Z651⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z7627,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3797⟩,⟨⟨(R u65 Z849 65),(R Z5212 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6853,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u121 Z2957 121),(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4415,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5426 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7070,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3412⟩,⟨⟨(R u65 Z422 65),(R (R Z4793 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1431 84),Z5580,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2485 104),(R Z7322 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3615⟩,⟨⟨(R u94 Z695 94),(R (R Z4896 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1663 1),Z5827,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),(R Z7751 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3840⟩,⟨⟨(R u84 Z904 84),Z5286,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6894,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3031 57),(R (R Z4039 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5302,Z917,Z917⟩,⟨(R u104 Z1954 104),Z6900,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4459,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5435 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2196 43),(R Z7080 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5607,Z1461,Z1461⟩,⟨Z2507,Z7335,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u7 Z713 7),Z4929,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7768 u28 28) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4195 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),Z5334,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),Z6942,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨(R u7 Z315 7),Z4663,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5468 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2285 100),(R Z7134 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3498⟩,⟨⟨(R Z488 u76 76),(R (R Z4820 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5641,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2576,(R Z7449 u28 28),Z2576,Z2576⟩,Z3708⟩,⟨⟨(R u71 Z749 71),(R Z4960 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z6029,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2859,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),Z5376,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,Z6983,Z2083,Z2083⟩,Z3321⟩,⟨⟨(R u71 Z332 71),(R (R Z4741 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5498 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z629,(R (R Z4853 u12 12) u76 76),Z629,Z629⟩,⟨Z1583,Z5738,Z1583,Z1583⟩,⟨Z2629,(R Z7590 u28 28),Z2629,Z2629⟩,Z3762⟩,⟨⟨(R Z809 u76 76),Z5044,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1797 100),Z6760,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u104 Z2914 104),(R (R (R Z3991 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4347 u91 91),Z141,Z141⟩,⟨Z1105,Z5407,Z1105,Z1105⟩,⟨(R Z2157 u46 46),Z7041,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3372⟩,⟨⟨(R u71 Z368 71),(R (R Z4778 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1325 94),Z5548,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2449 u107 107),Z7295,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3591⟩,⟨⟨Z663,(R (R Z4882 u12 12) u76 76),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7657,Z2665,Z2665⟩,Z3823⟩,⟨⟨Z859,(R Z5221 u91 91),Z859,Z859⟩,⟨Z1893,(R Z6879 u116 116),Z1893,Z1893⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),Z6919,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3079⟩,⟨⟨Z269,Z4548,Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z5440 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2207 43),Z7095,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3443⟩,⟨⟨Z450,(R (R (R Z4805 u12 12) u76 76) u91 91),Z450,Z450⟩,⟨(R (R Z1472 u30 30) u61 61),Z5616,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7342,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨(R u7 Z720 7),Z4942,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5851,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2833,(R Z7780 u116 116),Z2833,Z2833⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z5345,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6962,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3254⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),(R Z5482 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7173,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u43 Z512 43),(R (R Z4825 u12 12) u76 76),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1553,Z5650,Z1553,Z1553⟩,⟨(R Z2586 u54 54),(R Z7484 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3715⟩,⟨⟨Z761,Z4966,Z761,Z761⟩,⟨(R u100 Z1750 100),Z6313,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u117 Z2864 117),Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),Z5390,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7002,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3331⟩,⟨⟨(R u7 Z336 7),(R (R Z4746 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z5506 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2407 43),Z7258,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3563⟩,⟨⟨Z638,(R (R Z4860 u12 12) u76 76),Z638,Z638⟩,⟨Z1595,Z5745,Z1595,Z1595⟩,⟨Z2651,(R (R Z7595 u28 28) u116 116),Z2651,Z2651⟩,Z3778⟩,⟨⟨(R u1 Z817 1),Z5198,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),(R Z6808 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2941 57),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4366 u91 91),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u94 Z1116 94),Z5415,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2164,Z7054,Z2164,Z2164⟩,Z3378⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u122 122),Z5566,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2453 u107 107),Z7301,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3596⟩,⟨⟨Z679,(R (R Z4887 u12 12) u76 76),Z679,Z679⟩,⟨Z1638,Z5817,Z1638,Z1638⟩,⟨Z2677,(R Z7703 u116 116),Z2677,Z2677⟩,Z3827⟩,⟨⟨Z882,Z5242,Z882,Z882⟩,⟨(R u117 Z1905 117),Z6887,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3018,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R Z5314 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),Z6923,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5456 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R Z7108 u28 28),Z2242,Z2242⟩,Z3451⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,Z5630,Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u71 Z733 71),Z4947,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨(R Z2848 u53 53),Z7793,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5351,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6969 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),Z4727,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5487 u91 91),Z1222,Z1222⟩,⟨(R Z2321 u61 61),Z7185,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3521⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4831 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1558,Z5714,Z1558,Z1558⟩,⟨(R (R Z2610 u116 116) u122 122),Z7518,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3733⟩,⟨⟨(R Z780 u12 12),Z5007,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1754 100),Z6713,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2869,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4315 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5395,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z7007 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339⟩,⟨⟨(R u7 Z342 7),(R (R Z4768 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u91 91),Z5511,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2418 43),Z7274,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3569⟩,⟨⟨Z647,(R (R Z4865 u12 12) u76 76),Z647,Z647⟩,⟨Z1603,Z5768,Z1603,Z1603⟩,⟨Z2657,(R Z7603 u116 116),Z2657,Z2657⟩,Z3787⟩,⟨⟨(R u65 Z843 65),(R Z5208 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6836,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4383,Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5423 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7058 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R Z4789 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5575,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7310 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3611⟩,⟨⟨Z689,(R (R Z4892 u12 12) u76 76),Z689,Z689⟩,⟨(R u94 Z1646 94),Z5823,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7738 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3833⟩,⟨⟨Z897,Z5271,Z897,Z897⟩,⟨Z1919,(R Z6891 u28 28),Z1919,Z1919⟩,(R u57 Z3022 57),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),(R Z5321 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6931,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4637,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R Z5461 u91 91),Z1191,Z1191⟩,⟨Z2254,Z7124,Z2254,Z2254⟩,Z3469⟩,⟨⟨Z484,(R (R Z4815 u12 12) u76 76),Z484,Z484⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5635,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2560,(R Z7413 u28 28),Z2560,Z2560⟩,Z3672⟩,⟨⟨(R u71 Z742 71),(R Z4955 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z5866,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u117 Z2853 117),(R Z7849 u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4272,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,Z5368,Z1028,Z1028⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6975,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R Z5493 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2339,(R Z7217 u28 28),Z2339,Z2339⟩,Z3530⟩,⟨⟨Z620,(R (R Z4836 u12 12) u76 76),Z620,Z620⟩,⟨Z1574,Z5732,Z1574,Z1574⟩,⟨Z2619,(R Z7578 u28 28),Z2619,Z2619⟩,Z3741⟩,⟨⟨(R Z805 u76 76),Z5018,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1763,Z6732,Z1763,Z1763⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5401,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2138,(R Z7025 u116 116),Z2138,Z2138⟩,Z3353⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4773 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1312 u28 28),Z5518,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2437,(R Z7288 u116 116),Z2437,Z2437⟩,Z3575⟩,⟨⟨Z652,(R (R Z4877 u12 12) u76 76),Z652,Z652⟩,⟨Z1614,Z5776,Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R Z7628 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3799⟩,⟨⟨(R u65 Z851 65),(R Z5214 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6854 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z2961 121),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4419,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5428 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7072 u28 28),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R (R Z4794 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1435 84),Z5584,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2487,Z7326,Z2487,Z2487⟩,Z3616⟩,⟨⟨(R Z700 u110 110),(R (R Z4897 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),Z5829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),(R (R Z7752 u28 28) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3854⟩,⟨⟨(R u84 Z905 84),Z5289,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6895,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z4040 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26527 ok26527)
