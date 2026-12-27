import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24388 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150611981338590085174) (lf 90117) (lf 90117)) (node (lf 26391299309604) (lf 1130507970409906202) (lf 26391299309604) (lf 26391299309604)) (node (lf 121510599237829) (lf 12348883024) (lf 121510599237829) (lf 121510599237829)) (lf 3162383)) (node (node (lf 3288473613) (lf 1026926275271098432) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 1103500667773452336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7181475939) (lf 1035927976698888203)) (node (node (lf 14564139169) (lf 126458870415446) (lf 14564139169) (lf 14564139169)) (node (lf 4362469408) (lf 972878683709308936) (lf 4362469408) (lf 4362469408)) (lf 15906676909) (lf 8486529180390187106332)) (node (node (lf 11476967587) (lf 1130485979237498892) (lf 11476967587) (lf 11476967587)) (node (lf 7047159877) (lf 7231979445490303877146) (lf 7047159877) (lf 7047159877)) (lf 7986798647) (lf 1008922876843819060))) (node (node (node (lf 106663500726404) (lf 1026932871938015290) (lf 106663500726404) (lf 106663500726404)) (node (lf 1958065) (lf 137999447359520) (lf 1958065) (lf 1958065)) (node (lf 8120901719) (lf 891817186803892286) (lf 8120901719) (lf 8120901719)) (lf 3277083)) (node (node (lf 12013723795) (lf 1080976068271849548) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 16443179112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 55531914428452) (lf 123159932780555)) (node (node (lf 120407060603027) (lf 9150612001129799385178) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 74773770665992) (lf 13624729795) (lf 13624729795)) (lf 62129856913457) (lf 7822284272944942678060)) (node (node (lf 125905692565667) (lf 134699570495500) (lf 125905692565667) (lf 125905692565667)) (node (lf 14631403723) (lf 972878685588357156) (lf 14631403723) (lf 14631403723)) (lf 2056411) (lf 1035926877456089140))) (node (node (node (lf 13221666949) (lf 126458870415418) (lf 13221666949) (lf 13221666949)) (node (lf 1450157) (lf 137999715991588) (lf 1450157) (lf 1450157)) (node (lf 9224371956933029675210) (lf 1071964470836527172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331)) (node (node (lf 117108525670547) (lf 9150666036628746534988) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515701) (lf 134703328591940) (lf 1515701) (lf 1515701)) (lf 131407143526567) (lf 1117024657037197323)) (node (node (lf 88521223348365) (lf 8855473108646722584676) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 101164465651724) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 1080958476085805100)) (node (node (lf 1499303) (lf 1103489670777962516) (lf 1499303) (lf 1499303)) (node (lf 8707854107422429315212) (lf 7231979454286396899370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986864191) (lf 7527136373262611120182))) (node (node (node (lf 81000833945388945089052676) (lf 9150503900445091135552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 1130507971483648042) (lf 3959840787) (lf 3959840787)) (lf 6376054863) (lf 3285391)) (node (node (lf 12215050386) (lf 8486529211176512684116) (lf 12215050386) (lf 12215050386)) (node (lf 12685058205) (lf 16845176912) (lf 12685058205) (lf 12685058205)) (lf 8121032807) (lf 9150503880653881835548)) (node (node (lf 35736342732817) (lf 1130493675550572552) (lf 35736342732817) (lf 35736342732817)) (node (lf 15436669122) (lf 7231979442191768993812) (lf 15436669122) (lf 15436669122)) (lf 1859763) (lf 1116987273641803820)) (node (node (lf 101166882275492) (lf 1130507970141470742) (lf 101166882275492) (lf 101166882275492)) (node (lf 5839167571) (lf 972881985465417790) (lf 5839167571) (lf 5839167571)) (lf 3219847) (lf 8855392018564662329398)))) (node (node (node (node (lf 286731) (lf 9150666024534118629430) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 137999044706330) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 1071975470918910040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 5435957257) (lf 9150620994035402981440) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 1103512762401538096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15504023779) (lf 136347495383047)) (node (node (lf 972878685320429716) (lf 1035953265466703958) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9445602264933595545776) (lf 7231979435594699227144) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856929895) (lf 9150620974244193681436)) (node (node (lf 12013887651) (lf 1130494775330652172) (lf 12013887651) (lf 12013887651)) (node (lf 7047094281) (lf 7453250305681208459296) (lf 7047094281) (lf 7047094281)) (lf 16577781943) (lf 98963160743988))) (node (node (node (lf 2483101701) (lf 1035944469373550650) (lf 2483101701) (lf 2483101701)) (node (lf 1564839) (lf 137999447556128) (lf 1564839) (lf 1564839)) (node (lf 16711950553) (lf 104460584615998) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 1026943874033811532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1130512370872401982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1099008066820260004) (lf 126458870415371)) (node (node (lf 14631002258) (lf 1117012562409242714) (lf 14631002258) (lf 14631002258)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (lf 62129789796400) (lf 8412634126500250615852)) (node (node (lf 15369412773) (lf 1130488178797658132) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 8781505953182282924068) (lf 44535388921869) (lf 44535388921869)) (lf 2056381) (lf 1116991671688314932))) (node (node (node (lf 319495) (lf 1035953265466703930) (lf 319495) (lf 319495)) (node (lf 1974449) (lf 138001058676774) (lf 1974449) (lf 1974449)) (node (lf 15101305051) (lf 1071965570348154950) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 12147925125) (lf 116555346788436) (lf 12147925125) (lf 12147925125)) (node (lf 16711688377) (lf 138001997496390) (lf 16711688377) (lf 16711688377)) (lf 135805189808295) (lf 1008905283046899740)) (node (node (lf 8117414157133615890572) (lf 9150666049822886068324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 954875284410613892) (lf 855760900383555596) (lf 954875284410613892) (lf 954875284410613892)) (lf 679987) (lf 9150566939844758159404)) (node (node (lf 15503646887) (lf 1103500665894404116) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 8781505956480817807402) (lf 6376005711) (lf 6376005711)) (lf 7919616062) (lf 1008911881861595190))) (node (node (node (lf 112711552966797) (lf 8855392024062220468288) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 138000118448170) (lf 12282388643) (lf 12282388643)) (lf 15034212570) (lf 3219847)) (node (node (lf 10805764233) (lf 1035944469642133588) (lf 10805764233) (lf 10805764233)) (node (lf 4362592315) (lf 1130534362850115672) (lf 4362592315) (lf 4362592315)) (lf 8121098345) (lf 123155771998236)) (node (node (lf 12953329821) (lf 1130500272620437512) (lf 12953329821) (lf 12953329821)) (node (lf 5973270597) (lf 999880487445594132) (lf 5973270597) (lf 5973270597)) (lf 2007269) (lf 8486322028001467220020)) (node (node (lf 101166882259080) (lf 1103500666028621846) (lf 101166882259080) (lf 101166882259080)) (node (lf 6107619411) (lf 107764488208452) (lf 6107619411) (lf 6107619411)) (lf 3285391) (lf 1035927976699150390)))) (node (node (node (node (lf 548899) (lf 123158187737146) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 1103472079396962336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 7305793463174249873470) (lf 52232775720983) (lf 52232775720983)) (lf 3227925)) (node (node (lf 1204243) (lf 954875276960628812) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 138001864130628) (lf 65425170161703) (lf 65425170161703)) (lf 15504007331) (lf 105560230330375)) (node (node (lf 1269787) (lf 1117019159478976598) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 855758702970912776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7584211023) (lf 9150395803058917769260)) (node (node (lf 55528357404707) (lf 1130500272888872972) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829174300739) (lf 972878685319921696) (lf 58829174300739) (lf 58829174300739)) (lf 66528373178456) (lf 1026943872423198772))) (node (node (node (lf 2483200005) (lf 136347495612474) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1103478676735262756) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8781623061066245931070) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 46732801187861) (lf 8486529206778466173004) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 1130525565012131902) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 1117018059967332359)) (node (node (lf 15944730714125) (lf 1080989269927788644) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 7305604284502109274124) (lf 5704884293) (lf 5704884293)) (lf 141303419363505) (lf 1008922876306948140)) (node (node (lf 125905692565637) (lf 1130494775867523092) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336164282380) (lf 101166210482214) (lf 42336164282380) (lf 42336164282380)) (lf 2105533) (lf 954863182198292534))) (node (node (node (lf 1122437) (lf 126450951569466) (lf 1122437) (lf 1122437)) (node (lf 16174817457) (lf 137999850012710) (lf 16174817457) (lf 16174817457)) (lf 15101305045) (lf 3227975)) (node (node (lf 117110136348821) (lf 981901274113589332) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293674) (lf 1130534361642156102) (lf 34088820293674) (lf 34088820293674)) (lf 1108012517094375590) (lf 9150404801462079504412)) (node (node (lf 6375612447) (lf 1117024657037197418) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 828747003763834900) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 8486529189186280128556)) (node (node (lf 12416589991) (lf 1130534358286712852) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 972878686393663536) (lf 7449731147) (lf 7449731147)) (lf 17249018049) (lf 9150449851752004452406))) (node (node (node (lf 112161730035853) (lf 1008926176184057920) (lf 112161730035853) (lf 112161730035853)) (node (lf 29140413874196) (lf 138000118644778) (lf 29140413874196) (lf 29140413874196)) (lf 1153045214564942040) (lf 1080958476085461003)) (node (node (lf 14563860617) (lf 1117009263874359380) (lf 14563860617) (lf 14563860617)) (node (lf 4228341815) (lf 138004682096744) (lf 4228341815) (lf 4228341815)) (lf 60480320979018) (lf 1116978477548617756)) (node (node (lf 123158188531868) (lf 1103489669972656136) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047094343) (lf 101165136740374) (lf 7047094343) (lf 7047094343)) (lf 991351) (lf 123157382381620)) (node (node (lf 10994736873683535806474) (lf 137998776467478) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569923) (lf 972886383511928902) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 1026943872557416502)))) (node (node (node (node (lf 1597573) (lf 1116998268757737530) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1130500274231050272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4353854987594686316566) (lf 882809987549134910) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3277079)) (node (node (lf 1812127763) (lf 8855392030659290234956) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 16443179088) (lf 105015777091735) (lf 105015777091735)) (lf 57731139264549) (lf 123159530078215)) (node (node (lf 85231410240267290920763402) (lf 1035951074228093018) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 891787498379329544) (lf 13356277955) (lf 13356277955)) (lf 16175194343) (lf 981879282807029804)) (node (node (lf 10773132750418740527108) (lf 1130514566540247052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385855918090) (lf 882793493264105504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1153058410315284664) (lf 1117015864970772532))) (node (node (node (lf 10000375941) (lf 119853881704506) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 1130514568150859812) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033282596890) (lf 891820485338775620) (lf 50033282596890) (lf 50033282596890)) (lf 3309863)) (node (node (lf 10537312403) (lf 1035940071595622476) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1130512371275055172) (lf 16711622839) (lf 16711622839)) (lf 61029808365607) (lf 1117019159478976523)) (node (node (lf 17594132365324) (lf 1117019166458445926) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747289283) (lf 7305676342096147333132) (lf 117111747289283) (lf 117111747289283)) (lf 1153054011731837104) (lf 9150539918246993887276)) (node (node (lf 1324087979878400006) (lf 1130500273425743892) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 121509793800333) (lf 8191327237512327004198) (lf 121509793800333) (lf 121509793800333)) (lf 1941725) (lf 1026920777309962294))) (node (node (node (lf 614411) (lf 136347495776314) (lf 614411) (lf 614411)) (node (lf 3557187619) (lf 1130534359494672422) (lf 3557187619) (lf 3557187619)) (lf 14832803997) (lf 3342673)) (node (node (lf 10256632915856606773254) (lf 1035951073825439828) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 138002266128458) (lf 12953559221) (lf 12953559221)) (lf 66527500755045) (lf 1116978477548388380)) (node (node (lf 4228112407) (lf 1130485978969063432) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 891813891221798932) (lf 56630687948871) (lf 56630687948871)) (lf 2023603) (lf 1035922479409578028)) (node (node (lf 11879620745) (lf 1130494776001740822) (lf 11879620745) (lf 11879620745)) (node (lf 7583965263) (lf 8191327243009885143088) (lf 7583965263) (lf 7583965263)) (lf 1157561459784024256) (lf 9150503894947532996662))) (node (node (node (lf 253963) (lf 1026943873228505152) (lf 253963) (lf 253963)) (node (lf 3557064724) (lf 1130512369932877872) (lf 3557064724) (lf 3557064724)) (lf 1153045214564909216) (lf 98963160465419)) (node (node (lf 12416360585) (lf 1035947767908483158) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 855785093397463048) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 1026943870812586012)) (node (node (lf 2886000675) (lf 137997836746760) (lf 2886000675) (lf 2886000675)) (node (lf 7047012361) (lf 8191327228716233981974) (lf 7047012361) (lf 7047012361)) (lf 974951) (lf 864790091615698996)) (node (node (lf 26941055131685) (lf 1130494776270176282) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547348) (lf 111063023091786) (lf 48384216547348) (lf 48384216547348)) (lf 3178765) (lf 1117015865104990262))))) (node (node (node (node (node (lf 155653) (lf 8855473083357955145782) (lf 155653) (lf 155653)) (node (lf 26391299309580) (lf 1130511268944838682) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311307415701) (lf 130854232637520) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 5435957261) (lf 9150611986836148224064) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1130525564072607792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7181492323) (lf 126450682773515)) (node (node (lf 14564139145) (lf 15033253974) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389089) (lf 999900281473581064) (lf 106115691389089) (lf 106115691389089)) (lf 15906480301) (lf 9150611967044938924060)) (node (node (lf 12013838499) (lf 1130488178260787212) (lf 12013838499) (lf 12013838499)) (node (lf 7046995977) (lf 8191210137324945391642) (lf 7046995977) (lf 7046995977)) (lf 7986667575) (lf 8486457135990288580660))) (node (node (node (lf 1089541) (lf 1117004865827602490) (lf 1089541) (lf 1089541)) (node (lf 1400999) (lf 1103500666699710496) (lf 1400999) (lf 1400999)) (node (lf 8120901717) (lf 909831585313407038) (lf 8120901717) (lf 8120901717)) (lf 3178785)) (node (node (lf 14161207443) (lf 1117004865827684428) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 134706147819630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57181383196708) (lf 1035947767908483083)) (node (node (lf 10470252690) (lf 1035947768177016922) (lf 10470252690) (lf 10470252690)) (node (lf 14161600707) (lf 972852293282758664) (lf 14161600707) (lf 14161600707)) (lf 62129856716849) (lf 864785693569187884)) (node (node (lf 12148121765) (lf 137998105378828) (lf 12148121765) (lf 12148121765)) (node (lf 14631395522) (lf 101166076461092) (lf 14631395522) (lf 14631395522)) (lf 2105595) (lf 8855473082258443518004))) (node (node (node (lf 13221798021) (lf 15033253946) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 1130534359360454692) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 972886377069412422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260715)) (node (node (lf 117110136283283) (lf 981901273039814740) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 1130534361507938372) (lf 16711622837) (lf 16711622837)) (lf 127008828350631) (lf 8043555121041219354652)) (node (node (lf 8117414157133615939732) (lf 9150621013826612281444) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840311429) (lf 972878683977744396) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 1116987273641639980)) (node (node (lf 1892519) (lf 1103490770289606676) (lf 1892519) (lf 1892519)) (node (lf 1062970472097415308) (lf 855777393057972266) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449862207) (lf 7822284278442500816950))) (node (node (node (lf 81000834017446539126980612) (lf 1008922877649125440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1130512369530224682) (lf 12282405043) (lf 12282405043)) (lf 6376054815) (lf 3342703)) (node (node (lf 10805764245) (lf 1026937270387376212) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 134706147213392) (lf 12684992669) (lf 12684992669)) (lf 66528037642341) (lf 954848888681562140)) (node (node (lf 10625612834976808796176) (lf 1130494775062216712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1884359) (lf 8191210134026410508308) (lf 1884359) (lf 1884359)) (lf 1728691) (lf 9150666019036560490540)) (node (node (lf 96768164659336) (lf 1130511268676403222) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 104465953521726) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 9150539923744552026166)))) (node (node (node (node (lf 548875) (lf 954868679756480570) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1130525562596212762) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 122058139566174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 3288604689) (lf 1080969471202246720) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1130534360165761072) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 136347495383051)) (node (node (lf 972878684649324680) (lf 1080989262411497558) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9445602264933595545760) (lf 7305766411889671651336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584211051) (lf 1116978477548781596)) (node (node (lf 15235113123) (lf 1103475376589717516) (lf 15235113123) (lf 15235113123)) (node (lf 7047159817) (lf 7305703374689027883040) (lf 7047159817) (lf 7047159817)) (lf 136356019617974) (lf 1116991671688151092))) (node (node (node (lf 4630585349) (lf 1080980466318344250) (lf 4630585349) (lf 4630585349)) (node (lf 1958055) (lf 1130534359092019232) (lf 1958055) (lf 1958055)) (node (lf 136354476007636) (lf 1071961172301447230) (lf 136354476007636) (lf 136354476007636)) (lf 3178789)) (node (node (lf 1220629) (lf 1035951073288568908) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1130514569895690302) (lf 106115288719541) (lf 106115288719541)) (lf 1099004218327990436) (lf 131956428636167)) (node (node (lf 1286173) (lf 9150666044325327929434) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 666609716033650700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129789599792) (lf 9150503889449974857772)) (node (node (lf 15369281669) (lf 1103469879568367636) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 855785095410728998) (lf 42336231399437) (lf 42336231399437)) (lf 2105589) (lf 9150666023434607001652))) (node (node (node (lf 581639) (lf 125351439925306) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 1130507971215212582) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 999917870841004112) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 14295408773) (lf 1080980466318360660) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1130525565549002822) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846534) (lf 9150395794262824747036)) (node (node (lf 2214846491) (lf 1080990361923174502) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 8191210129628363997196) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 64877763379250) (lf 1026943871886327852)) (node (node (lf 11879637157) (lf 1130525562193559572) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 8191327239711350259754) (lf 7449747535) (lf 7449747535)) (lf 7382745150) (lf 8412580088802280210486))) (node (node (node (lf 94568470126724) (lf 9150539929242110165056) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 1103500667370799146) (lf 12282388627) (lf 12282388627)) (lf 1835231) (lf 123155771523083)) (node (node (lf 12416458903) (lf 8855473099850629562452) (lf 12416458903) (lf 12416458903)) (node (lf 35738356211743) (lf 138003608305758) (lf 35738356211743) (lf 35738356211743)) (lf 61030076801099) (lf 1026906483659030556)) (node (node (lf 15100813469) (lf 134702523547656) (lf 15100813469) (lf 15100813469)) (node (lf 7047012421) (lf 81370840432660) (lf 7047012421) (lf 7047012421)) (lf 2007253) (lf 819754095341912116)) (node (node (lf 1400875) (lf 1130522263792844822) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 972885284000301124) (lf 14698586323) (lf 14698586323)) (lf 3293443) (lf 1116992771199778870)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150330) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1130493677161185312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641470487) (lf 7453367415764194721854) (lf 52232641470487) (lf 52232641470487)) (lf 3162391)) (node (node (lf 1543675923) (lf 8043735291414593568844) (lf 1543675923) (lf 1543675923)) (node (lf 531458844581576742) (lf 134703463465030) (lf 531458844581576742) (lf 531458844581576742)) (lf 1035953273856082082) (lf 1026932871938015243)) (node (node (lf 32437673631771) (lf 136347495776342) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (lf 7449960551) (lf 819749697295401004)) (node (node (lf 55528894275619) (lf 138001058463756) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 999900283084193824) (lf 58829979639883) (lf 58829979639883)) (lf 8121139304) (lf 1035951071677956148))) (node (node (node (lf 4630814725) (lf 123159932780602) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605713) (lf 1130500274499485732) (lf 35737416605713) (lf 35737416605713)) (node (lf 50033349713947) (lf 1071961172301643838) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 46732801122309) (lf 1026932872340865100) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526455) (lf 138001460822078) (lf 12953526455) (lf 12953526455)) (lf 61029942616135) (lf 1117018059967332363)) (node (node (lf 18143888187405) (lf 1117018066946818148) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778626117) (lf 7969687071156861091852) (lf 6778626117) (lf 6778626117)) (lf 140753663541484) (lf 8412670155297269645356)) (node (node (lf 125906229436549) (lf 1103475377126588436) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633050636) (lf 972878685722574886) (lf 43985633050636) (lf 43985633050636)) (lf 2007277) (lf 100061329965110))) (node (node (node (lf 106507) (lf 1080990361923141690) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1103500667102363686) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3293511)) (node (node (lf 117110136283269) (lf 8855419056655101018196) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820293658) (lf 138002265931850) (lf 34088820293658) (lf 34088820293658)) (lf 1108016365720617126) (lf 918820090991296540)) (node (node (lf 2080595991) (lf 1103458883646619656) (lf 2080595991) (lf 2080595991)) (node (lf 5839118407) (lf 828750302298767380) (lf 5839118407) (lf 5839118407)) (lf 2056439) (lf 1026915280154820652)) (node (node (lf 11879637129) (lf 1130488178931875862) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 999900284157935664) (lf 6375989319) (lf 6375989319)) (lf 17248952545) (lf 7822338321638029361206))) (node (node (node (lf 918828892453707908) (lf 981890278997311552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557179428) (lf 1130534359763107882) (lf 3557179428) (lf 3557179428)) (lf 1013431976714764448) (lf 1116987273641295879)) (node (node (lf 10805747849) (lf 9150666041026793046100) (lf 10805747849) (lf 10805747849)) (node (lf 4228341791) (lf 666607517010395144) (lf 4228341791) (lf 4228341791)) (lf 60480320978986) (lf 1008926173768138780)) (node (node (lf 1335331) (lf 1103490769484300296) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 972878684648833046) (lf 5436399625) (lf 5436399625)) (lf 8121147495) (lf 98963160514612)) (node (node (lf 10994736881380117200906) (lf 1130534358420930582) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 999907981276201030) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 1035951071812173878)))) (node (node (node (node (lf 1335443) (lf 954875276826345530) (lf 1335443) (lf 1335443)) (node (lf 1450155) (lf 138001058627616) (lf 1450155) (lf 1450155)) (node (lf 1777753) (lf 891817185193279550) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 10134659219) (lf 9150539935839179931724) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 16845832272) (lf 105015642841239) (lf 105015642841239)) (lf 57731139018789) (lf 1035944469373550603)) (node (node (lf 85232590831888008332066826) (lf 1080987070501879898) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 7969885227341442498568) (lf 13624713411) (lf 13624713411)) (lf 16108085478) (lf 123156845510700)) (node (node (lf 10773348923200854310916) (lf 134699570298892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 999887084515360800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9445854497302812229816) (lf 8486529193584326639668))) (node (node (node (lf 11074117765) (lf 1080983764853276730) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381414416) (lf 134701180911652) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 423388398255423514) (lf 972885277557784644) (lf 423388398255423514) (lf 423388398255423514)) (lf 3326247)) (node (node (lf 12147925139) (lf 8855473095452583051340) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 134703328395332) (lf 16711622839) (lf 16711622839)) (lf 65428391780391) (lf 131948912394247)) (node (node (lf 88521223397525) (lf 136354475212906) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 7453250294686092181516) (lf 125907840311491) (lf 125907840311491)) (lf 140753663541424) (lf 123156845740076)) (node (node (lf 1324114368157466630) (lf 138001058529300) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886822541) (lf 101166478917674) (lf 130305886822541) (lf 130305886822541)) (lf 1941693) (lf 1035927976698921014))) (node (node (node (lf 1155085) (lf 1117024657037197370) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 1103478677137915946) (lf 3557187603) (lf 3557187603)) (lf 14832738461) (lf 3277151)) (node (node (lf 10256777031044682629126) (lf 123159530258516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 1130534361910591562) (lf 12953559213) (lf 12953559213)) (lf 7047274597) (lf 1008911880116764700)) (node (node (lf 6375596055) (lf 1130488177992351752) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 101165002522644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 8855473077860397006892)) (node (node (lf 12416491657) (lf 1130496975025029142) (lf 12416491657) (lf 12416491657)) (node (lf 7583965261) (lf 882809992917844030) (lf 7583965261) (lf 7583965261)) (lf 3162371) (lf 1008922876978036790))) (node (node (node (lf 9961593097067841011718) (lf 1035951072483262528) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 103915996995749) (lf 1130514568956166192) (lf 103915996995749) (lf 103915996995749)) (lf 1153045214430691488) (lf 1080962874132037643)) (node (node (lf 14563844233) (lf 1080983764853276758) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 882806691161735176) (lf 35738356162593) (lf 35738356162593)) (lf 16175177933) (lf 1035951070067343388)) (node (node (lf 3422871587) (lf 1130525561388253192) (lf 3422871587) (lf 3422871587)) (node (lf 5973352517) (lf 828750302701420570) (lf 5973352517) (lf 5973352517)) (lf 974935) (lf 9150449850652492824628)) (node (node (lf 26941055131661) (lf 1130496975293464602) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734747664404) (lf 972888582535184458) (lf 46734747664404) (lf 46734747664404)) (lf 3195149) (lf 8486529194683838267446))))) (node (node (node (node (node (lf 286725) (lf 9150620988537844842550) (lf 286725) (lf 286725)) (node (lf 24741830492172) (lf 1130512368456482842) (lf 24741830492172) (lf 24741830492172)) (node (lf 121510330671253) (lf 999917876880851032) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 2214731785) (lf 1035933474525855808) (lf 2214731785) (lf 2214731785)) (node (lf 9002839869819446395028) (lf 134701986414640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6913024067) (lf 7114014727)) (node (node (lf 828750302433935496) (lf 131956428636246) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 101164197412872) (lf 106115288670369) (lf 106115288670369)) (lf 1080994217999302828) (lf 1035913683316555804)) (node (node (lf 15235063971) (lf 1103472078054785036) (lf 15235063971) (lf 15235063971)) (node (lf 7047159889) (lf 999883785980477466) (lf 7047159889) (lf 7047159889)) (lf 16712130791) (lf 9150539922645040398388))) (node (node (node (lf 872488965) (lf 123159530078266) (lf 872488965) (lf 872488965)) (node (lf 1564843) (lf 1130525562998865952) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 972881979022901310) (lf 15101272277) (lf 15101272277)) (lf 3211553)) (node (node (lf 12013756563) (lf 1008926176989364300) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 138004682702958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909316706469) (lf 119853881704455)) (node (node (lf 14631010459) (lf 8855473103149164445786) (lf 14631010459) (lf 14631010459)) (node (lf 15235342531) (lf 828743704692031500) (lf 15235342531) (lf 15235342531)) (lf 62129454063665) (lf 9150449846254446313516)) (node (node (lf 15369347237) (lf 1130534357749841932) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 7231979450987862016036) (lf 1679437) (lf 1679437)) (lf 2056429) (lf 9150620987438333214772))) (node (node (node (lf 73735) (lf 131956428636218) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 1130496976098770982) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029609626) (lf 108858631127110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867)) (node (node (lf 12147990677) (lf 123159530094676) (lf 12147990677) (lf 12147990677)) (node (lf 16711622837) (lf 1130514570432561222) (lf 16711622837) (lf 16711622837)) (lf 135805726941351) (lf 1008900885000323100)) (node (node (lf 8117414157133615939724) (lf 1080989262411546724) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182341) (lf 1071957875780075532) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 1008926174841880620)) (node (node (lf 15503646887) (lf 1130514567077117972) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 7969849217236121141290) (lf 5436465227) (lf 5436465227)) (lf 7919747166) (lf 864791189785149494))) (node (node (node (lf 95118293049477) (lf 8412670166292385923136) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 1130514568553513002) (lf 12148170915) (lf 12148170915)) (lf 12913148743045081579550) (lf 3252619)) (node (node (lf 10134659209) (lf 8855464092651374805076) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 138004682096720) (lf 1564735) (lf 1564735)) (lf 7584161893) (lf 8486457122796149047324)) (node (node (lf 1297054836638056464) (lf 1130496974085505032) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15436669122) (lf 882786896194338836) (lf 15436669122) (lf 15436669122)) (lf 9224480056518695862450) (lf 8043600170231632674868)) (node (node (lf 101166211170440) (lf 1130512368188047382) (lf 101166211170440) (lf 101166211170440)) (node (lf 5704933443) (lf 1071961177267748926) (lf 5704933443) (lf 5704933443)) (lf 3252619) (lf 123157516828726)))) (node (node (node (node (lf 286739) (lf 105558888153146) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 137999044902938) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 1071978769453793374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 5436088337) (lf 1116998268758081600) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 138001461477438) (lf 34638307680295) (lf 34638307680295)) (lf 15369789603) (lf 123158187737099)) (node (node (lf 972878685320429704) (lf 1117018059967332438) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9445602264933595480224) (lf 855758701360300040) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129856929871) (lf 9150666010240467468316)) (node (node (lf 8338730055520019054755) (lf 1130496974353940492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 891813892027105312) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 8855419039062914973748))) (node (node (node (lf 1409392645) (lf 1117009263874179130) (lf 1409392645) (lf 1409392645)) (node (lf 1958079) (lf 1103475378200330276) (lf 1958079) (lf 1958079)) (node (lf 1794139) (lf 8191327250706466537534) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 29139004465171) (lf 1080987069562355788) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 138001460625470) (lf 12416639157) (lf 12416639157)) (lf 9003074083391570215076) (lf 125351439925259)) (node (node (lf 18143888236565) (lf 1035953273654001764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 666609717644263436) (lf 1613893) (lf 1613893)) (lf 62129386946608) (lf 954857684774584364)) (node (node (lf 99517413499013) (lf 1130491477332590612) (lf 99517413499013) (lf 99517413499013)) (node (lf 43985633099844) (lf 882806693175001126) (lf 43985633099844) (lf 43985633099844)) (lf 2105581) (lf 864791188308705334))) (node (node (node (lf 1122313) (lf 1080989262411497530) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 1130512369261789222) (lf 16174686381) (lf 16174686381)) (node (lf 14832853197) (lf 118754235842640) (lf 14832853197) (lf 14832853197)) (lf 3260721)) (node (node (lf 14295670933) (lf 1117009263874195540) (lf 14295670933) (lf 14295670933)) (node (lf 2039993) (lf 134703462809670) (lf 2039993) (lf 2039993)) (lf 1108016365720846502) (lf 1008906382558543900)) (node (node (lf 2214846487) (lf 1117019159479009382) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 8781505939988143390732) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023669) (lf 1035951071141085228)) (node (node (lf 12416508069) (lf 134700107366420) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1071950177185366058) (lf 5302214727) (lf 5302214727)) (lf 17249018097) (lf 8486367065097252634678))) (node (node (node (lf 112160656171140) (lf 123158187917376) (lf 112160656171140) (lf 112160656171140)) (node (lf 819754100241744018) (lf 1130525563669954602) (lf 819754100241744018) (lf 819754100241744018)) (lf 1827034) (lf 1035913683047514123)) (node (node (lf 14563942551) (lf 9150621005030519259220) (lf 14563942551) (lf 14563942551)) (node (lf 4362592311) (lf 1130534363252768862) (lf 4362592311) (lf 4362592311)) (lf 61030076604459) (lf 85769021210652)) (node (node (lf 123708011454621) (lf 138001058430984) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294601) (lf 828750302432985110) (lf 4765294601) (lf 4765294601)) (lf 2007221) (lf 8855256909476329340980)) (node (node (lf 58827831877675) (lf 1130525562327777302) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 107764488405060) (lf 14295916739) (lf 14295916739)) (lf 3318163) (lf 1008926175512969270)))) (node (node (node (node (lf 1204357) (lf 1035933474257109050) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 1130494776672829472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 882809985938522174) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 1812111379) (lf 8486457149184428113996) (lf 1812111379) (lf 1812111379)) (node (lf 531458844581576726) (lf 138001998348358) (lf 531458844581576726) (lf 531458844581576726)) (lf 1876069) (lf 112157300195339)) (node (node (lf 50031738724379) (lf 1117024657037197398) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 882780299124572168) (lf 5033730115) (lf 5033730115)) (lf 7449927759) (lf 9150404810258172526636)) (node (node (lf 55528894341157) (lf 1130507969470382092) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1071957877122252832) (lf 58829979607107) (lf 58829979607107)) (lf 8121139288) (lf 123157382774836))) (node (node (node (lf 9463472261) (lf 1026940568519524410) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446957) (lf 138001058660388) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083914) (lf 891820483728162884) (lf 51683154083914) (lf 51683154083914)) (lf 3227943)) (node (node (lf 10182836931262867980292) (lf 8855464088253328293964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 1130534361105285182) (lf 136902151184567) (lf 136902151184567)) (lf 61029942616103) (lf 126450951569419)) (node (node (lf 17594132414476) (lf 126458870448230) (lf 17594132414476) (lf 17594132414476)) (node (lf 6778691653) (lf 828750301761896460) (lf 6778691653) (lf 6778691653)) (lf 1153054011731837104) (lf 8486457131592242069548)) (node (node (lf 8412526040113556504708) (lf 1130496974890811412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 101166210678822) (lf 112713566560397) (lf 112713566560397)) (lf 2007261) (lf 981884780365168694))) (node (node (node (lf 221195) (lf 1117019159478976570) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1130525563401519142) (lf 3691421747) (lf 3691421747)) (lf 15101304989) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 9150566961834990714964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820228122) (lf 1130525565817438282) (lf 34088820228122) (lf 34088820228122)) (lf 9076870067985174806694) (lf 981870486714007580)) (node (node (lf 4228112411) (lf 1130480481410842632) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 7231889370199221420052) (lf 6912925767) (lf 6912925767)) (lf 2023651) (lf 8855464070661142249516)) (node (node (lf 12416508041) (lf 1130491477466808342) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 101166881767472) (lf 7449731143) (lf 7449731143)) (lf 17248952513) (lf 8043699250522946633782))) (node (node (node (lf 139275) (lf 8855419045659984740416) (lf 139275) (lf 139275)) (node (lf 3557179412) (lf 138001058758704) (lf 3557179412) (lf 3557179412)) (lf 9445746397716005191840) (lf 1026919677798285323)) (node (node (lf 12416458901) (lf 123159932780630) (lf 12416458901) (lf 12416458901)) (node (lf 12953575607) (lf 666607518621007880) (lf 12953575607) (lf 12953575607)) (lf 60480320782378) (lf 981870487788011548)) (node (node (lf 2617548835) (lf 1130514566271811592) (lf 2617548835) (lf 2617548835)) (node (lf 7047159879) (lf 999900282413105174) (lf 7047159879) (lf 7047159879)) (lf 8121147479) (lf 1116991671687921716)) (node (node (lf 11544125602) (lf 1130491477735243802) (lf 11544125602) (lf 11544125602)) (node (lf 46734814781461) (lf 108864000032838) (lf 46734814781461) (lf 46734814781461)) (lf 3227913) (lf 123157516992566)))) (node (node (node (node (lf 1597587) (lf 981896874993221690) (lf 1597587) (lf 1597587)) (node (lf 1450151) (lf 1130507970812559392) (lf 1450151) (lf 1450151)) (node (lf 5973401685) (lf 7969885257028256448574) (lf 5973401685) (lf 5973401685)) (lf 3195163)) (node (node (lf 10403094675) (lf 123158993223756) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 134704671424600) (lf 105015642742935) (lf 105015642742935)) (lf 57181383442500) (lf 15033090059)) (node (node (lf 85232590957989897477251082) (lf 1117015867520909402) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 891787499989942280) (lf 14161584323) (lf 14161584323)) (lf 1974385) (lf 94565114003500)) (node (node (lf 12148056227) (lf 137998105182220) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 8191327234213792120864) (lf 120410282221763) (lf 120410282221763)) (lf 1121531563521802424) (lf 8855464075059188760628))) (node (node (node (lf 13221601413) (lf 1117012562409111610) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660481040) (lf 1103500666968145956) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 122610245066955) (lf 107759119499332) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 14295408787) (lf 9150621000632472748108) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 138001863278660) (lf 12953526453) (lf 12953526453)) (lf 61029808136231) (lf 131948912394251)) (node (node (lf 88521223397517) (lf 1117024664016584816) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 765688907835981836) (lf 125908377182403) (lf 125908377182403)) (lf 140753663525040) (lf 1026915279752052780)) (node (node (lf 1324114369164140550) (lf 1103486372243030036) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062970472097464516) (lf 972878685991010346) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1810621) (lf 100062672142390))) (node (node (node (lf 42334217805837) (lf 7822338327135587500096) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 1130500274902138922) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 1080987070099226708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 138003608223824) (lf 12953559197) (lf 12953559197)) (lf 66528037642343) (lf 9150449837458353291292)) (node (node (lf 6375858207) (lf 1130491476527284232) (lf 6375858207) (lf 6375858207)) (node (lf 1630402) (lf 972878684514615316) (lf 1630402) (lf 1630402)) (lf 2056371) (lf 9150620983040286703660)) (node (node (lf 12416589961) (lf 1130500273559961622) (lf 12416589961) (lf 12416589961)) (node (lf 12396716465226540220432) (lf 891817192172601406) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3187075) (lf 8412670160794827784246))) (node (node (node (lf 1140957193) (lf 1080987068757049408) (lf 1140957193) (lf 1140957193)) (node (lf 103915996995733) (lf 134701986218032) (lf 103915996995733) (lf 103915996995733)) (lf 1859683) (lf 1116991671687872519)) (node (node (lf 12416458889) (lf 1117012562409111638) (lf 12416458889) (lf 12416458889)) (node (lf 4362584112) (lf 891813890416492552) (lf 4362584112) (lf 4362584112)) (lf 16175177901) (lf 1080987066341130268)) (node (node (lf 3422904355) (lf 134699302060040) (lf 3422904355) (lf 3422904355)) (node (lf 7047094341) (lf 7453250302382673575962) (lf 7047094341) (lf 7047094341)) (lf 974903) (lf 1008918478797242420)) (node (node (lf 24741897609229) (lf 1130500273828397082) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216432660) (lf 118759604551760) (lf 48384216432660) (lf 48384216432660)) (lf 3244301) (lf 1026920777712959542))))) (node (node (node (node (node (lf 286727) (lf 1116992771199942710) (lf 286727) (lf 286727)) (node (lf 26391299260428) (lf 1130514567479771162) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002018649834406084) (lf 118759604682840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687)) (node (node (lf 3288473609) (lf 8855473088855513284672) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 138000521297968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6913024035) (lf 7114014731)) (node (node (lf 972865490509791368) (lf 136354475212886) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 7121298999747529801888) (lf 1071957875511640072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1957999) (lf 8855473069064303984668)) (node (node (lf 11476983971) (lf 1130493675819008012) (lf 11476983971) (lf 11476983971)) (node (lf 5973352457) (lf 8191327230915257237530) (lf 5973352457) (lf 5973352457)) (lf 16712130743) (lf 123157382610996))) (node (node (node (lf 1409359877) (lf 1026937269984591930) (lf 1409359877) (lf 1409359877)) (node (lf 1958059) (lf 134700912672800) (lf 1958059) (lf 1958059)) (node (lf 16711885013) (lf 999903577189777470) (lf 16711885013) (lf 16711885013)) (lf 3244321)) (node (node (lf 14161240211) (lf 9150566957436944203852) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1130511271360757822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1099008066820260036) (lf 125359358771207)) (node (node (lf 119857237680274) (lf 1080983764853407834) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (lf 62129789796432) (lf 8043699245025388494892)) (node (node (lf 12148056197) (lf 1130485979774369812) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 855774094523088932) (lf 44535388921925) (lf 44535388921925)) (lf 2056413) (lf 1080962874132480052))) (node (node (node (lf 188423) (lf 136354475212858) (lf 188423) (lf 188423)) (node (lf 1581233) (lf 1130500274633703462) (lf 1581233) (lf 1581233)) (node (lf 9224362949183415074970) (lf 972886378143219782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801)) (node (node (lf 14295474325) (lf 1026937269984608340) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 134703462613062) (lf 1581241) (lf 1581241)) (lf 131407143297191) (lf 9150359765465805717532)) (node (node (lf 8117414155484147122316) (lf 1117018059967381604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839618) (lf 7231979437793722482700) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811059) (lf 8486484153190006341676)) (node (node (lf 127005875298467) (lf 137998642053140) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 855777394668585002) (lf 5436465223) (lf 5436465223)) (lf 7919747134) (lf 8043645207327418089526))) (node (node (node (lf 112711552835717) (lf 8486457142587358347328) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 134701583564842) (lf 12148170899) (lf 12148170899)) (lf 15034212570) (lf 3187075)) (node (node (lf 14563860629) (lf 9150611997831264501844) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 134704670769240) (lf 35738356244535) (lf 35738356244535)) (lf 8121032805) (lf 9150539909450900865052)) (node (node (lf 1297071879269629968) (lf 1103478674856214536) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5436399685) (lf 891794095449096212) (lf 5436399685) (lf 5436399685)) (lf 2040053) (lf 1008906384169156660)) (node (node (lf 101166882275464) (lf 1130514567211335702) (lf 101166882275464) (lf 101166882275464)) (node (lf 5704933395) (lf 891820490707484740) (lf 5704933395) (lf 5704933395)) (lf 3260675) (lf 1026920777310191670)))) (node (node (node (node (lf 548883) (lf 981890277923356730) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 1130534358689366042) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834291348) (lf 130854232637544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 5436219409) (lf 9150666030031676768320) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 134703329247300) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 1035933474257109003)) (node (node (lf 972878685320413320) (lf 1080990361923141718) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9445602264933327044768) (lf 8191210127429340741640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7584211047) (lf 1008905284120641580)) (node (node (lf 1351717) (lf 1103478675124649996) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 101165807829024) (lf 58829979623499) (lf 58829979623499)) (lf 66528440295513) (lf 9150566944242804670516))) (node (node (node (lf 2483134469) (lf 15033090106) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731369638) (lf 1130496975964553252) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232909905947) (lf 972881980096708670) (lf 52232909905947) (lf 52232909905947)) (lf 3309861)) (node (node (lf 46732801122323) (lf 1117015866581385292) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639157) (lf 1103500668712976446) (lf 12416639157) (lf 12416639157)) (lf 1099008066820014244) (lf 1080989262411497483)) (node (node (lf 18143888236557) (lf 125359358820452) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412128323) (lf 828747003226963980) (lf 46734412128323) (lf 46734412128323)) (lf 132507192107185) (lf 8043735273822407524396)) (node (node (lf 125906229502117) (lf 1103472078591655956) (lf 125906229502117) (lf 125906229502117)) (node (lf 43985633099788) (lf 891813892429758502) (lf 43985633099788) (lf 43985633099788)) (lf 2105565) (lf 918834384642457654))) (node (node (node (lf 1188959098322862084) (lf 1117018059967332410) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132504104607917) (lf 1130514568285077542) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853149) (lf 1071975465952804952) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 99516339626117) (lf 1008926177526235220) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576050203) (lf 138001997692998) (lf 34638576050203) (lf 34638576050203)) (lf 1071983720075411622) (lf 8486322014807327686684)) (node (node (lf 4228128799) (lf 9150666050922397696102) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 882782499758440460) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056437) (lf 1117015864433901612)) (node (node (lf 11208532105) (lf 137998642249748) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 101166881570864) (lf 6375989323) (lf 6375989323)) (lf 17249018081) (lf 864791191127326774))) (node (node (node (lf 112161729912964) (lf 1116998268757917760) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 134701583761450) (lf 1482805) (lf 1482805)) (lf 123710025179297) (lf 94565113888779)) (node (node (lf 12416376969) (lf 1080980466318524500) (lf 12416376969) (lf 12416376969)) (node (lf 4362592287) (lf 134706147213416) (lf 4362592287) (lf 4362592287)) (lf 58830516477995) (lf 1080949679992782876)) (node (node (lf 15101075617) (lf 1130507969201946632) (lf 15101075617) (lf 15101075617)) (node (lf 5973352519) (lf 891813891356016662) (lf 5973352519) (lf 5973352519)) (lf 2023543) (lf 9150404814656219037748)) (node (node (lf 10994520700901422022666) (lf 134700241584150) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14295916691) (lf 108863999836230) (lf 14295916691) (lf 14295916691)) (lf 3350935) (lf 9150566945342316298294)))) (node (node (node (node (lf 1335429) (lf 105560230330426) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1130496975696117792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4353854988144777773126) (lf 7969876249829001691198) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227927)) (node (node (lf 5570207763) (lf 954875278302806092) (lf 5570207763) (lf 5570207763)) (node (lf 531454995955236886) (lf 138002266783818) (lf 531454995955236886) (lf 531454995955236886)) (lf 57731139264581) (lf 1080976068271767563)) (node (node (lf 50031738740763) (lf 1026943874973335642) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 882780300735184904) (lf 5033746499) (lf 5033746499)) (lf 13503521126143666995278) (lf 918828887084318764)) (node (node (lf 55528894275589) (lf 1130512367516958732) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 7231979448788838760480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121024600) (lf 1080987067951743028))) (node (node (node (lf 13221568645) (lf 1035947767908483130) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672337) (lf 1130507971080994852) (lf 62125695672337) (lf 62125695672337)) (node (lf 51683154083866) (lf 7969885260326791331908) (lf 51683154083866) (lf 51683154083866)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 9150611993433217990732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 1103490773510832196) (lf 1515703) (lf 1515703)) (lf 57731273252903) (lf 1080990361923141643)) (node (node (lf 15944663597068) (lf 1080990369439416422) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042086981) (lf 7231889365801174908940) (lf 55531042086981) (lf 55531042086981)) (lf 132507124990128) (lf 8855392013067104190508)) (node (node (lf 1368103) (lf 1103478675661520916) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 1071957877524906022) (lf 130305886871693) (lf 130305886871693)) (lf 2007229) (lf 123157516599350))) (node (node (node (lf 352267) (lf 131948912394298) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 137999850209318) (lf 3959857203) (lf 3959857203)) (lf 14832804045) (lf 3178833)) (node (node (lf 47832447049751) (lf 1026943874570682452) (lf 47832447049751) (lf 47832447049751)) (node (lf 32438948806682) (lf 134703731245130) (lf 32438948806682) (lf 32438948806682)) (lf 62129454243941) (lf 123155771768860)) (node (node (lf 6375596059) (lf 1130484879457419272) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 882806691967041556) (lf 56630687883331) (lf 56630687883331)) (lf 2023635) (lf 9150611975841031946284)) (node (node (lf 12416589989) (lf 1130493676490096662) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 1071957878195994672) (lf 7449862223) (lf 7449862223)) (lf 17248821441) (lf 8412634131997808754742))) (node (node (node (lf 253969) (lf 9150566950839874437184) (lf 253969) (lf 253969)) (node (lf 29140413874196) (lf 1130507971886301232) (lf 29140413874196) (lf 29140413874196)) (lf 1153045214564941984) (lf 1035926877187244043)) (node (node (lf 14563942549) (lf 1026940568519524438) (lf 14563942549) (lf 14563942549)) (node (lf 12886466742) (lf 7453250292487068925960) (lf 12886466742) (lf 12886466742)) (lf 58830449360938) (lf 9150566931048665137180)) (node (node (lf 2885984291) (lf 134699301863432) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 1071957876451164182) (lf 5973270537) (lf 5973270537)) (lf 8121147447) (lf 1008911881727377460)) (node (node (lf 1417261) (lf 1130493676758532122) (lf 1417261) (lf 1417261)) (node (lf 48384216547396) (lf 1071965575314260038) (lf 48384216547396) (lf 48384216547396)) (lf 3293449) (lf 1080987068085960758)))) (node (node (node (node (lf 1597603) (lf 123158993141818) (lf 1597603) (lf 1597603)) (node (lf 1564849) (lf 1130514567882424352) (lf 1564849) (lf 1564849)) (node (lf 66526426882133) (lf 8191246185913173721150) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 10403111059) (lf 1026932871938097228) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 138003608961118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57181383442468) (lf 126450683002891)) (node (node (lf 85232590957989897410068490) (lf 8855464095949909688410) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 972852292208951304) (lf 15235326147) (lf 15235326147)) (lf 62129856913489) (lf 1116987273641410604)) (node (node (lf 15369281699) (lf 1130525561656688652) (lf 15369281699) (lf 15369281699)) (node (lf 13691871426) (lf 101166076264484) (lf 13691871426) (lf 13691871426)) (lf 1153058410180837560) (lf 9150611980239078457396))) (node (node (node (lf 11074183301) (lf 125359358771258) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667154960) (lf 134701181108260) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 122610245066907) (lf 972885278631592004) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 99516339626131) (lf 1117004865827848268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 1130525565414785092) (lf 12953526453) (lf 12953526453)) (lf 4353927054535982596166) (lf 136347495776267)) (node (node (lf 86322065875085) (lf 1035953265735155812) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 882806691430170636) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 94565114232876)) (node (node (lf 12282290339) (lf 1130507970007253012) (lf 12282290339) (lf 12282290339)) (node (lf 1062970472097464460) (lf 1071957877793341482) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9445858999802391134396) (lf 1116992771199549494))) (node (node (node (lf 80999653353768227677749252) (lf 1008918479602548800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959840803) (lf 138001058709546) (lf 3959840803) (lf 3959840803)) (lf 6376087639) (lf 3244399)) (node (node (lf 12282159251) (lf 1117015867118256212) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 16442523728) (lf 12685058221) (lf 12685058221)) (lf 7584161895) (lf 1008918477186629660)) (node (node (lf 1318945) (lf 1103472077786349576) (lf 1318945) (lf 1318945)) (node (lf 15436669122) (lf 101165002719252) (lf 15436669122) (lf 15436669122)) (lf 1859795) (lf 1080958476085968940)) (node (node (lf 828759099600830600) (lf 138001058545686) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728595) (lf 104465953325118) (lf 1728595) (lf 1728595)) (lf 3195139) (lf 8486457137089800208438))) (node (node (node (lf 2214731789) (lf 1117015865776078912) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 138000521101360) (lf 103915996881045) (lf 103915996881045)) (lf 6913040483) (lf 1116991671687872523)) (node (node (lf 14563942537) (lf 125359358771286) (lf 14563942537) (lf 14563942537)) (node (lf 4362584096) (lf 101164197216264) (lf 4362584096) (lf 4362584096)) (lf 15906676941) (lf 1117015863360159772)) (node (node (lf 6644129827) (lf 1130534357481406472) (lf 6644129827) (lf 6644129827)) (node (lf 5436383241) (lf 972878684917268506) (lf 5436383241) (lf 5436383241)) (lf 7986798679) (lf 9150503893848021368884)) (node (node (lf 26941055082509) (lf 138001058578458) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 122058139484240) (lf 119311307530437) (lf 119311307530437)) (lf 3293453) (lf 8855464076158700388406))))))
set_option maxRecDepth 524288 in
private def p24388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc11e4d09806a01aa682c50b10a11c1e2d0892510a604543834d018b52169c0748cff81ca050a67cc7590a161d6a65ec3d107aa2b12305c5e5022e32ea2f7c07b0bde182a65dc60500f5194633286509963089452f4a879296214c0f6823c94f301240258a4c810705e40dd4077845232c403b808314fe02340748a18810725a40428a19197a079a03bccb100ee020c1148a47009227741128a5d02f229e44b480851432339c67c89fd0372026465d863694f308a407a822514ea291c52e817914f201242d485a50b46156c2a981db0a6a13345438211096a06ec31a85e50cbe29fc28f875b0a2e33f60f6885299ef16a42d1855d0aa60a9418882f69963020c1148a4701ea33f41128a5d19ee32c46804cf782f2012467f8cbf13fa29e402486350bca181467b807a99fb015c67e4d0194f2012403d86050bca18d41128a5d02f233fa67ec22514b933e61458cf905ed32c66828cb119f7339c50c408381ea29e41148a47009216844c8822500a6297404182f719fa340403d8d05143233ec4ee8cb102b6335c5418d0782da11a2682c14b029a27f465f89dc9a0711b45414d0182f2012430285e50c6a33fe0dd84b5150d33f604182f7132201fc50c8cf9860629d2041c22901ea020c53f4a798b420f441ea8a7b190229e2041ca47044a29740bc8049051606e431a85e50c0a26440298083079601ec67c8cfb997e27f467bc15719ed33e64ee815b19ef33745414ae18a4614845704cf580ae07ec040800699e732045654cf18132331a677c04f00060362676c05f047633ae2fd8ce98cd21922663ccc700f533963328616910f222c289888699c716942d1853499c3185c664c6650c09331e3038cbb830a0362003c5a1047632dc3238007008e012c2ee89db13ca18f464081f109da279a659c05500ae27ea658c9fd02a62772655c9fb02a6276a4e8c9d1146905060a0803893a307e452f46c3809e01ec65985f08bd3148453841138cc2188207ac0f5043e2a2a07ac0f5022616a42d28231044a0842208c04900f632dc30282f90bca0bdc31a828b03710a7665182f905160bda07ac22901ea04ac66b8a0f19c2044c1058a730b422a9414e8a2b060632f44f9810102a6331c574841119410a766708113041a2a2c671897f041629cc52c804900ae07dc65d86c319620bda07acce10bd228ac6738a0f19920a2c671897f008a044c1058a7301ea177430986311946296414e89f31956054c06c40f599923384089820d1516338c4bf8087008a17a4515855d0aa617c40278ce5004e274407a82290549339e09e8cd6999317a45158cc905ed339602280e319a7013c01389d08bd317a4671897e8bd33384089820b14e608a452c820d1516015c36182f705f217a2361cce102260834545820b14e605e41458cd30d85338e0ed8aa499c3044c10f8cdf8b521694112821499bb16842364cdb8c3a336633486028227044c552462382c601ec659862299af16840924cd5843e0c42666c5dd0be2013a14cc07b0c02177431181648227044c1128a7300ae08a410f8a59151607e40fd8a43134a00ec035812b05320bdc17c8303145617a60458cbb0092058c31186290bba17a4300864d00f608fc1ec8ae4853308945398113043e2a2c0fc8a4303f6269401d806b045229640bc828b053227cc0ed897f19a628ac09e81411999334e02481b90c6217742f880871976334c001804e99a7012406c8cd18372333e30c86610c6d3336507809902a601244e881db12fe009c0438ccb81b2013c30986670be133261818aa4998f331c655c091013232aa663c04705ee0a2c11480dd14b2331630d8179037217b62f68638998712042784cc18c7201ec2f68608997f168465c4cbd85320c0c17b4cbb8b42052c0a68cba994705e40dc4ca188da2bb2361cca113e5044e2d08ca305ee0be4114821f044a29645458a73009205e402b8cb100ee08ec32385dd0c7a07bc65e8aed08d232fc50781170296044c515816d0d8532fe2d08125025205b404f8a2b029a27ca65ec5a102b6055c65dc9f3141e32e604f812899630be46588ae4996f08ec65ac07b0c8e32ce333860099631684047823b0c8e1774300807b078a0f1c6564039807201aa657c5a107a60f3c656cad119022b6a651cca30b46154c2a782b90b31328e1728ca3195a1d7457885a50b46137c2998762995b156c2a981c5099932ae6538a0e995315e42e34ca78b4204a2652c5710b25328e2b885c699430a645524c9f8afa171a64ec2510a7909c6055818f04e132662b68c9899370f841fc4c9984c60a0a64bc5670b9a166264ac56705761672649c183004132461f48436991f15f42e44c8d814a1592645c569094e16e42034c898afa0bb41494c87883a32161f083f69907005400e834899030c841d14b1f8ada0af416c82809637320458f83711635167e2e7859e990331f45908375163131fe333864698fb0e141b78b1c830b198430c4183830606142b24c7b8a66088429e4c798ba2167a63bc5850b3931d61e283dc98e7114c1e14c718ace167a637c975086225ea636c56d035212ba635c45b05c616fa634c45b0b7d319e1c7843498cb0e3c27a4c6388a616fa630c38f0871317e46e841f120931762bb859498b70fb41f7802098b316542a1827298af097417382d098ab10844364c5388421f92628c3db115d) (q (ReplayFast.packedGroup 6 0x3d42d0855b0d76320426a85e10b4a168c29a829c8bc308a42a9855b0b4203d403b81170c160bdc145811b0cbe011c35d8c8109aa015c0bc8ca30c66178431f81f10b4a168c29a8d15199208d456784bd12951aee2d285a30ab6154c5278535099a332456c465f9a221aec02382f7051603d42d0855b0aa6320426a822507462914531801d07aa12f465388850d6a06f465586350bca181432f807b0472145a305c60b0d4a32c235dc22514c9182e08b86bb152e08a435d80f500ee16841d1801d194e29242a9855b0b42320426a85a50b4614e454a84bd1296182c38346bb80ae045c08d8077045203d42d285a30b42156c2a983030a6a133414e89f1199228a40a68ad901161aec64083d5159d222e2d08c8115910a762d08a4f14ae32042908a4d0966252a119c08b010e257208bc077045203d44ce81171a2613b414e808b04660c0c5144233853a2674689817901ea13b4024805900ee16942d182f70516328c31985e10c7e07c411982370a6a222a14ec0f51a2613b467a8117133a0f4402c807704521aec0a68153053a07ec51483030b4a168c2ad85530a6a133468a8235129612d44d18ce714193456442850f110d0a760bc804903e218f431f85dd0bc2191c319829d04751a9616386a4945316942d1855b0aa614d42668cc914511aee024807b0c0218142ee85e50c8e18d404186bb1945344e67a8117133a012407a83d100b201dc1128d131a2a285c0a6807b0c0a179431a8d1712ca076c5388a2f096a05d40dd4d178092053403d86050bca18d430085dd0be2013c0028a71096a06ea68ac11706061a92689c2250116021c50b80fd12c933d64ce80f5023601dc1148cf51a2308944ed4cf589da27c2674cce9047927c62d285a30ab6154c29a84cd13e2332629084b51295045e08d89df0452046c67b85530aba0a9417b811702a6056c2d089ff19922a7a08bc229023633dc11285530aba0a9417b82f901ea0f4403b8a5f19ea264c67389ff01ea089452f84ed133a0f4402c80770b4a168c29c8a9b011e148c08b498783f2261a4cec229133a2922683c027009d33e62d0815302b627e452a8cc99a0e335a4cec0f5045201dc172899d142a0c0c2d285a30ab6154c29a84cd14ae148417f8886933b03d411480770236276402383d100b2022c0a6807b0c0217743238a570a4208fc17c86a5856e0bda08dc225023517a652784bd1589046e08d82290bd21a944ce8a4e996b19a42fd4a87996a08f24cec22901ea16846408a4d0966295a352c0f5023617a42d084b50d4a320456c46a581ea12f425a8ace822f05e402485a1124e215c54381170bba01ec3238605047e179417c863505ee0a2c65145e9997e046c11480f50bd227e425a8a0c8bd303d42f4811b045226743524ae1811e2942352c4ed0d4a337452a499d81ea046c17284bb133a1722543c6010c7a01ec08b81f294f3337456e499d823603d42f484ed0d4b16942d185a10862143c29a89268bd332fc659811b01ea01dc11485a1148a27ec02484bd14c6320466e86a514ca29b41e88157086201ec30086030c0a17742f085e50c8e195431a85e903721aee14582f705f2143c11f45e98b4212f45318c8114ca0f4400885130735104601d806a823732fc07a8077045216842f48c8119ba10441128a4514da27ec53283d700b21a940248cdd14da055c08d807b196e181417c85e505ee18d414581bc8d4b022c0438a1701d2259208dccdd14da10c40ab8059009232fc0fb811b00f6021c0408965131a3404684411b83ee016402486030c0a17842f2861d0caa18d40dd800d0022046c1cb812b074a0174038898c882317a466e8cbf01ea01dc11486a5082213b438389f90d762952383c057009205e404181f10c6619a431f46bb81ea08a403b85e90d4a104427685a10ab6154c21884cd1245104602b8cdd0b42320465f8a07149e2b540ab817907ae10440458087143e03a44ba46a580ae33742d08c81197e1aec2918521046e1a945038a4f15aa055c024808307ae3302382ccc90c691a962d084ed15ba1c1402487070d491c161e88add00ae1c142f286350106295a4cbc16d06211c16302807b02ae282235dccdd197e1c141e884ed0a2e197c2f286350d76295402480828d7716942d185350b421aec49380830e0f10c44fc470580ae33742d08c81197e281c5278ad50092020c1eb81570c6a1794302807b011e2b4a2f4ccbf01ea01dc11485a50b46156c2a984d50bd21c1430585350e0d22e619984a28c1716842918d05046e07b4491805714f229445648a0901060f5430586348e0f33f44a547058bd208a453c85530ab6135465f80f500ee16942d1870513f2020c31885dd0c8e14e4504808f0a462a1a382c5a90b4a17a40f5899d0422063c0d289970452154c2ad84d501ea01dc2d185390e0a22e457085a10e0e01a41d048b980ae16845698cbd149e023c29181790822249408b88528e0b168427688511246252c49f81150a42128c382833300d222e24cec2290aa6156c26a80f50b4a168c29c8cf8932f337c2f482290aa6156c26a8cbf00ee03d42d285a30a7233e40fd89971306267429183730e0e34044aa4d0f829604bc03d80611a1b180433385f88bd317a4112896514c60dcc53445e9844a08a42a9855b09aa32fc07a80770b4a168c4fd8d010bd214d43834d0b8102) (ReplayFast.packedGroup 6 0x343403d4687859e01ec66d8118841308240fa465985e2200a324c09901b1190e02b81ee8c7b0ba417e44118cc2190a106c20d082117be2f786588a9f19742f541d7940232fc4f0412584ae09d205ac0b503ae27c43898cbf0a9e278431e8a1d029a011c53b85a90b4e16840948125003a02740a4868714ee298402b808b0b420e8c55586490456292c3838179096207c428d863f0a3a33a2324ca7714c2015c045864915691a1e65f89e1029a022c02385a104be01a411383a1156a2aac02c864987a21c74543463d8a9e29dc2d08129024a339c04e812b132a26fc0298081005a017c2fd85f90cd2199c324863d0d0e089c11e8ab50e3b148c5564687932a014c53081f102f205dc5258a37039a2a322a7ccbf0b52168c343854f0aba154c38e46878aba154c343871d83820aa2389c9f114021c4c391868785f21c7434347538c7a31fc11d47238b4616a40eb89f114021c4c2a7c2610a9d1c4e4f8855d0aa6070411746138a46215a2a7c71d102d08be15b82a083af02d44f8824103ae2804117854f0aba156c2a985a505d20bc4391871304a20ac43af82a10396071450684a90eb2135c3a941d7845e15742a98cbf0c26074415481d70e3a092c17887128e3b0bc417487ce83af184c1188ab305fa156c2a781d70b4a12a438e82410e451c7612582c904a21d7c3a984e30ec1184e65f822f0aba154c151861304961c7438946138aba154c151822f0c261f3c38ec2f11519184e11782e9151908be120871c816b27c411780b50a9e15742ad85a50c2628044ff81d713ee12a442581950ee62c7c15688170d0f0bb43de46138aba154c65f861305461ef43b58687102d1dae2d085a90b460c2c092816d1085184e65f82310a9e15742ad85530b4a07440eb82a909521ef4425860f102e0b2415e825110b21dcc30988568c1f0bb417e422f816a153c2ae855b0aa616944f8822f197e1dac3bc8a770c1e205c17687bd05520ab40e68773146612a40ca884a8c1f07dc12f8a5d197e277453b876b0b52168c158830d0f7a183c14781cd148d1de63b58779058e205a3bcc5a30b4a08d429e88568ed732fc2d4855d0aa6168c18482a3102e1ef4343c2ed151908be4ff89fd016a27c450081f70b5216842d1822f13ee07e40ff89fb130607d41138017141e01ac2e18a0b08d2338c42b8235102e05b4186422f816a27c44fe81f7039a076c4ad808705e627e450089fd0d0e1a144fd822f02f207cc320863f0cca19a431a86491946020c17684b10c6f08fc28e851a8c1b2aac1e88ab485e706040fa4261858e0c2212fc1f50036329a0c3c17303e902d62ae8553016a0b9413082d704be097412b8187197e0ba4179860d039a28a415487ce8c1b32fc2d4854f0b4215742a982a30ed60a0c04e812885e715742a982f314522c7c151876a85e716a42a7855d0ef21f3c1568280830f07dc2d089fb03ea007c0c3821b044e0e8c4fc89fd141e281c02481b900b20f4431c865d0c12282404782f300f5098613082f105d218dc4ff860d039a075c4ad89f9141a27f40228087194618c43338647047e1494504463793ee27fc2a7855b0b4a12a431b87cf0ffa0654514463785620ab43bc81951101098617882608c2706542718a408c1f07ac1828ce70bc226440fe8a3284c332fc172855d0aa60ba41308613039a0aa43074613997e16a42d0855d0aa6168c3094261997e16a42d0855d0aa6168c130861385461f3c185812502da1fd2130ccbf04c2183e16387ce84c3153c2ae855b0aa6169415482b10572071444684a9110a15c444084d90b2502d616982d504c2097412b860f13e202d2306c1dd03b627f40fc89f6816b07dc500896f149a265465f89e11a1204f450e814d027e26fc02380d90c26186433386610c1a18dc05a8ca30062292c0e78a36949b07f40fd8a3703b229da307c9f11402293450e8ce7132a01f43074a4d810a183e5178045009e17c42f986670cd218c43078ca3149602d44ca81fd03f628dc0e58a76816b168409f89bf016a04ac092413f8b4204fa517c5a1004a009c4ca89bf027f027409f812691170f4c1e783c91116281a514c2b1057a1daa4f8c22d13d7087c00349e384ba0bc416949a384ae0b4a4cec9fb09da281a4c3cc6f12b51aee118822d000d1a961e983cf022d197e12b82728bc317844c3898c8c6716845328c8114c517d633286348bcb021c04089548bc307fc0fd8a2e8bbb189c181c6650be9046e0248d06822f293c6408a4c81bb011c03d8ce101b901de2d08302800f08a407a85a100ee046c08b85e1149e27645708c81008e29341ea8225148a015c00382f705160e8c00e8ca713f2054c04c807b0c0a179430b80dd0607105414ec46d14a9001e2f08229022e293c07a8077023617741128a4500ae16846408a4d07aa154c2ad84d515c2276414e85a50b460be41818a15029a001c29a8a5703da148425988528bbb16846408a4d07aa27640238ae10aba154c1528cf705ee0be41128cf9148a015c03d860114a217742918647047d178608d80f500ee08a42d086a519ee08942f08c810746007418d8ca70c6627944f1836d06d2256407f89ea8c6732cc2d08c810092297c54a89ff02f20f5425e8153037618d42f286051536182e047807a8bc31a9408b8a96853b046c07a807704520a744f889d8853b08a403b81170aa6))) (q (q (ReplayFast.packedGroup 6 0x61c03d86010cce191c08b829113c219542588a4d0b42144c287823f107129361b18ad093c30e640c3829114e633744f0465580f618043338647073626c414581730ed607d40fb823a8733003c0c380ed05220e6231bc1f503ee2a1a1ccc5530ab60d4426a85a10b461694528853915ca12f44918924872f011403d86050cca18d430086670c8e328c2e082ed0c6d061e007835f00aa01140c3807b0c0a199431a86010cce191c08b829114a22ab40bc8ca30b820a2c28d876b19e50d7e0aa8aac830f003c66c411781da29fc007c35f01da003c00380ed0b461694007853906e60a442d08117030e088c53883970b8629321cbc00f030e088c02a804505220dcc07685a30b4a14e408b8a7102aa01ec30186690caa18fc30e81110b420e5a0c3c5a1157a003c08b80ed0b46169429c837305220154022839901ea292c5388523197a12c454389b103ee061a1ccc00f00aa011403d86010cce191c08b80ed0b46169429c82910b420e64291883b047f0ba411f4399801e0a441b980ed0b46169429c811707320dfc4428ac294e3168407a8aa914c2148c6408af08e3b170c52a439798de29cc38e8abf10760f6c1cb43998ab6154c56884d51979045e076800f14ee2a2c66e8cae801f08b411585a1157a0dcc665829100aa01142d0800f1552292c64082271556298403d81790c061704334851b0c3a195428e8a8703ee07ec0fc8995146e00ec037806b074a04ac1cc81ed0239003e07685a30b4a14f402a804506e601ec30186690caa187414885a10a3629c4167811f1076003c00683db0b820e5c08b4a71844e0e245384ccb81da01542d185a514ee0554113822b14ba291c0bc85c10a7a146a491c50b124532f62918aca99632a2c657c5c315052bc655584ed124d2ba6285883a95b32a0c20a89dc959716844938513124903b610e80ec93c3170c4f04abd88da12ea526c46d13c316845658a6d15da320416789e115a91d1e2d088328e0b105406d44bb82aa055c558435f878e33741af40ed843e03b21cdc70500f503b6076839b1559091607a8a4b0b42156c2a98351097a135449188370a16086c4928a61048a07b43a3439b99ba03b41108cca81db33741b9835f01da0e24559435f8b420f241e28a4081db0dcc1108abd15b21684640805502aa011403d86030cd21954148838706be12ec1cd815500aa0a4430186690c3a293465e80ed15d10d7e02a8155008a0c4c0088cef06bd12ee57884ba87370e6c6584af18b86086c5364ad994aa170c52c4abd9596170c5684817902e2962526c5a30b4e11dc14885a1149a12ea55ac21b14c1295e03d8ce101b50a4666e829093d716841d148579a0a214a428c21b14d105f631f817c8ef316841d1831b157917060228cee82fb0b3c02a817c89df17a452b44bb8c02199c2f8802910ad10be1478778852310bc14885a109dd0a46217829101122b7225cca5515da156c2a98acb09aa12f44284291885e2b5425c8ab1052227aa25cc291085e2bb41e88055008a055403d86030cd218fc25c8223195e29b225cc291085e2bb41e8805502aa011403d86030cd218fc52a84b914da13b4167817903e512e62178a5505222bb41e8805502aa0114219821b15060a36146852115d50a3603d86050cca18d454381f703ea05cc4d881b9097612e4146442f852210bc55a85a107460c6c4f585c115c12ad62e185a119022b441b98ae4902f12dc57845c186da2a9a07ac0f5156910be218842f08620a442e0442f93e22aaa148c5a1085e0a44277cc81102d0a462178ad508662b6402a804515ba02241e2822b045a089c52a8ab114da05e40aa807b0c06181433486650c7e18d40f98ca309de0a42319c08700fa2642217c22d19d208ac217843102ae2b6402a85a10c66336c55ccc8107460c6c67a837306fe2ae267acac9157b0db455e4cdb808a2b4c5278089079205e403d89b10c06181433486650c7e18d40f981b909060a42319c2270862336c3194cf38a3a08fa674caad06e62b8256ccad919d208b45704ce995b208b41b98aac95b30b3c674822715b133be25889b099d30b3c66dc37319b3089c5344ccd95da10544f94ccb95ca170c56e4cc199622b6a65ec9f3156a0264167811e8feb170c3fa4cb18b862b52657c2cf02fb13b40be4cad93da10c44f34cab95da10c46374c7f878a2b92637c5a119592b862d08aa9156232042188aaa95b318cc2188a6c959f05fc539499d816a2674507439b89da0e6a2e0c5c315b505f60f985c1086605f255fc2cf001e004408f839503e505fe2e18a6c82fb05fc0be854a952b32f456883cd15b5298e0fc8a6094af05e44d84a4d859e20ca520ccf315a928a6556837315510a46148828d851a152a4f0c4ed107126c666081ba8f670bb43d9476b85da1daa3e3c5a10f8e0bc4407498388be2032014c0450051221618c835c805300a4027485794e60824521484b808a1b0a3afc0450ebd205e1d18acb06360db455f47f589da2b523e7c025004e262409f89b08d4b16843524779808a17dc32e8639037200340028cca8bef01142fb861b19dd1dce1eb8cae8e0b1c140de476b8b420ba43da475f999a18023acc3cf00f5192653b828f13b9187e04c815300ae0b3c14781190c92339430f4723802601ec66c85de8c8b1974322471d8e3a283a104c18104111c761678a728e27) (ReplayFast.packedGroup 6 0x25fc2e1897a800b086c002400f8e26018a002c0050442267466e84ba800b000c0028221133a003c00385a10046009e56d85c30051008e167855d0aa60aa42d08023004e20e41af84ed051e2962013c0230b4211b42188cad051e2952011c2cf0b421ed43de843109da3282003c00712dd003e11085a114c229cc236817e800f07745464005804608844ce802701d2008c110899d001e33741a880270b42001c5558a1d15c203d42768d01000a1bd40978994800f33741a8899d196600ac00382cf19ba16841e884ed0d0a20e4218817d144a19a4301807b00fe00144cf402b859e33741a885a1145632ac68080050daa04bc4d2400f8b4200ac5558aa9048a10c4007402b8aa6156c26a82cf0056293c5628adb097a092442b402b8b4211b4167802b09da170c25c402b8aa6156c26a8ad115da10c42d082cf0b86205c41b4027800616844b7897512fe0b3c276883919ba261a011c00312ca077452f40059a020904684400393e2000c2d08005140204a400e802307462aaa011c003000a02d40118a4b04462984276822b01e9008e02c8003000a075c50085a1025202744df8cd702560a443198a2f023617cc33485fb0046053450e8aad19ce26541d4806080470a44002800314021684094809d137e18cc08d85f10cce180402c804500f60f3c0074005800a168455c4005800602d404180050446278465f87c70106001411189e10b4204a404e82910c66011401189c514ca009c02b875f00f61dcc014c46d15a9008e0418005044627842d08129013a0a44319804500b2008c03d83cf07a23282011c003016a088c02286010cce17c401184ed1a0e26d2011c6010cce17c40228cd2800b000c2d089a70522020c03b80230c6632fc5458083052201dc0118cbf0aba154c1548029000a0f4463f400584be01642d08129012218cc65f804500f6180430286670cca17c430b8851005600143e7804e800b0164022807b0c0a199431a86010cce191c2fc81f7000602d411e8cb70a121dac4d881bd071e00140ba828f00c6275c1058980805701144ee8655148d00a62d08129012232fc30c8a4c8047000c50789e113fa281c50289f900b20f445148087000602d4022807b0c02181433386650be218d401189d3051e0e6c0dc850902e618da011c0870006008c04d811b1351008e00180450052013c4fb8023005606040108319140501de0418291000602d403b822313c232fc31987c719ba27842d08129012232fc1a88a95000602d4022823f00b201ec30286650c2e0d7c1cb84ed199a036a1cbc0450e0a29b21afc77913e508fe0228a6513ce2b5402b841514ad01de53885a108da020c148835f197e18cc2d0812901220d4454a8045085e01ec30286650c2e01dc041829106be32fc21785a1025202443198351152a08fc1cb825f03ee0e62217c55306a2156c26a805915b6279c56a85e9082a1a7a1ccc3510aa6156c26a8045148232dc54384bd1a0a0b9c1cd439794f619244ee8ad900b2037211fc35f0c660d4454a80450fea2b3c1cc805709dd020e1158a710b4211b4148823f0c66089c0228083148a1f3c52a80570d4a1b0a041c291156a08fc65f86330b4204a4113801d072e10bc1b28a7902f2015c02284b10b82020c1e7863913da197414785f6885f10bc4f24397885e276a11fc0030b42281c4fc846d0006089c4fd817900b227f4043823f1416222c1cb4ab584560d7c65f8a71052218cc11387f51517293c53cc42f13cd29c60018a298b42269e236823e8c6702140438cfb0c651fd618b83cd00b216840948091197e011403d86010c06181433386690cca17c42ef86170c6a1fd44d3807793b201dc06d49a78b4204a404e8091197e01140bc8013004e269c1478ca28feb1684094809d136a046c522435f80060de45064291800602d42d08221052203d41af84ed15563204514435f956a0a4610e80030b420a441af8c810746281400e812886bf0a4411085a106be11b43fa4a4d808a27cc5398a5902b20a3c66288508feb086c001823f0732001c30cc5a10252024465f8003016a011402c83d109da29144ed828f01b21864330860700f6021403e8a1719ce26321ccc003047e16840948091197e01145398aed10a2015c3b986190cc2181c1cc807a86bf086c4f042918b4211b411080030b420d7c1d1801d194e0a421afc22106a2000c05a8a9506be086c56780570fea29062d08129012232fc001823f13e6333452c828f01ba0e66042807d07312786001899c800f170c0034851808a27cc32a8a588f8f05644f989e70ef313b44ed4655851e03621ccca2b19ce26921afc0030523283c2e18a0a847f05640ae89ed197e282a001c003010e022453f821f0522000c0438089047e16842ad855314fe2ab45728851059e20e4276851315a620dc640821d09a908fe0018089010e088453f400f88da2ac2001c003001e168411f8ac919022b4c1e78a78847f000c00783cd0ef22b4a08bc76b0f8d03b617d87c6800f1684520400381da000c003822d0007003c5568003022e003c0768291059e168441c85a30b4a14e45748ae48007000c111800f14d1045e1158003801e0d7c02a804500f6180430186670cd217c430e8117155a003c1af805505220b3c08f8003030f01140274117801e2ab40c3811714b2337438e41178732003c1af8055008a)) (q (ReplayFast.packedGroup 6 0x168c1868a1f01160bec3d6823b03da07dc12f8a6480f701ec0ea81db01fa32fc03b8111029e075c5258a1d14ee2acc51b814d0116329c0ba8059022202d4048809d137e00c407689b103760e440b940ed80b212d407a80ed1559053e2d185a9061a32fc2ae85530552016408880b5022e0e4c1ca8cbf00ee05142d08129012202740a78a15142626b41478175006206e40b9c0130a9e18e20a7c5a10252027466b812b02b232fc03b814f01160bec311414f80ee291c4dc8a330c9205d46688022828b32fc4ea89dd13ae053c04582fb196e07dc0fc825f13b501ee001896f00f6050602c8cd7027604ac6738cbf000625a44ac85e512aa255c0238159005a050402f85fb0cd2180c0a289788283000c0fb81fb04be259209fc2230d2208ac1af407b997e000c4b4823312b225740ac82fb000632fc4ac804700b2168466b812b02c618a4330860700f60f3c236897a805701640b9807b14fe022c510402381260362003c003000e07440e9896c800f001465f80030aba154c1548023000e086c6738111016a32fc01581410442169c2d283bf027d05060b48cd680570c140ee802a8237046c08b4095812a277a08ec00312d900ae08b80030b4e16944b1897512b20a3c1c783bf0055008e00180070436001401181dd023904fe54b811706be0e3c015828f148a13b452c411d8b52168c1858005197e15742a982a9152e045c65f8077022202d42d385a500b20e4c1c78a5f13be056404a802b077e04fc5248ca30c721974304861b00f6036404989ad011a271a08dc38f005502561478a48805700ac3e04077808e01244ec4023822202d40018975044225fc276821b12c9001600180050046256c0ea89fe804f095c2a54023800a000c0118005044616a42d28077012a009c0ea81cf04222a5c66e82cf0b4229d454f84310e3207e451a402780ee0014111822b000625a44ba85a30b4a25fc29c8026812b0014111800312ca075452f4077800a074c00181d112d9008e4b781d51519001600280230006256c07e89fe800b337400280231402168c2d4830d13f227f44fa808b140e01640a780491416222c03d86010cce195c17d89f50116281c05a85a70b42168c504847710e20e3c63a85251419008e011809500ed03b60ba808f078a01240a289b10c0212c4333851b0c8e14741138a6304790256546800301fa25ba03bc023000a2aac50e80770c1a03d453b808b0296292c02480550ab6154c2d185a50a6a13345598095096a332421989b1073613ac0bd857d0a95025607a8a770ab6154c2d185a50a6a13345598521159501de5258cdd143a052c02a8a770116012455883cf00f6181c330865b0862141c232804f8af6171a011ccdd004500ae174802a804f000c4b28979059e13b43094023812a33040138023012a00140278cb10b8629542ad85530b46169429a84cd15d6148425a888705d2215a027c00312fe046c57640278b4600142d4830900460254013871d004e32c42ad85530b4616941588535099a170c5758521096a196442b4027800603f44bf4023812a168401380050b42013c0a0846d0b4616a4002830d012a008c0be80ed00ee2952076c5a30b520c342d082fb01da0474439850b19c621d208ec08b0b4616a4186807708660f44024815500aa0a32076c08b0092055402a8aed0ee610c403d811d01da181414586650c6a076c0dc8175148505f651585c3144905062d185a9061a000c2d0896900ee340a04cc049037501de2ae855300ed0256113804f800a013c04a800312ea03f454b409594ca0b3c53d85a90b42168c1868a1f05f611b42d0880f13062b5203bc431023a045c07782a8809f00142d485a10b4a013c03b8a45059e02540a0846902fa026410881db149105f65238a4514a216a42d385a5042a0efc4c483a903f61c5a0a0ca45059e050452a409580ee29141678005148e16a42d085a3061a285417d880f08620a7203bc005009e01dc66e8094828b0f14305409982d6342204ac04902aa02640a282cf02f2050456e83c5012905062d385a3086203fc2388746812b0154541808f00f6180c334861d0c7e07bc0fb8d09028204ac4e5809502310516536811b886203f408e40998b52169c2d085a5042a0efc04c82cf028a046c53f8add03f610c438c41458b52169410a85a11322267c21887190bc2076c08ec5a90aba154c2d182a10612045a08dc5a107521c5c40e81fb08622a0a04cc5a90b4a08542d0855d0aa629744c68a6d14d210c41d48727103a178417881db05421f5203bc005009e16a42d085a3061a01dc236804902aa015408d82cf02f205f430186690c3a18fc0f781f71a120514095811d02320264656417d82e629fc5108add01161d620b9c3c500f6023c0468a18828b16a42d38cff1a11046e2d185a708ee168452e8a1714da0bec218887080ef168c2d48005061a169c2d085a5077e051423685a70b42168c23b811b059e01dc21888328237168c2d3847714ba263450b8a6907520bec42f404f82aa0154001896312f225944b48049011e0f14167817900f6180c334861d0c7e07bc0fb81fb03f225544b0803b009e05044ab806b012a04ac08c404f859e1684236804e8107012430f4077933e289456e812f07521b4a027c5a30b4e11dc00185a1130e20ca015c5a10f7a1ed41c787ae80530fa463340238006) (ReplayFast.packedGroup 6 0xb3c28b47c186520e7a3dec38d09e11ed608a84368f5f0fb41a547ad866a1de6240849c8ee7115423b4649855e19223b5c5710b210fd62a283f509411d7e24481d68eb3136c3a9c47f09391d1e2858cc2842b0b8c281806904291c9e01e80728e3b161435a4719834604fa38bc5d1084e045a382c4290c451bd60ca82008dab02ac1fc46d387b6149a361c58502351ae618b87228d6f0b1c35ac5d102351aa621481168d4b05bc18846a384ba1a7e178818a8d3705bc185463985e218e2348c33707ed1a3e22d83be8d0f141c2e3468585e2171a097cb5316a204bc59246838aee164a340c25504e919de0ca865e8cdb120424f4669871e13c2333c0ab04e9199612e86648bf315b42fc4665822a0b4a316c2db0c59198e1f183f88cc300f4037465d8a2632a20c5c1ed05a106260c4818b0ac9196e5cb812f170105760ae8cba8cb3032409f46578902128232ac23505f9190e0fc86428ca7011c52b465182ee07f4321464f813e0382324c26305c20502323c05d076518fe29f85c48c7307b42858bc88c6f116c03481488c6b10a4141463382de114423d463188fe127a317c42908aa11d2316c24b062118a616181408c470b2412f4621858a180606281408bdb068c09d45e9819a0afc0a044ef813a048a20fc50b0b8d04d62f686b7083e014c2f4866d00aa04d40af86a909de18022f4c5e90d51187e2af81d6883f107c35c84290d51187619083648c3717342df461980a6015c30bc1950409184e2a384a0869f13e429e4347868e00641a74611807a0ed42f8c31b069110e62b0817e883f10e420f869b08a21aa221cc5f1083e1a6c2f1841b087208ca306c44b07d608ca20fc571083e165221dc45f0875182e1f5814485ab0ba416a460980d20f0a303c1a9047d18162ea82510a69180e2b885a68c03174c23d45ff84aa0bb414a45fb8abe09140eb8043063a0d2220fc41f0d3d17e616c85be8bef098c11f45f3867e05fa2f8c6a90156015402981370cda17a62f486828bdb016402b86b50bd7142c27a45e980aa015c16b89e305aa095c34082e505d219dc34782ab05c2175c2f3c16d0615179624680208873015402c83df07d610e22f1c5710b2917862ea82510621177e1fc85410b291776246848b0041176e1638006887310e435145c18aea16522d3c41b0b2908ee068823a8b4b031c119459f816204da2cec41f0b2913be02a80590892114434d84ef0d45166e12b82d68a9f016402b854e8b330af409f458184960c222a7c48109ed13be1f184388013012432986510bda32ec004809889d716ec2de83bc897711340f844b9807a01b2257c3a107460c6c63944ad88aa0522255c03500d912a604f812288f3140c1e0447388f216bc23944a7814a048a0c1c5650306008424581b481b3056414780d888d311642df4465864a0c8c2b2444780ae1a1a222c2e10275110e22983bc850b0a3c0498285199e0362220c399069110ce2aa811a885f098c09d441188ae16fa04dc09b01c1103e0218348881b0e641a6440b8bba05920c2c0db030a0a42204c25705a1101e00f834a878b0974169421386320d92107c2130b76083a02fc05f0bfa0c0e181818687370c641a64399863e0c742b2439784aa09ca1cac5cd18e10a9e040802f03fe0e5214fc29f0ab20a9a1cac05319d90e4e02489b0872301241cd435f80fe343a1adcc5510fd008e0a68022861f0e1c63e41b9809206e2031c05300c5047e02a811e80bf014c02f430d80960d6a0dec0490379036e02380da81b3011c06c406180a60182146c66505190c1e332862c860b199430842878cce0a1a167c64f0cc50aa632e862e853b198431442898cd20a22009c5eb00250a462f38012851b178c00942898bbe004a143c5db00250a160248ca28507159c2cf42818ace31da12fc56718f109162b484a8847f15b4142423b8ada0a1a119c56b0811082e2d0844283e7168422241f18b42111a0f7c5a10881075e2b484a6837715a425741818ad212aa0bfc569095905f62b5840e82f715ac205414f8ad6101a0a2c56b081905062b68282827f15b4144413b8ada0a0208dc5670b3104662b3859c822f159c2cd40f586420d72001c00312d103b6001896e816b1d4c0f840958b02152a03dc5d30a7901de28182108057022c17d823a801f015c0aa82cf023207cc2088620800f0c3c2d88306800b01ec54b800500f62a32002c02b000a335c09d8ce700b204442ae8553197e01ec15180b50b46001c2d483090282045c1c9838f00ee088c4ef804702b202540e785e1146a26ec4c980310102003a04ac00700f629d203bc005022215742a98cbf00f60a8c05a85a3000e16a4184802b19ce169c2d28095077e046a015c07b151a0014003807b023a0164088855d0aa632fc15180b50b4616a41848117072600ac11181cf00ee29d450d8159008e022c17d89d1196d01de02c8cbf13aa27740a282fb027d00ae002855d0aa632fc03d82a30b46001c2d48309197e044405a809500ee045c1c985a1025202444ef815901b23384015407b800e001465f800300f625d45558a7b13ce07540ed8047149e28e41478175037218e432e85ff01da339c66b89990256014c04081ff005e017a076c005000e01ec001897503aa293c0ed8a3902ea2aac65f89e7008e0a3c0dc86310cce191c2ae8553055229ec08880b50b52)))) (q (q (ReplayFast.packedGroup 6 0x109c3114a838492077a53fc5b90a6529ee0ca865694f31fbc53bca190e9129d62c484910ac929ce22f89068cf7116433d44d58abe155c26a4a71891a075a005c0c7001513560e384d48b23106c2c84a6d8b6214e2534c38507020dd461a4a65884223fa52cc27714b21282531c42512652986246819f0489297624681a10489296619680ab0289295e01f814494ab13e44e34a518b9a25ea527c5d5193901f627e807c91fb0f8c1f088fc8e2701243894a4d82d20522525c4970a95184e30982729493010c1a64a4788be23fa522c54d0aa2132a521c45308e129062ac8561099528e62108594934b120c28989a4946f0c0451b82068bcb06ec12283430bc928de0998278946b024c3294a33832a1af2517c5cd144928ae34087f08ed331743b44a2988463172510c589144128962c38a218572046a50fc1c5045d287601d80729437141c4ec4a19832a0e5a11bc327046d285e241851309e128563438532840b01741024a1380ba0ec2507c2fd05da1f6a506c24d042115ce2b98594941709344fe4a09866e111e05884468c43106c3104a078652124a502c18f04e5280e0f484ab043128062ea853c888f111c1fd45df8162177a348c3e10d2127fe190839e93fb069410849fb87c223da4fcc22d0a7119ae2cf866a93ef1744338443588be10d24fac57b08be17224f9c587192927c6213823293db10940a749e7884a11d24f2c42112052786055812485a30ba416849df82be0bfa4eec54904e5276e126821893b315f417685c68ee705b42eb877293af0f8447d49d5822a166a4e9c0b10249271e19489c69197108446549d189ba32924e5c41d1225271e18d81d6938b11fc26b849c937f0f8c1fd469384961a4a04ac255012926e64dc88ee9377161426549b98a1e23a24dac50b0a2624da4d8c50b0a2623aa1bbc24d0a710c3e1bb830e935b117c480461b8ace186a4d4c5d308ed0436127853c8137026c08649a785ca10224d2c355097d267e19a8c86933b106c08b499981621a024cac1b102fd264e2a38274932315141fb498d8e1a02c447949898a1e32a203ec24f00f9261e0c7827892ab02c413a471789c224b235ec0b104f11abe17482fe8d2f06940dd4695866a195a349c1a5043119d627287ac8ce3092c16d82608cdf02c41fe464988360ff2317c24d0a7918861fc84478a9209d20aac155088d02d602b80b48bfb13642fe46198af22552205c3330eb10576024815c850b05641424063805e018a0abc3790815047e0ab811e8c1305ac317443b87d210ea300c4fb0a7917ae170860080c300b403045e988b6182229dc2cb0e2d0e8616c85e8830f0b84310413589ae18c2011c047004501d606286488003186433a85eb074a19bc00086710a021a4a000c00100ea014c02b8059167616b409a821b0a7504d6029805900ae089c59d407987420e7c1f5831b028901d603a80010cea17ac1d2805300ae2cf41cf831b06422cdc1b38b3880eb19d430c82230cde17ac1d28227073e0c8402c8057099e1a5c09a40018cea186435e866f0d2a17ac1d2806f006a01c40958075000201e402a805900ae1abc5be8af7027a061c5c446af84461aba35ec6750c3217ac1d286bd00de00641cf46bd8d2a19be02980570cdd1ab602a80570b3519be35e866f09f2185c3564981844e05e2357c3a500de00d401d821b03c51a5e24184f68ce319c4282805900a6015c10283b109ee063c196847d03011a5628084fd0d27153c357467b818e0512337c6bd09fa19ba30cc6750cf617ae02c80570c3213e427f86950bd61a5a30cc6190d2613ec35786ad12ff016402b85ea8c3318644c0850312fd260e1668c709303153c337497f8a9e1a5233dc05900a60f6c1d746798af6171233ac97f0cf613e433c854f0ce925fe02c80570bd619e24bdc2cd023525e62c286b692eb1584268409b8136043a4b7c03f01a925b622882328053117c014496989ca137c274894290670dcc40e437786ee2c6a187c37716420c3c591437786ee20ca167c8ed066e22f202fc02500bd029e05382ce92cb05d40dc496387d6082a4b0c491004101f62ea853880bf01f402f451785be145a162c2c50235217e22a82e30ba6217a4aec03d00d517f62b98592860f09542a5419b8bfa0c1c0cd495b88ae0512329c14d0116194a389c02d00a60534030807f0e250aa6154819a90a308d4180481d90a20dfc1c18c4486070c0c3134061826601fc0304393827a041a186c55f0289004622b833f0017187c0a24009896e022c004830d001600441c9440b86e220720c3c40b030d018e0ff806290a3214461a495989f21d7a2f7c10102910f762f783dc92af07b462b49558a1e12fa445c50f05da32a2443c4e70b2d215e42b8bee90eb065413c437786e60de41bb8c4c90e707fc543485f89fa16fa42bc38917e921461c48c389073150c13a483390660e1c1c48c469067310c1c58c44903b0dac58a463b89120912269c56d0c750d7e02a835e899f134c2aa84ce902f15c42e246098a061822407c17507251fd61f183f68fab065425147cf89f2075a15ac587056a1ad23e3c5010b7d1c1e1768c8e8c6f0b8c31b463b85c231a229bc44f0b7d145e28081af087310e409d443f89121342167c43f0251047e218811e846f0ca42b241798a6e16b429d4099897a0164276817907260264383863b046e) (q (ReplayFast.packedGroup 6 0x1140eb848b013213e402281d7091615842af8a61030634141e8802101722b4c04480b909f2116c1e181bb013e04f42158106808b060c1e884f914c20cec02280998042116c2358b78808b2b4c022409181be0a92022c4f903060114252833b0bca02e42b0855f1a0a0244044c0a901be119c21582f70bc60222048c4f903060114252833b0bca15542b08d0508b6027c52a83bf027a024415b8cd881230bdc23382490856178c6818b9d17b102266818bd919a630b2022c4f9008a020e2d88c7a808b060c1e884f914c20cec01080b908b601141f98121097618440a3404583060f4427c8a610676008405c824503ea34142158ad308ce295402282b701be32340858361039e07646708098808b119c05c809108b604ac17b83930286020c07580e916022f845de8c0517f62dfc5fe804501120f3c0aa408385ee020c0858be1177a2dcc5ae81cf050a2eca041c2f708ce073404143938172027c1c98109027a1a3a1c9c1db07261a3a1e8c4f906860f42682c4f9149d060e27c818305c609344c08a0a991b16240e28ab095a3122c19e81d68cc303fc0a445ef8376091424583488307092427c807b049213e4530818307ff16c429e41838ad213e43308459049214f42d18bb918b60ffc0dd81d7028a15842aa80c103050ffe3308bb9067a33741248661067a15a427c84590a7a168c5dc806f08360ffc201814901fe17bc0f4818f094a2b442b78d06977313e41a283d095a32b440108c5b1919198627c8661049215a42fd83d10376075c5dc855b0aaa158415b818301be33660e082a49773063c03d8d04820f041c08446618cc22d0e27c824900f524462b88910898b13142b246619a3e2d0c3308cd91a3a0adc569842b1772178c3a74cd989f214f42d18569048a15842aa8441006e0adc0f44b439a3e198410d8cd909f204ac2b482450ab615842aa8441006e2d0a68fc2491a3e15a427c82450ab615842aa8441006e078c11581789a0f16546834cd98356076466c4d218b12134266cc349063210ac1874b4388560adc5698b4319b22ef40fe8ba09a3f063c682cd1f0bc634143cc4d1f95b20e5c56a40838106178c6814ad595aa1fe268ec2091301346e0c589128d77094c0a040038d76000a68cc1f905f9345e19e83ed028933260fc840897a316c40a44bcb89f209125dccbbd17a207ec5a14a5594aa0e8a5c3c2e905a52de60908cc8810730b45bc8bb9170e020c5e54d1583da0802689c1ed0b35344618d80209a1f108c412435f87520d7a686c09301b533d667a87109a0f1e6432f884693d727ac0024d0584e6197c12a87be9a0729cc48e4cfb8cbe20f2488c57b122117fe2be85fe97b333ec3924b9d973a30b417d8bd89a031624676856499cf334c6734cff863233ba67dc7d110321a8c4464cf981c2041267bc2a50146159267ac77503da1ea2679c37107122bf2678c2450ac204ea05fc0bf004133be1328267004133b61348cec99c308b4670802099db09ac0104ce98b8a172c2bc885505d22222673c81905e21f42671c8590a262152670c0df053d337622c8c5b0042030411941298252051a66dc0690d1d3366580805f1685335e062813e8f670ba43d94cd182d611ca5c8c9d919a2171a467cbe117a20bec5c848c5918a117c46747c390160bc43e14cd385da334617487be8fd715c43f545ef88b217bc119447988b611e2666c44f03dd332e174898899930fcc10548c988421e22461c423084223223d1c4230842230a26cc4d909c61e8a488c579122133160b5847a9983136c4a7410783b6041a4ebc3e313ad32fe15e85e0997b325409d4cbb8ec606543d54c798a1631e265bc9130d2222fa3f5c57b0afa1faa659c50b0cf132c62728c78995f135c2848c78995b120c2794cab8abe0fb45584961891e2582653c195093d328e19c814499430654634c27904e602ac2a38c69028932560ce81a7004131fe1168229099d1f9e16385e08b8317043f34c7d89b218c263cc66d0a5207e461a4c7788ba172263ac111028531be22d89dc8c7f18fc2794a218b9a2882634c32d0941318606389f08ccf199c0a14c558902152a4eec4fb0c3520e641c85c8886f277421b4c35890213ca5cbc4db0c610d96232836497130cdc3bc4b81858217aa5bec1a903012d4e16485e096a316b44bd4b3d8a16276259dc55902352cde11a8528875f0e341d74b258a161712591c331190d1db662e876c963713e431d4b158a0e117440b4af789f206ea087c2c7021d2bc61988ae495db142c2934aeb802e007c1a44ae9806e078a572c5950a820fda570c38f07592b6e56985e287a306ac0dd409997f630241e880988cbb23c432e88ec95b31e64211878095ab108c3ed4ad395aa108c5694ad5918a108446f4ad3883a241a04ccc0518122dcc5f88bb317a22ef45fd815b01312b4622c80c7159f19840a34acb890614242794ac983861342562c4e90f4d2b0e2d682448aeb15d42bb87e4957f0cfc18d839e957b011c6784ab9859a0a02526c0c714992ad62c481c50912133250bc38f142d28e62ba8a38943f162450f467988be19e2559c11118c12ac61ae84d0809f142c0274aad89fe0cfc3af4aab8a1613c429f85c6946f08d451b4aa9846a14aa54fc489030118661aa861894e30cfc27f8a70886b0fa421a4a9789d2139c4a24a95867e2a3627f81d69517) (ReplayFast.packedGroup 6 0x25a64b48cc109ce13844a04cc192d2252424a8969198134de00f81f49a6b0b042f94c6389f6174c6314d3387da3232086c5d509fa04324adc34112b5166616c8598855f098c15780c9047d34a61718142885f09142dd842e99b70b7c0d18814999f16b42dd83088bcf175c16e85e697a3135c2934b2d8a0205fa11dc2e104752cae196838d08f12ca627384a2964f16bc53ac5ad077929562818cda9027340c2e242a78ac2155415041bd82660a9a0b9c093051e05ca011c28f0046333c0de47cb8b5e2f4226ac2d914a9131601e8d1083732cac59681b906e22ca2236c42d08d9130e26184c90ac9130626084c484d309a426a8a7483732214593837d1659003600681b88f77031c277430389fa093453f412f860604ba3dcc7b90f960bc440947b985da0ba43dc46f98df20bb417487ba8f9334a43e482f1102134c643586dd01621dea697c45b077934b6167894296f700f45bd4d2b86360d32694c2e905da1eda4c1c5cd1305349e64a823e962f0dcc1b38b1698870df46214d2598ba0e143234d23838a079a68fc2af0bed3476173818a8c1314043044d0d89f614ca683c57b082d31ae2818c6a99c3120c66b4cd98906142466bc1ed09e5334e2d8811a903b0de440e46b9879a1ae2663c00701d20a7a65fc559159131f627c853492eb15644ba4c618b1231822c0c2db0b0131860e284d10ac20a822f2c4ff0bc930160d185f2861b115c19f830d07252fee10b821b043112ee00e83f1024612ea3a3c3bf071a1d1a4cac501068a265256bc48d03420e4a53fc2df03460842056c25b015a09d2238ca7f08e113764be84dd15bd1e761b9837f0f3927962d585b30a791e764f28acc89bb0dcc56644d989b21e6c26e879c946b151c13949e59582010c5bd438793ca0e1c0288bfb16f615ac2b4834d06362a840ee80fd01de2b3456b8a85144e27bc02c83cd14692fee4f28ac106f62b7a1c3cbfb070e279456f4bfb93ca25f25ecc5690ace15b43cf80b10e052ef60b787e697671bfc05888de9757159c2b58ad2973b15b42b3856b15b215a43a7819512652dfe01b839a96f715a42b5839a96f315a42b3856b11ce1394479410f82d2043a5a9c18f0cbd27962b3856b0ada27943c588cd01621bc42b3841b0b6a16ac2b58cc515a5279621185690ad6139c463468f93ca24ea342c57d0d0911a62838c34887b08c434743a38ad60b8c2344327864e10f41d14407802e101a59ac1a5165f14041224ac388ae0cfc0a74a1984b209d2153c2fb054d1f36212817c8c9b00d403740b98a0202e2181c7cd06061932502c4ff0375280622c8144902b0ab421747cd8266193237ecbdd096e2eaa37cc81505e21f3236fc2b10db707140f0464d966a04b4597430382622dea0cdc02f03fe066c031429d853a1932012c02506051b3622886cc873300541cc46cd884a11ea1ccc01d069509b600f801d04da0e62364c0cd027d1b160b482dd0fcd17f602181b4886716b43af431f858606a418f813b0b7616c42198244863f15642b08ac3023505661608158852f33bc01080bb02810a4e0d48489027616ec122415989f206a45308c6d048a08fc18f80410176008206dc293052e056406d45ed8db628042dd85ed0d8a17f437f86c90d9a1bf2364c2c904a21b245a946cd8df6143c15a86cd19520bc436b46c984be03fc0f445fd8d8a1bec50085fd13a21bf22fec4f90bfa1be2362ca010bda1b6c4bc86ff0dbe13f412884f90d8a1be436481e1038a1b345bc86828dbf1b6c36f8a008c6718cc20f46df858e1bf44bc86ff140a1be427f86df09d20f6c6004a058dfe138c65286fe8bdb1b6c0c78a050df217b437d89790dfe15c427385928d930ac415e86cd14321b222f6c1350dfa2dfc63e86ff0bda28bc5d986c896ff0b242fe86fe940b06a43648a0504ae1b5a502c1a9140a1b222f6c5bb0bda1ad412f855901ee0502319c2e50c652dce0f5840892cb0b644b24a4f836e0782500c6db14021b145b98a4f0dfa2dfc37f8ca513a2138c37d863b0df12dfe4bc82c90d6a1bec2ac8555163e091436486f9032a135c5d14b7989b6139c37d89790dfd2dce0c78b9d0df62ef437e8b790dfe17f437c81a916e52de6128818f16fe2de25decb9d0df6063c4e886ff177a04d437c4bbd831e06a436482b517670e5c3664b9d92f21bfc6528a4f09d21bf25bfc2d916e71b5c32f86c884c309442ea826094030b6c1258b730df22de450086fe96f325e416485d10df60c2417289890a7a1bf2500cca509c628025b9c24b05b606941088b5d0dfe329412284890df61374500ca010df92d761648b018446078252ec2b302d2001a52ac2ab19312596155842e8d1f1204347849e897b12f425a8bf485230c54019829092c7112c4b146a9856e0a7a2d2c4590b491a4e1b68c3c8d1f30d40c781eb042118ce118830882e705d40b989648c130b6c349447980d211e22f9c2e119ad17b616c8cbe894b1164630439389fe17ca031c08100c50a162e786088487113c5bc41838a0229720aac5870b9e0aec354413d808e331a090c5d70c65041e0a68d0c81d733bc0c340b9834a18ea054c2df0bd9027e0208348813310944b6408984860862005c4f900160b840d482c119e1002e27c818300160b8c03481a513b5011617485c680172d0c0c1845b09f2011419f800a808b060c1e884f914c2))) (q (q (ReplayFast.packedGroup 6 0x2b6e2c68ada9a03108c46c4245837609141a285dc8c3f0cfc30f8ac28f9f00842ee833b0f9d33fe568833f0022075c2468c048f7b299427d87bd1ab10bd627382f5198b1384662471789ce1c5a662ca3912111ef628387bc997311242df4ae984a20ffa526c2dd1499291e523891681c7038c14f4a6d8baa333c29a409d994602740f843ff8b760ffa1a0c56b18b63402069c5bb14d9030e06980c282fb115c0be8233029e0ce4602417d88ae0fb462d8c05068205f2532c5d31a19163e2e9847189f631ea01fc03f02890e860218ae885eb178c17a88990b1e106c1d082e50ba6171c2e4850708ba11c203dc24d00f522662f1851989ce29921d0c1c50b1208bc28c8d0a85eb139c65c426b87c20e82061c0c30041072617a81c904d6001a3dac3e908be1ed2135c589043e088444c409184d6024265cc4e91472242a64ec1bf033a0792157c1a7055d315e16386a49667099c59945db82de176a594c2ff02be2ca25a7c4250ba6114423a4b3f8ba6114e229847a966705ac256885f18c6193467c4a0d89fa0b8c5064b3188ba323a594cc7708e92c762e98996847708ec11946a58bae1a9258bc50b0879181622a816b028632e40844189831207d2234c4690c09298e2128d268077033401d4a4b8cae2a5a3f3c2e30fcd28062af8d32932f11642128cc492db02c464d48b9822207ac2cd4833832a28d23f3c50300d2085a21ec43d0a510dde27e83768d37106c3fa46938672350205fc0cf017d1a3e15f82d90bae1a6a2fcc4ff08a617e2306c5d705ba265a305c56312d916962898c348b33112c30543a38a020e8a2c8c2e71a32315a2bac2e3042114ee17180690a0608621d0ca4b07ed0c3e06882e11402158c0a0403b874216641338c950076109c21282c705b214ec18785910aea13a427389308aeb14ec16382d90076109c212830f0b2215d4272893c8b2300ec16382d904a2178407f81c303cd15d601d842714c514ee01d8427084a14ec499803b084e16641d08563158a10940c788b9115d14ee163803b084a0b6464c85750b2200ea187c9691ace09443f380ff03cd06ce0d68b210d2631120bdcd43186500ee06685990742158c0bd804319fe08cc22b85af0b720afc2d282670c1a026401d85590a760b6464c8d6900420cf40d98c9d0e321a3c18481d9061d1a3e2b0855904a60b9467b810b039e13444b48c070d1e062c39dc4210e7506ce15f859904ce049c0218cff0dfe247408a8719115e1bfc19687270e9e01745998b3106de0eca01dc121007506b64198b17163900ee06683a10ab214ec2cc818f04ce35a4423803b0086008419e883f09ce0cb4251403b857e0e842b180cd04ce16642ac853b108e00ec0108ac5103e063c0d68517107e0ccc59441ad857e03342cc83a10ac6156429d88470076358c1338a010dae16e40108ac5103e1c6c039805d035a2b4441f41ad89ce0ccc5a7403b92b606cc0d680430076207c41f871b14020ccc36b805d167d35a613283a0802313fc0084c2388b205f25e3cd5f0a4d13b66198c2309da2f1a6b3c22b043a05e2626c4e510b52a5e54b894709ca25421a4c34d0692311e27f863a98870dac6214c3f987e311c1b38c4c9717023c5c54abd80aa2af25c5c08d171501ee27e807a9acb11440be4d6398b6051219bc337076535862d0856507e70fcc6b04d2982d611546944d6187e200821dcc3b90971192e62f893c80570a3c015800d0c951c6616f87189abf0e9c27844118ad61042396c42108461cb225ecc0f097a2ed26aec75d0ec6135c3ab487390e62fc26adc5b90b5a33126acc45312b908ee2b183ed07de325411d4d0b8ab21584266495d877e25741de4ceb884a27844b6462f8b6216ec31782e30db20b6c36e86f10e1a0ba42bd841f0e150d3e12685b1069d018e0318ceb1a152cb62448b2c93c704544f14d57849a0d3a6aac52105f927e610f89f881ab007400c80d49aa704cc1d94d518732328a6a7c12d0d5d341e17489a299ef02840704ce98ac2156411182270999328e09181f0814b0294093441787d2105a649c3e91a0d105e22f8416914b0f6c4524c05817a032c0104b1786e22c5a25dc39d09752b1622b8ca294870b04602444389f6110a505c5530ab6146c26885a1190208b40024817902e33a24edc26b19ed022616d80888beb13f44ed4121884a04821dac5011415036607a83be807f00fc649400d99ca17d400680d8869700f418d83b5069521ce1b88c068103020443948c98ba6290a3d4c4fd07451e561968c868f131e243ca47a7891210fc11584ca8f132b143d482cd0f122b143d487a18b9e046a3c4c789158a1ea446487a70b0a146c3d083630a1e137c1aa8c489a9b10942d24ac591922b146524c75815631d22f3c2b10bcd0e4e24483929a970ba44fa4d4988520b3414147c78ad21f1a464cd470f5223242f14d478852260a23bc5d308a611da6a2c33f12b127f628082db049627f26a1cd43129e144c4a84d438a16143c4a6420780ba081a2fcc5d70bf12f462878bd09a83115c0a74d3f84ae09da69ec13b0ab2045a51aca35093d34ee19a83fc9a73144c6564899854e1332298c33506662262297c5310a5e16fa1bbc5cd06ed1196232835c8bcb006c00f8aeb0bca0d32206c04108191ae602c86b89a4f0b0422880cd046633062b183ed07de349a3e2c7b30f89) (ReplayFast.packedGroup 6 0x4be09f823b041a04ba3cdc90311b6267c497478398022bfc1c18be88ed30cd4303c99109390b162c282c480cb031c03245f59a0e353c092434380da17d2186c30d067e2b5c0d88d6285d70b04303429584ce09940bf833b0686008206bc2eb01ae0a523a6c5b1132d01960b5845505c6052403286371a9a10943d78c228c6718cc0a04741834a140458082108e7b1f843ef8ccb0f6116960f685a48e6f2514445893e8e431c84434886719b2202a39ac51b1811077e11181de8e5b13e46364717867e2812319c5630c651c0603a88ce8d730ab464e44178af6105a01dc2d900750d06245834085370a6c67b417387da2b12024c04902e5179602586b8802f005c2f246fb87121e72148c05905211ba63a784230e6100ee15e86e900751bbe1988b230fea23da375c1c30482077a372c333112d14ee120853a8dc70cd4199881a8103014c04046cf843607822bbc5770fc11a5e07281de895b158c562863287770eec25640c38186325409f463384ca030c4ad8cee8c3f142c31985288b2b0b0467785948bbf056465245c1904a1a8c46d4595852e006c65e458d8b5a16c4108457791de1cdc351882a81370b040b7809a89c303cc23d44b989fe187a253c2db0496315a222c8270fba238c399895710c90fbe4d6891887a309440f3822b045229b211dc4a709de0502067c0d1047502fe06781a7033a02fa067c2e1088a04fc0678cee817f0b8405f8cef02810d1638787890d461dc210cc50714c90566274815909c20d1410c893707a2298c47543d189d205642708345043216344b483d11176108c57843d189d2037c27088030352281419f8a2911d5091618181a3049a088c16081e082b305641228a63043105661228219113213e45688bb919de0562122c219048a0d3e0d48bcb0ac20562122c24509c2139c1a288e11162108c19883f707c22422122c58f09f6226410c83d114c21f3c133815884331384274834501be086440185770b2a1084487403f867e00fa10cc3ef04322c741f7821908b20d1444c84f915a209142ef841b14c2337210cc3ef0d9e08642e98d570b8108661a287170dc613f4126834f0d2e069425c82188dc713f419f86968d9f0fbc2e086cf09f2114412286ea8d9f170427083450d9e1b8c1c083850df61d3432388aa8dc70d142efcc5d0bbd1b3e27c8cff07dd177e27080df0fe517061a284e719890fbe367834509ce13a427083ef128223ac28081a5084606ec19688eb07ee0f8448743ef8d9e0d142c683ef0bbe170437245df8ba6138427386e30bbe355c47046e389c2139c6ab879a8bbf174c6ab842309c2139c2ef870087df1b3c1a283ef0dc61b9617184fd09c2139c470824d034a14ec10c80650bdd1b8e2c685c18016108c2e043ef89c20d143c9834509c223641a280df09c2108c62e83ee8d9f1b8c1a280df09d21384367842307020e143c1873510521f7c47588e90b1e225432386e50dde1b1443346ef84aa3472371c34509c23404367c4e1068a037c367876909c213a41a280df18ba1f7c4018c5915ca063c1968af68d9f138427380df18ba1fea1f7c5df0d9d0d1627384e9068a0fbc2f184210172242a208c50308210fbe396834509d2139c37185e30842242c1f783450dc6139c27485e30842242c5568385070222843a086470ddd0fbe39e8d4d15a20fbc686473d884a356a396c34509d21cb42f1473b835234d2396c42112091ba60d486c8868b0d1403d8345017222620abc81d02ae2c4c1be8b188a3333cc57f837917dd0d1637186e90a3225641a284f90dd72b4453086028dd314643718489152a178c210858d12b20cb400580df0e76314c3748d251139146637185c10dd62c7428c46eb89ce17041c284210702146439e858f09ce227c32386ea8b83317427380df0b811b8e371872d09d2037c3f088cb18b91cb6463872d03521e8c69a872c8f471cb446381a90e5a0b044638a9f0c7613fc6418aeb0b7616e4196813b027e158c055804107fa0fec68883e3013a1e8a3b6c1a9188d1cb639680df0dc613a4211876c8e5b108c4638c59031e2e0454f46e3918e02e42f1858d118e322c4ac832d00162b4c2c784210e5a0e1437186471121322e21188c712b22e061968ae49667112465148c78bc6139c2108423118d18062e98600919f0b042b68b8105c203142ae8b32916b0cc445a484d8d4621320e3c961099903a62448ad103ae2ac40e380e8876b0d3c1da473589c21cd22d3c22103cd0d0619d8a8c85eb122421f8319156103a619e834081bf13a406f40c18222344a01fc45909fe004450280c1007d037e27080df01d228e448740e981d20bd42448a010ae2323419e85a7191516761f086d4885f0abc15b81a91a3e10bc0e4c0bb0bb903a627480df01d2072427088ea8393138406f85710b3a243a074c2f5156a08b411081c90b12071421f8489056e02440f0829f1a46067c07880e90632342c0eb41c985ea2ad411080df18be071415b829f1a4603c407481c9119e21f20d5c1a91029067e0d5819f0041343631d8a6103560082301cc5b0c05342e2dc85ad08f52b6e64c85bd1ac50d0624483450681180e6028098848b00541a28245007f2b442b481d70abe156c2aa803e81bf0bd45a180de82e31dc4174877681bf0bd427c8a610b1a002c15b8d0515b62b445dc8c050042037c30181710211)) (q (ReplayFast.packedGroup 6 0x1e0c5cb84811269125e012868f063e1b9424b8c970ab218a407d8585014a1ee41a386ef85ee1ad2372c68f092e106c28b80a5192e16142ac86290156063c24f46b586c6042224fcb97093e236419a84a0892f1a3c20d851705e6063c18f80a5004a0bdc35a851b092e1ffa35ac025014a1a3c18f85170836202c16285af0b0a069c0ce8297003a1b9422286ef0d69202e0528517031e106c24b46e58dca0fc465146e5891e27fc56444978f06151424086e509ca125c1fb85768dcb128c3b486e48a2f1a3c09d85590a2e046210ec1e9043a079228bc13f01f61a3c18f80a50a2d1ffe31c85f88a2f0d1c28b47d78276156408c4085810a14fc3eb47fb8bbe350c44489d910091e7665b88f084bb213c400894704ba1e72347c7fb034e06a40ce818f004a02942ef8ce70d1e097c3efc4bb052d097e12f82bd0d2a237a347c7fb033a07d42ef802519ce02940d482f7068e1f7c569806d982e01b45e2461f868e314460a8bc300db187c40d881d00d91a0e1a38683182e221c34747fb8ff604ec132856104a604fc06480bb0156009405282f710162f2c2ef8ce703ea030c3ff872904be1e7469d86e915aa1a8c42347ff868e01cc40e8ba5168e305c3ff8bc0903b0cc419a88b690370ccc19a889a90171fec09d826504a604fc06480bb014a009417b85df19ce206c36a81f510160cec14b481b804a339c17b86d503ea030c405872904be19d415e480b80e631445d38c2516922f0c3ffc1fd0dd11a0e56a8c5f09d21a0a3fdc13b04a604fc0558025014a106c2ef8ce70186326c3f047f58d46251a3f0c8311a361d0a3efc0a508551e76427818b0ead030e3ce8738814b009417b80cd0d9205040ce85630ab2099c2ef87e119ce030c0b987df143a02943f4cd0308ce2e0c5b18b4b02621bc44fa86f68fc3109c11985af022d1f7e0b9844b00f2328a130c1a904c11f763f585c68faf1724042847f07dd127e2a2847f07f22362042c49f010a1724647857b0af21fa23e9c1cf12e91f1e12684fd14051ebe1b38c188f470dc41b58c148f3b23c40c5882c8dc7168465c440b8f721be43aa847f093a102c19a86e30fa60b9c42e479b99ce350c5f2460b8c1605023c1c49f09ca14c4250476b8f72128c3aac6f909b61ee23a8c8fd07f11ca625d8020810b1ca404247359a061cd2334c8d50cd2226a3a5c0df0ed51996404870d1256199442d47358fd61722399c3fd119a1b9c46a87b51059038e07180068e530fbc26b8a468dab1d8c4a8885b0d46202235ac8210fae22cc35187288bf317e43aa46398fe220fc49786390e9517e62fc87fe8d4b22d4472468f91ae0cc4454460d91c60cc445945f9909a25122f0c75709ca1d8a25acc4d109d0b660f686d8857b1c0c490884f13c6200212fc5f9100d06ce25a8806821f0d1c0ab4109821217841b6837f1835042660a8b0906e6304201dc01d06990096087825f057a043c012803b0c1a07642f9403b804a00ec06282bd004a0b6426a814104ce05a40708108821f009408785d10365043e08780250076175c0d9403b807610aa0b3c0d102cd0a6e14d8760819f18cc0678346821f0094062810e8c67116422d8346836705a406281b28bc32c2c1b38b0c804b00ec01244b58e1621644f189288967074c4ba4309861212d425b8bf686132ebc2598bb6857f314449e426189f233c20bcc0410699009601282d9057e09842f082bf0baa0b640ec8309045a05e2130c02505b2098415f82510452079a0d9c2bf05b206cc18545e1827e03cc2f0402585b20afc01282470d49187e4788331117d097e15f82d904be1ad407d85590c5110e646187a2804b0af401282d90f3a18cc21c813f0156177c30f4439804a1e74319842b03522a5c21c4633804a0c7c3cd461f8f5e244a2fcc70b10b21994494459d87fa23c221cc2bd180d0cee27f833b087100962ef82f9004908be2c4822e85371ce43d687568367050414d810482af055c0d9451989be13943fd87510d46212228bc7830a2e0e241be8afa8a2f2c141bf8bec8673245422f892a841b146408e4167867218ca097c41517ed04765828c0106e62fd204dc5610655022667e875a80db209c0f68732804b009408e816f0d1e0b6415f86a5045a026c17285d702ce145c10683b9083a1bc4285812f154a03242fc806d11462d14044805d0e85083615f868f02ce08b4106451785ca0ee428b841d0cea24320b3c16f05b20afc352809b0e1a2454479812f07c2107436a411d804a059c20d809b0d1e0b9416c82bf0d4a175c0b785170c3e106c04d868f05ca0b6415f86a50bae05bc09780ab01f604742fc83b90112326c451859d0e85145e17283b90a2e187e02786f08a2f0b6409780ab07f215041f0890d09ca187a1dcc04f119908ee4b48c0e835f07b439c41678836026c16c82bf0d4a05bc3868915047623ca044c2bf05b2145c28081af0f8e0ee4044409b85b20afc35285d702aa10a469e81d90135009615f802502ce24f42158ad311be19d44998bfd0eda3142106c50b1811059e15f842b15a61cd2012c2bf04be0afc38e851b00490216482845f123500964da85d1057e0b6435a8559163e050407b80fb01ce0c445ca8b0716ee0834042814d168a00940b347cf931223a239acd430e691ebe64d88f08f47272c478479d91b61074481459d87b60cc4323423b8b3a) (ReplayFast.packedGroup 6 0x20b2190c50b11021cdc3fe430386060c764d889b88347068c29d421d8f721d4c37c4129819e00143b68085004a177c17b821d19ce0974094831908f20c3c569842b0daa0fd42728c2e84bb29042f5421d891e116c4dd82c502520c6453a41c3866a23c2068c25d0e4215dc59e873c814b02ac35d4005814a0014192831916fa021418780250252007c06780d114860bdc0fa81c3043a17e426f8519127d087627284db126d070e60c8c3309da183419a89b881a3009420540a5800a0c64042830f019e009417b85df01a22b4c21580a481a30c942c281c30999029667382bf18490016042873b010a009417b80a5000a087418e856d0c660d1c06887190a0a16fc25285d8843b029404285eb0137158c04d40a5819e0ca405289bb063e021418d830f004a0bdc07587b9088a1be43aa833518720d5405441678b4214da052c08506360ca4052410f8836043c08c40eb81d61e8c608837d183503ae61087af185102961878b7d08560292067c085019e04a4075845b017e0c64187816709f60ef20b3c0250bbe0c8c18c82f70a3634bc2d682c502cd03ae04280bf010a033c094822b043a03ac1ca8c970ab2050407d85a681d700942ef832319ce03ac39a421d8456021410e851b044e0b14140822103ce16b453f80c50c9a03fc3e5421d810a033c18c830f064604a401282f70bbe059e67380eb062504a619080be819f141c01282f7010a033c22d8129000a087427d89dd14aa34bc1968167017e0d042ef8ce70bd617cc129818f076e126464f8ad4893330746128371185d0ede2ef841b076d0fd642788010fea1d5a1dbcce7092e0cac061436989b62f8a195c3fd07ea0fda181c8c50b950876042851b0bd615642b08ac88253033c0428129043a31bc2a98c96843b021405f8227019e04a418180250bbe0c6c18782f719ce17ac39d82530186125c19a8c190f463042094c085017e0e7400e851b045604a410e85850dc9087601285d91416134a094c45b076e03140944187992e043e2ac818681d711ac66640cf819e0c7c10e80850a2e17ac2b18561094a0d1c19580ea819f087404285eb0e76158c2b0810f019e1262087c025010a087408782f70bd615845218563018a1cec002856d093218cc29783690456079a24cc32b017d029606780a48773128c24f410f804a176404285f314861cec2f582f7043a00142b6810f0c6614142df43698c9a1982087c51b061e043a10ec0850bd6156410e8c970f8232fc28d421d810a02fc18d80a5010a02fc18d830f0855043e3e9810e81531f1417887b3101902960548a69014a30f41b78c38815330fc6218c3b06e230da052c37b06d23112042c0850152158459a808501521564052821d02310d0e5878c1f06e6309a10ec0850e32068c10e42418f72111437c8755066a1d4a052c08503461b242b680a50152157412085170b2a12ec01285df057a339c38c80ab18c606cc1a18335052d0d0e1dc88f2848302140d187c7014a02140d186c9068e177c0768241067725a46a1851b1881090638c81a30482280c2dc85ad0dd6099607d84e0814b021405480a5004a145c13287df03461b2438c80ab05ee0a1c2ef831282f725a40bd431388562b4c2338d0318590a1e3dc84450c1634ea052c08503461b2401282f70a2e177c1a18ce70149098628387dc814b0d1c05280ed9036207447340a5857e305204fc4ab03bd0216042809f0c6a098404f8085004a0bdc2b680a518c613ec2d080050bbe12bc6738d0901d904fe27384db10362d1c45e875d00ba1c22052c025010a029424b8347004a177c673851700e6021405282f7103630645a38595003e0c4c0fa8bc1027e063c32b8761117e017438541998cae1e7209fc5df00a6339c17b826f02762e941298499005e07f40bb80c30ce61c540cc857d0c56152c1f38286813f145c04f813f03520cec2ca425d8f9e23ba09fc0850c6a00942ef808519ce097405285df19ce04fc0c7854511e2267c48945458cda1a542728576827f04fc09d80ab04a6030c19a83fb0a8a127454b8c4d0507062c2f0409f810a029401282f70a2e01cc141831f035204fc09d855904ca177c0fa8ce7013e146c6a18b4d17922ea40fe8ca90eb9027e54f809f06321e9a24fc84f1292220c66589428507021431a80250506125e3dc85df04b90a0e0428025092e127c14185df1a86339c65487fa8c17339c2118444893f125c28b8073010a029401282810bbe339c17b834710362d1c24f818f1496128a24fcaa70ada04fc09d8ba50156158c12985590312030c5e083fb03fa15142f0849c892f02140528025083610a42ef881b0f3a1de42728c4d0bc2223c4ab8808814b109405244458f860ba417687b0852f23f41fd40a5819a182a042c025014a1a3c18f8497010a0e5464b84fb0836154c2ac85850c3618a409d844d0156063c24f844507f2198c4fd40858d1e0c7c04285f9004a0a5c140851b05ee18e43eb40858a2e00943478497063e0a5c14087d7031e06740424517834e196214bc68f063e1e0c2fc8025092e0a5c28d82f70a2e18e617986388f071a3c0128497052e0c7c28b818f033a069c042c7df172e1be404242978b0a0b142d685af0a2e06740d382970fbe2574372c48f19022b2228bc13f043b03ec10e44978d1e0c7c052802505ee145c0c782f3092e260c140851b0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc17b810507ea01b40a0818f034e0bcc12f84bb069a04a20a0c2df047e094c061899f0fc104fe01c834f0282009400282df018a042c09f4141800a0b7c17080250072031413f810b019209f403682f70526177c1fa8141069212ec18941418fba04a4283821b01a504fe2ef83f50cba087419a87588217177c673406d800a0b7c01c806d017e00940628105068e0bdc2d885bb0a7a177c24b821b025101b600282e1018a009401c82df0b6216ec13f80c900e617bc08580fb068e0bdc29e85df0436339c076806d048a1ba2085c10b000a0b8416f80c900e6031401282f7068e1f24087c5df092e03b409f80888217001413f827d0156031401282f705be0a4c0f285df068e088c67380ed161230645e0838b07fa06ba062c039018a03ae2138394818b031400285bb019a00e42d8810b095a03ac11f410b800a00e406680bf018a05cc2d4856d0216162c66084ad047e15940ce8492821700142dd80cd018a00e42d485b10ada330425685330982034612481e6818b00e406680bf000a16f416f82e1004a03446608a630466109c1cc872705ee177c03c8ce70189034606680d081d7076429e40bf83522f2c2b0823e815306a40d38347069a026e18d8d58810b08dc0104039810a00e400285b1085231c201cc25d004a177c04281a3000a0b7c1708039031e06a40d3809b01d602a4196834d097602fc0d940a9804a001416f8085034600e40c781a9013603ac05484ea81d7177c0768141092d02a6012808503460bdc2ef8ce701ea03aa04dca63010900e60128085034600142ef8ce705be0bdc17085bd0b7618ec0878039065a026c054823f0ac6094c1338ca303660af43bc8283096902a61a3832d05c205e425d81b3057a1de4272866481370d1c18d834b02f20d3411f8015006e158c67c812301ea0384085846f0686082c19c81b30e8e0af201cc0050b7618ec04281a3021e00942ef8ce705be0b842de817b007208fc2b1825304ce328c0d982bd01861eb433a809b0e1900e60bd80050b7618ec04281a3021e00942ef8ce705be0bdc17085bd007234241e080ed18262d1c05483a9182900e60d182df05c216ec31d84eb01da07a45848c150072086c1c48245053505ee0bd8025000a16ec2de82e105be02140d1863b021e34240c3823f04a6177c67382f7078603b44ff8c11182a125c06187a306de1da20c3c00502f602142de85b104c905ee04281a3004a177c67382f701ea0422087c085019a08fc2b1809881a333040a2409b89ce3134272880913c624aa042c025000a0b7c2de85b1010a063c13f819d0352069c0bd82c5030e026c087818901a20cac20d8c70821f0bdc28d810e8313026c19a80d0830f316c4f8417b800a0b7c04281a9004a177c0c7817b0daa0fd427281410cda070a0bdc00505be02140d4819d004a16f40d3827f031e358c19685df1266050625180bf152d045e42781ed0ead02fe32b849681371ee422283350ed5021600285bb010a026c11f8561052a001404d823f04a6021425681170a36156401285df05ee16c405f811b02f502fe6738755133a02fa08bc0250bbe0b7c2d885bb058a18ec36a83f519ce139406187ad1275041667387b90c16221a04dc02505ee026c06685df0a36041418f8ad30856350c6738c30820b026c00280cd0156021401282e104820414196817909760c0c1fd83e307c2275c47c89c511ed0416042800505be0b842de85bb020a34241e14105804a026c06682410ddd02fe3dc87690889026e01280050b620b1406682f715a610ac2dd863b0156061a042c0050b62021404d8025000a16c404282c5063e0334120834705ee1ad407d8c7081372cec11f4085804a001417b82df05c216f42d485bb0ada021411f85630ab2099c2ef818919ce026c31d80bf028a1c9c03c80c59946048c3f440bf8c3e1b52042c025000a0bdc2dd85df19ce026c31d80848137177c28d8d431856314444789d910110216055802505ee0334569842b050e0d1c34180ed182d001604280050e02026a054c0a91045026e04280bf020a0014042856d061e0c7c2e7831d07e21b8c1b180c50e3205042828559073a045c666809b08de0eea062c0c501090c761878005010a03142148604861f041412ec51b004a177c17b879a848b2f045d281fd168d041604285eb004a0bdc00281a3010a115439d8a43018a17cc0b580bf0286193c08281cf12ea34dc18c85df19ce2f8c54b84b50bc207b45e0837d1785068e2e782c4830f0a1c5f040cf8a621a92002c085000a02fa054c8610fb21cac4ab88be800b00141228025010a00140c3800b019e177c67382f703460cb418c825d07ea0c3c671875901510c3e61984db043b02a442a41a3803e07d401285df05ee0c3c396818719ce0fd4094cad30856305c0528bc481531d744a686a31009029619a81ae81131d4c3bc894c800b033c0128085000a04a40d1834101120cb405280a9063a0c8c27284db12961d6c42986a31005029637c87b909b60872044c0cf000a021409480a501110c7619085f88113009417b834103460224087c5f906422f92044c30f034634dc01282f7021e0c7419a8c191782136c27280891295043e01280a985ee2f92052c085061e00141a08129004a177c67386f90f72111423f80a90afe043c1f08c9b014a152a191c4a3031e17ca0d7c8f1035e) (q (ReplayFast.packedGroup 6 0x820efc41b1909001602180048397142c55585cb0862341a08cc2c70c5900ee21384a50aae046200ac015007507261eb83d517e5071e17986ce8387006c00a81b4837f140424681a102fd06ce2af899518b506ae0f58aca83531144212860318b60cf40a741a788aa031c19f87cc8187030c20c401194e200420d1c58912b2071417a401186823014008419f89120d04646419d848e071424485890ad22ad450589db1a421b6c0cf831903ae08b466741998b0e046c2d6875f0c76168c2448567038a10fc4ed8319033d06360da85fd14ad062668883be830f1c2c05888f082f71ce405886c682f31de459584f082cf0cd419541578b5a16ec18841538f56135c3d24141884e0a0209fc42713e504ee3368788826b077c108411799aa0c2a043c08f010e2bfa087c24b01370b74163809a8213049463a89a2820b101c1cc84c481e708c430040eb868e2fb2073c47f194d039606a836081a311fc30c40cd84a21b7a006c28f0019032616680ea818b0fb4349404980620122061c153157902ee2858bc68153143c36940a585ba059a04ec6db04422ad2013c3e1004d026e0b483108113144c670408588b22932041c2b3198d01e6171824b0e8101ce2e986e280db175c371404189ca1da2001c00305820102035c091038d010603c82630b12071411782af0122258411684cc800b00f45fd4003800a0b0c18f80030ada01e4131858700d6033415780bb144a04642d180fb081a1ae4020406b800a01e42c382c319a63262002c00500e601b403c82ad01a2000c04180ab00d606740d3827f0b1e2b4c3ef808880d7020c055807300da01e413182ad01a2000c40a808500d62b4c05d80c901121ca40df80c50aaa063404d8a8281131d4446f406b80f2336c00180c900d502161a7806c8107000c03684fb00f20ab40418c9880d716f427d806b015101ce03c800300da0ab4084406d81a2009403c8cdb00da01cc042807901a2336c0128263055a03cc0fa849f1a86146c4b48089014a2f3204dc22501cd0216217807880e70334012807919b60ab406885f700db063c0d48d4300da01cc488804480e72154427813510b501060428b268007000c002c2c100ea001201cc5870f41000e16080050072161c18f800304c615b40208073033a069c04d85af1449026e1f980c31ac101ce16080050072161c0e080c4808300140bd8c988073034400182c1000a336c15780730072026c076809d017603940c7819d05e6010408283f3166504160768ad303320502072c2c1000a07041608005102a03440018039013603b41a3833b013a041414f80e515050416116821f01a5039e072829e813b0344160800519b6000c01c809b01da0abc0398025193217dc2dd85b10b7a063c0ce817905e6041402083f303e212a44fc829e80831874087804081370abc2d082630ada06a40d582eb017604ec04e84408073000c160800504c603341758038808322dc3818757121a250c08b805d06aa2ce2001c2c1000a01042c3811901360b040028041030e068c18f834704c6161c2b680fb01ce0a9415181cb00060d940ab409b85820014020817b102901060c380ab0582001466d80d1034601040d4809a808303440d182c1000a336c0c380ab0082026e0c4809b0e66022426d83850e1222f4323875c80830b0400288150b76068c0c3813f00821cb209fc2c1000a20542dd80d10346061c055813f065a05fc15781c8827f350c0d98439052e04fa0d9cd430ea204fc2ce41a3819a061a0c4c09b12220ccc45e88bf1146136c4d241878582001464c85b1144a0b0400285f7035203440c4818f01da061a0c4c2c1000a17dc06881a9034e06740c78adb065a061e087809a82f716c4512417992d20ee46968631093d04ee2dd85dd02fd02762ab85590aaa04ec2dd85bd02fe02745758d10828322dc3818757040a045e08b894680730fac22580390b3104fe47684830cd104a628f84f0821f128432b847f129901b6447888300da2222020c0410bdd04260668c990b6211c2082c1cb07fd037e06f8592818b098c15085f7043e0312079c1bf03c2086c10f82a70319034603c80df1949031634b82a48187281c04e40bf8a1e2cda04dc947116e250c50b892080f30b04002406d911a32bc392405f8466155c655403980f23542002c039069e01b431a80c5004a001417b82df05c216f42dd810500be026c684805101520d1c08740a998e634ac4ae409b807201b431a805f004a031408282f706c604242c7834680bf00940028039018a01b431a81050b6216ec02f809b03b2098429a409b800a0b8401282f700720314036863505be04142ef805f1a12026c2dd823f04a633a405486011ab203d425940a98bbe0bdc0768347092e030c60c82450e861fac20e826a813703ec0798b3f01da0d1c2778b47182e196c3788071883a1b9a02fc005004a0bdc01c80c500da18d417082df020a16a42dd856d00be09ec0548109017e034202fc005004a0bdc01c80c500da18d417082df020a026c11f81e519d2017c1158a6480bf07a411885df05ee03b41a38071168e2c241228b6100be1c94099830081370b7c17085a90b7615b413e827f0192079405f8109068e026c1a440bf89921192036c00500da0c7c06280250b620b141208039192e15bc2dd8a1480db009400282df018a0b842ef8039027e) (ReplayFast.packedGroup 6 0x6000805500b21a8421d869c8003015402983090ace1744311800302e2109c0178001014a19aa184c0030cfe1ab4345430388ce0fbc60541c78446071a175c4fb0a710b9e2ea87a885bf0cb40558d6485a7000c15740a782d61d346a680c70286029c66842cf800605c2162c4e3041d0b0e1998612825b268c0968124858305dc32142bd849a1802159c2fd0cbe08c40c78b7304210a86176860f05fe08e415042af8bbe1eaa074c58901d1035e2c180d6854b0ed41268980854309544ec8707072e32241eb8151101d086e158858082e305c405d8797021a06c205dc789036205c416d82a10f2212042ef87990436142c21e87790a0602ec3be42a1836202e43c982a102e20ad415242ad849627f40d28b5c85431d9c3c38583004a0bc420f421b892a14740b8821b12f21e4a0b8c78905421e5c28581710eed0a861508a2f0eee1d9c0d882a794360dda152c9d10f3106c63c481b10f2e0a943c8850b19621c3a152c5df0f320a941a2876703330ae40cc42a5854a1e4a0d8c2a50f26177c0d88798854b1e24387808900490a8e6618527074e1272150c78714721e620b8c78705f215ec0b885c685370bb42be85c703cf142c3c440a9832a28da012c0a903ce00944238d0f000631643b84025804a079c0018a2f0ee20e5c3db4025908a0a840f3802505361c6c0d282cd17450a6e151881105420a6c05f88408543137c14d884083cf00940c782a1108a079c27484df108e21042c28b510c750a860c780a9004a2c6c42082a1108e343c2b942a1804a063c5e5855514a1079e0c788450542210401285df0c76079c42342a18542063c05482a5108e343c2cb42a590861424151881115962cdc29381eb0e360f6c3f3881e85430a84054802f054a107441742a5815200bc36b80b1031e02a40178025054a0cb41988a05103d0a9605483fd005d032622b830c815302a442382a5019231743db40c98152211c152874a8153050401280c901510a9615288470836009414d8983015302a442242a5884220ba012c02501a3211c51c882e804b20fc01280d10576288442284e502820a04017841b0ed1034641f8025145e211442080d1105d009614d8841059a00941ca8623108a1f241524025804a1f2417b8368854b0bdc26b8be28547009431142a180061dc214dc58505362944422429b9572106c213802f0536010441f429b9572109c017882f059a1b0c2d687950ebd02a642084df002202a440f40958b9a355a012c427004a1dc416582b50e3a1edc420882f005e0f8404a848310850a5e174888e852b109406a40d189ca0342149c65f10b10a3e22889e6850f144c3c4421d843a1dba141c48b02fd099638f82e90e49098e18484bc82f3142c0bc42019012135c40041b586aa1bc20a3c45b05c601a40a387e682a7007c00c81b4813b13640a9402f851e00bc1008862805f0274147802f0e620a0c3ed8a2f11ba098c51280b90b5a16c413288d684c70a3c14187db145e237415c809d11b2143c131428385262364141828f059a00bc398828702350a4e1478585059a25ec64b88dd005e1cc405c88d7013a16b42d8826485070a3c2e6888b11b9099658b88da813b0994431809d05d22092132c28f040300bc398828304c902760018781051e027410087db05720bf42e382310a8615e413988d9031e1b6a100cc9f013b0a3c01787310a0e0ddc6aa88dc805f0a3c0178863056a17043ed402f851e027446e85cd00061e0401787db05da15f41cb860f0b8e0654118850718fa235a04ec235141e00be46d828f145e20940f6869911ba08d401788df00060ae43c0865f0dea2b2c0c788d7013a2362017c23503da056429482010b2614b4286853f0a86214427b820305ae00bc1af428f8bbe237a143c2830b0e1f6c2bc886305da222c46e868706ed0a0e4fb810d05ca262446e413b946a04ea13dc6fd17c509ae5d8827b110a09aa13dc27b175909fe2e686c284fb13e42e68c7a84f70df45da426b97622ebc1b88bb484cf273c4e685be82f312040bc419d85620672132c97911b1098e28d8c0e828f22e40a3422785ce08ba10ac2270429072e17481ca84c320c446689d30f15097e4c687aa84bb01a41718501034a2fea124c4510f99083e1078854847f0e3c55542058cbe063c17e8409046207ac102422f93c2277c31b420f845e197c11f888905d210240c7825f046207ac0fc875d0492083c17187e7040a016c10888bd129e2534280894304ba0b3c24088ed066e149424e425f847e18f4444425d847e2224174824905c61164129c6af02be0422124c709047e17d4444423f8492043411f85d7127108fe1248671047e20142be82e51a86171a124c75d047e20144a686a310a908fe12482530eba16bc42a823f00ea1e9412b816905ba09d405581430222344c4a64253849216bc42a823f00ea1e9412b816905ba092c3338a5d02220b941694249847e0acc122c169022f0b7408b423f90aa000c11f87a48483146c5df42099222171a071c22309aa0aac4b28209044a038a11fc70904ae25544768121127108de4c984f2845f000c3d2412f981a04bc5bb421d8da202c43f1421b8f2e135c3c8420589fa15d20a9c1530f3d07d62ef880882f710b4233409f82f61c4203cc9fd0c12092c0d28079013d079e2c28b50836316145284141859a05020d0c1b10342))) (q (q (ReplayFast.packedGroup 6 0x188c2148a8b000605c437987ed133200ba00bc1e90056010c2a8854d002e00d40ea84cc802f00ac00b85ab0b6614e403185690ace29144b48acd06de2b7a031c02b002e16ac2d9853500c6010c078802b008615a42a8854d0ace01ba031c02b008615a42a8854d0ace018c0ac806f95ce25a426681d51539018e031802b148a005c2d985ab0a6a010c2b485670ad625a457789ef150a2b7c56683cb008e148c047836715820d1c07f83a5144e053418640638086221407a81030b6616d41de85690ace15ac0c4403580c600ac00b85ab0b6614e42da85690ace15ac4b4861d15de2a1456f8ac1077a148c067402b83d2010c2da85b70b5616cc08180f90056272413383750702270c03189c0805707a403785b3002e16dc01a82c7056e08440f580fd0ace15ac2b6802b0f0a1f8c190825505a220b2015c1e9008601bc2d980170b6e00d40ea821103ee03bc081820103ba288c54089e914a600ac1128aae80df076c0214035808607a407c8103040203f400b85690ace15ac01a873900de077457389e50bc101be2da85ab135e272423d81a0806b080402181e901f20b1c07e8017006a26bc4db89ab039a07e417d89b3044a26f201ac201008607a403882c7006a01bc08180fd0a0e159c2b5809d039a051c0d081dd167e2de418e88f2828f005c540830903f20894535409d947a078c51f8387167e10745bc4071808607a407c8103040203f42da85b70ace15ac0a4830f028e06e404e8a11130a28f40998071070d02762db804303d203e410085b5029203f404e8103061e159c2b5856d032a0b1c3c2877b044a077418441b9802e26bc4db81ff03710c3e2b3856b0ada1ce404f89c9083a1d0a100c30f03d103f60f4804301fa0802187c0fd00850c2600b8aaf15020bec5114201962a08045d585e2840307a402185b50b56040c23a41e9808615a42b58a9915420df41b88a8f16fe2a4a0f1cbab1479077620e838683a3177c48340438086056600b89e48087010c00b81e30ad215ac0ac81d112e225dc524831912e60dc44be41d182b225dc1be897c82b305640e88abb06822b7a0e8c159069615a42b58043002e0e841cd41598df6010c10040638ad615a41a385b50b66018a04ec5690ace15ac5ec88e680c72dec06c4043802e010c53e833903d207e41118a668087010c03181dd03d2088c2b485670ada0c2404e8159041e0c3c15b839703a10c3e0ac856d0ad2159c04e8017032a2524292851f0a362a22184c017150a28fc0fc8a6e83d3088c0318017008616dc2d98211061e15a42b381591ab90776031801703d107362b485670ada0774441406380860734550856702b20cda021c30900860d0c1a284c715be2bbc0318a3f039a2a82031c5230ad215ac1bf8ac1068e2dec1d2806313410d1602184dc8687010c4be43098086005c5424043802e010c4b3838914f9010e18480430a42149457184c7069d010e0218308867328ec0e68a98808715a42b5834106f20e245638abb07360d1c5bd8043074a266c0318a3a861315a42b589770a4a0d041b8897112e60d1c5bd839b074a254c021806312bd0b1626b82c4828f005c0a3898f130a07e44c541a18ad606845ce4201802e078a0eec1950ef507462b48567040100de2ef88f2802f0c2401b8017110a07441a0897083a3077454c801703ba221419c8036802f074401b83090ad215442a6856709a225a4126834512e62b1c0ec8343002d0d1601b830906e20d344bb41d18612074201bc309006d07460e981d112d50c261af85b301ea16d4184834501b10c262b4856b068e0134184838906822aea184c30915bd0d7e02684dd07120d3e1bc8ac6869b077454c434b958e0de456f43438b6a16cc326834301ea0d165bd83bc8687077454981dd06e22a821a0c38306fa25da0c4c0ed151d005e2da85690ad616cc563837d07122adc00b8972806f25f40ee8aa0802f0d1c00a8017006e0622076c5df01d90cee42d850b10b10ce61be8a8e866f146c6a18aa2861f2b7c4be84dd04260c261bf8ac0860f0ba415940d785da035c17e87070116118414c40978af211fc18389d90d020bb42ff870705fe183c04b851508260c3a151c4810545000644580008553095c13a8d130cbe02ac088818f19b2083c31d8a9f0b7213fc56741ab817227f40d5820e804f175c013415b8ba6141c17540218906008206ec15b082a0372123c08f06110686211802e8307121c24282a90025026e42781950ee9009e123809a804315fc01340058916060c28081a1004200140dd43298e2e10aa188c9d90e0e0f5c176825505fa0bfc1cb8c8901160544188432592023524191c5df041d0c862ef886b1a9200ba18fcb5316350a0e19e8282863b2cdc43542a1968600ba000c0010541061600081848533000414c40498002012218dc00110950c4e000872286230004407430f8002194a186c00107b904f6000813c82bb00040ae428980020a22009c00100250a36000828c861700041c840dd80020372184c001150d0b562488ab083fb1b0c2d6863a83f7000c32f878e828f051c0fe81ff14b5051e51681fb1461029607a8bee80b301645eb85251805016628f8521179d015e386850b0e150156055814680a71dfc365805d0e2100062ef830900023524346805500ae0b54012400180021c1435f80010a9e1acc5a1897f0d81) (ReplayFast.packedGroup 6 0x8960ca827905be184a07ec225041e033c13482e905fa000c07e8788840b067c06f4109841e0ba41028108821f177c08743698bbe2eca06fc5df01bd0cee2ef833a8137177c04d41ab8bbe06aa029c5df00a508762ef821c80af177c02b42978bbe0a5a132c5df04c9027e2ef809e836b177c0da425f8bbe097a130c5df04c10d962ef8cf486bf177c65d434f8bbe263215fc5df057d0d362ef8c4c8697177c31743458bbe350a1a1c5df1a610d062ef8b908673177c53943378bbe19f218fc5df12290c762ef88308637177c3c543118bbe2062187c5df10fd0c362ef888e8613177c39543038bbe1dfa173c5df10c10b662ef88c08573177c45742b58bbe1b82155c5df0dfd0aa62ef870c854f177c363429b8bbe1c2a14cc5df0ef50a4e2ef8774850b177c3b7426d8bbe1e12134c5df1119099e2ef87d0849f177c39c42458bbe1d8a121c5df0e9d089e2ef8724844b177c3b042158bbe24f2108c5df0ff1083e2ef88588403177c41141ff8bbe1c7a0fdc5df10b507be2ef87be83d3177c41641e78bbe1a220f1c5df0e2907762ef86dc83b7177c36c41cd8bbe1d0a0dcc5df0e2106c62ef86ca835f177c37841878bbe1b9a067c5df019e129c49d40cf8bbe000c3c48761019e037c0ca8292819f177c0c381b1035e201c0678c8f08ba1dca0d7c5df03622d0c4a881b905ca26240d741b98362179c0c341b18bbe24ea0d7c19d041d061e2ef80030f1206bc0c3812510b106be2ef8121127504262ef885912a2195417f876102be0b8c15985b9021106a62ef87630a161d820d0c1e7055d066e2ef82bf18050626121802a82db0fac01541598b3200aa071c0e305cd05560f7802a828f258c01540a788b210940534139925a09f449b410f813e06bc67a80b105b2061a071c5a3021d037e0a380df0272220a06fc70301be055447380b101c5055649981470242220a0a4c5d30d99051e42781470e06000c2fa879e828f2434427857b0272220c17485c908c6118409c888305d204ac35882ff05fa022c14c4139804e24ca08cc5d702da046207eccc90cbd03be2c8865e81c7049442740df80061e7a067c80705e22162039c86d1a9201ca02ac65f024a063c02a40738bbe21ba00bc01700e501b600b806c8177005c42f409d802e130a04bc01704d1025600b826c8113005c635407d802e16fa038c0170ac9010e6508170803f007c0d4403b889a00aa01ac63d03f20b42015c03b006a00ac16485d1048900ee01d808910e100ee001803b00861d9401a8a2f0f1a28942e780ba8087000c01d804305361e32021c035054e00d401d80031a8e06c201dc03b00f2010a01dc03500e228bc038803b008600d409f88d3133e23ea01dc04309ca01c4021803b00fa08d401a8155012a1de44688c8711e90256015832d06660cd444985e90e5d00ee01a82bb007600aa03ec035008601c40aa82bb06020bf42968529011a0bbc2e1850f0a220c2c1358a35032e0c6c2338bd303a62c0a021c07d0086022401a827d0002246a044cd49006901f648b804305da00d40158b310509010e0218071806a35243f6406f85d20812021c03502aa01bc021803512361d1404a891680df010c01589170e8a0974452851d006a02e415c851b1802300c26f8922808701bc0218917046a00d403884df05fa0ba40cc883680e308d401a82b917aa06641108c0f0a1e0c0a021c043123e00d40cc892500e20224493406f82aa00d2021ca2f006b177c0378043124224ac2728035114e0ccc03e406f80de13f4126853d0ba6247203ec779125101be001878f006a229c02189210e9201a60ca82c280c7065430940439252010c03182a51255018e02180b9041e20f40d58ccb10ed010e0158749008624ac41e892900061e3c12b818b05d221dc16e82a880871d24015883d00de083c58d818f12521a8c3f7865f00ea1e3a01ac02b006a24ac021800b1241010e41e802b00c61fbc034887700861d24113809c80d320f403187ef006a24ac015892900d21a8c3a44069849e085403e4063802e00d449584fb0056116c03182dd0baa16fc04b874900d2093c66f821a812f005c015845b00c600d449582dd1252175427d85bf107a07b433b878f01c60aac52f4063907a21dc174802b00861d24117809c8087010c41e40358056018c490825d09fe24a43a4883d006a18ec0c781fa80c71394015809700c50276001878e812f05e4494403599b2083a015c5df006a1bdc04b802b0bea20f201acd490069025e00180350bbe35243c7402b805600d42ef8d4910ed023e0cd813880f3025c1884035800605c4015802510e217d4379402b80f200d42b880df005501e615a802a80e320d413e883a806b24742538035041e01be3a4883d011224a2021c0030cee1e3a01ac03512561d2441e80030f1e010c33b892080870c7c41e40358e921474001878f005600d44908929033a083c66c883c806b065467d402b800600ac2ef878f0fde010c4908a770056177c3f7857d006a24a428584a71025018e001878f10661d22021c02b0bbe010c3a480030f1e1fbc41e82550d3e24a2021c043058e01e2021c02b0bbe1bdc001878f008602ac05880c911a9010e01585df0fde000c340878e806b00ac01a85df125500d62ef8043006a00ac490810d005629e2021c02b0bbe34144954035800600ac2ef878e8057)) (q (ReplayFast.packedGroup 6 0x2c05d830d04ce15f4077c5c701a7142c06740bb821601bc01582e303f2094a052c0ef048901be015800b03f60c4400081ee806b000c149402b87e6002c00182af080e0a12005c003001605c405d800b00de00ac32f8257006a090a037c00b004900ae00580250056108405d402b805e002e05d8003005609b4005824f03d201bc216400b8056000c1368b4301be002c031402b8176002c001802b01370a4c17480171686026c22e80f2805702ec052800b0a3a0ba40958d07022200ac058843101a500ae1fd89bf07be15040d58c77005504ae5a180df0a3a04ac32f819501a71abc31e8d070116052c11e829d02c90296005807b03fe2d0c05240bb861e2d0c06f800305320c44190800b0176042c13384090afa07ac2e3850703162d0c06f818f032a089c1268a0d01a6077450482e681772d0c06f831100060a64190800b13a6049432f81dd015606540b582270c6e0adc05d83471521062622e8188843b2d0c18740a580c6037a005c00b064205bc187400b8006029400581e904da01bc12781e905421062005c0a5066a002c06f40a588460294217832d043910c60ed83bf04ae00d2217c16f0149087600181710556090c51986bd01be063c57b416f968605ba052c4230006093c136802f1686037c4198875043a2d0c19682b701da0dac1be80a50885108e0018017084607a4216c5f5030d10860018017024a000c00b84fd0841108e001801709fa103c092842181620ba4159c34b0565103e03d8024877f197c10d8278871f13bc1cf42bb824607c2010c037063e192c3488c8501be0cb454f80cf00420c8a094c38f02522b82124c677048506661968248827f14042fd411d857604fc582811d057630041bf888517d904fe51285af0b5a0aec09f82eb077e2bf457f80f506fa2bec18c819904250efe51285af0b5a0aec09f838307122fa45f7831906c203d40ccc40f077e00f40cc839a881f103c31d834685d70bac1bc837115fd0bae1758b04873f0e7c0f8421d843a01e41a1441d832a090a0f9c45d03e50ffe5ed836d17b90f163bc80ce85c32bcc5b5837916cd090615880cf048600940ce81ed068a09020c5c657019d050e00183fe80eb0114067807505c20b8c157824503f6095c14b818a80eb011418680ab02d611540a1811103f60a5c1e281f51a0e01d4157425f85b202ac137812b04be0264124816d065a284c1c780ce883319dc06f441383f60c7c14b809913ea05b2205c2a9061a17d40fd409b837217242a1809b019d101e59e80ce87330e6415c421b83b602c40f441f988aa009410d8455081607e4203830785d20c3a0fcc00308b60c0c10082e70cbe095c2de85b905a218f418381f90611101e2e48541080d1036039831f0caa0732205c4550672086a203cc67019d0ffe65082ae87eb08d4272852c87e7000c14c43f180060c6a1f7c029019d0fb64fa81cc87d705b46a643e3866232121eec323068a32a21ebc003002d0f560fd829700060c3411782ae87a7031c6a680cf1a520f7c559816c877701141dd82ae87a30c741e5c41d19350f0e08881f2877704940fd416f866a037a098c1a1035206541dd410f86fa2d6a022c16f0e0a04840138003094e027c1638131019e01140878b4304a2037c0ab846884070cd464241318262009c05881db04ae048400184a7013e033c08786a3031634e410e82e50646176c33b8251033a037a098c121004e000c253826d030e0f0c11881e9079604c410143cb804e000c09084a7013e344c0674203813e043c10143c380060484136802703d2095c2ed82e5094e027c1e0c18b019d0ef615783db06050eee06781a91a2a0cea1dcc48109421de4272835e876f27840fd43b588d605521d6ccb3019d0ea61d483ad01f9055610781548137037c24084a10316026a1d4c61306060e9e0dc864703610e8608881f0873b042413943998c8e090a1cac2c907a108ce0b6820f04650e4619184db01bd0bae1b98c00855b0c0c4198308851f0c0c5a1833301bd03ce00b81b901e60abc1c5865481e703cc1c582fe81e705c45a180df0ba603cc181815f051e0ccc13689a908e61a6c0d540f382e20ab4157847702be03cc18042ad802e1474105c1b9008b06840224127885a049a015c20b005507ce0f9802a83e307c4015421b889e00aa107c44b005506ae224802a834f168401540dd87a603720c2c2ad035504e609c8322803f069c03240198032007a069c5d305d501b613e800a808f011c0c2401780da0abc086829905260ba410d850709fa083c0158171002e0bf411880d2841f01b4157810d041e0a6210dc06d055e04341c8406d8a3a068403682850d0a0a4a036c0cf072a0a4c1cc82e904360a642d685b100da05c21ccc399083d086e17282e904360a621ccc57b06350e56067802b19660c6a01fc03f02f103a6074832287230a6418d857b0b8e0e2e1748292841f0ba44fa831a808b033c14986a3050a0d94067838b0526033c022829906ca06741074045808a0ba42a1818a871706846568322870f2ab419143779686034216fc0bb01c500fe01f84e501bd035e17680d705fd05f6212817c85370d1428d8969189109a618381da841f30d406f410984ae09540f740fd8606065418440e382e2038c17184fd061e0c1c01240cf81fa033c13480030f12083c084829a841f033c13485f5041d) (ReplayFast.packedGroup 6 0xae041803700de000c002802b00b60214067820b021200ec196833f0772037a01dc005019e05b40ac80ab04ee02f40c7803b07260e3406f8cc3032a06a2042c05b000600ac0028083006e01bc15f8171021202441968159016a09c454f405b800a05b433d832d000600ac01b805b067e033406f405b800a00dc15f816d0cf60cb415c83b300b60212015c06f005600dc07e82b90666085427283c481fb0b6c0d380050822000c00b803701060424002816d041e033c2408a59031e092c2c681eb186a13dc19d838d0742166a079c0050572085428582ab0b8a117419c8243004e01741d740cd8772033a048c3990555020e06680830122033c281806f006e067406f84e501db1de419982b8819b00dc10a4091806e000c037819d01be05c41248024810700dc04182bf000a033404880bb88d6009a048c00500de020c15880cd017616240e2809101da11ac0a340ed82da083c3dd8123028a041404240cd8562027a05dc037033a01ba04fc33902f62ffa041c06f006e06740378037038a0ac405a80cf0006092c00b82db01be027c0c78077026a07ac0418c3505ca102419d40b581be090c01b800302e2065404fc13b0cbe0d3201bc06f0006001408680371a8a115c04f8589019a0714500815305aa063204fc03700de00146a280df013e000c0b88195073900de01b86c5019e000c0868d0501be027c05a837d0176036e18180fd0c2502ee00281d1055600a402e816d07620e341da40b585720ccc0c58195074d00de0678003021a341406f83c5006e19b2052c16d0075027e086824280eb083c0b68c6880df01bc03a810d0486027c6828074813f01bc19180cf01be16940684075858e146c1a2807504760046008800480eb01bc1a2851b058e066a02bc3450a360c8c00280c509720d8406f83910536313c1aa836f00ad01be090800480af2f4418f4055848a0b6402e82a88077083c15d4037866603f2013c16d02a9004e19c85c4800f083c0b6838e800b001400180130a3a082c1eb8005800e009400381e9000a01141e8800784ae09d40038005008a0da2003c027000e001408c8024800f009c02a8027002614740028119006e037c12581f705f2139401d80ed068e0afc29682c702d2064c3bc8b99011602d44d38006806f00140098185019d009e0028027000a0094009851d058e033c01b81c7048609043518210806f00dc01dc01301be139451a403781be001416e826f0026147401b8c57046213940988528806f107406f401380260b1c0024013806e004c01d818f077d004e00286c5002500ee001826d006e0014009810d05e60d9401d8b43008a054c0e186c502de29244b78b548077000c0028013021a00dc067803b052606e40c786a300de0a140d180de80770c8c0098003000a04340678365050e32b201bc003000a004c0868d0501be00dc136824f032a00ec0228d3f03d100ee00280131a0a037c001803704da0434127819515a610ac5d040378026001468280df066a00ec5698c85006d00ee0098005177a00145748012806f004c0028d0501be0cd408686c5000609441fe809f06560fdc3038031032a06442a0854907ca0f9c1c88337051207840668615036e036c1424013842a000c1dd80048017000c1af400580160014009803705a60d3c1e5831e806b0d2c1344013800a004c00182990686049418840138016001403a80a5002600d400181a0806b00d417485cb08ba00ce00180f28027033c01d850b016209e402b82e903ce255422380ad143208dc2a3803309e20c5414880130226191432885430b3e047c2e240b98472058418040578b8e150c4aa403b819e076c02b82b505d2341c0e58aab0b96044401d838d03e501d603a80a583d2000c1908005030e17d41364075819e0014285807503ce076c001829312aa086c35e8447015a152412c80a5046e00cc197828d0a56190416040a587f609d42a38d5e80eb001403a81dd13a60fca03ac005019e0ba420f857b035e000c130400580060014067402b8172037a002c0a500ea00ac0fc80050606080418482e300430ba41294005800a037c010850b09ca0a8a002c021014a01d401581f9000a0c0c10083090396341c0888501027e0e7c4e381f0800b142c0fc80bb000a0ba455585c7047e172c1c6854308ba0f0c5c3400583fe069400240bb8a161b4a052c07500560084190822705ce0c4400182990cbe063c067850b014a1b4c002c5010a160b8c59781bb0c7611f4002832d102e04a40c440a581be13945c4407580ea00ac173802103f20c44067850b03da319427984f50c7e151c1c6845d07860b5a03ac021001600ac11a82fd05d2080411a82fd05d20f6c19d8aa88057000c03a802b00aa005a015c0cf00ea008405280bb005604ac2408204825701d4010850b19ad02ee0678cd906450296067800b04ca06a41048075049e000c0dc82570056067c0e680df07c215ec62a40758622002c010802b00ea07fc19d80a5033e037c1a68b36814b0cec1888b3709be0c8a03ac25d01be002c01080cf069a05e2037c26d15b2059a010c00b05a6002c18681fb052e01bc16c81250cbe063c03a802080df07ec12b822f05a2197c68c82448057042c005806f0056042405d812b029602940fa414b80560424037810b0176052c1e081e282970424085800102570f0411340bb8216)))) (q (q (ReplayFast.packedGroup 6 0x6c155800302e217d406840338036007c0194035800a000c0d382de8017007c00580df01da033a010c16d001d007e00f807b004202d406f802b04ca002c00d82e900d20802010c01f000a2c74001801f0ba60014228801b006a008418e857b084a2ca201ac01b00160a3c04d4021803e006c00585f5010613f4159401f8006007c00d80df006e00d417480210076018c15340378036002c06f81b9077a0fd415740358016037c0ff8201069a0ccc3ea401f800a005c032801b00be006c00580df0bea08041a683330789006e015831100060a6400d804b03b9006e002801f00ca006a00fc0df0056089c18880030cee0a6200dc02b061d002e005801f003600ce17480248017006c01a8339001600ac039835b1925007e00f8003006e00d400d8075006600946a581ae806f006c0b8403580360b3c00d80250056006c183801b006a15ec0e8403580b604444d1403380c6009200dc033006a006a019c3d7006500d601a801f009e01d402f83ad004f17d418e401b806600140018017003600d406f816d004e033c1c68cc3001e0cea00dc033000a117401f801b05ca11b40018233002e02ac41c401b8066001401f803508ae037c0018017003605b4119814f01560cb40678779024a0d3200dc01f006a01d402f801f006600d406f845d002e013c03a84e5007e00dc00d8503146a02e40c7804307b2114c03785b103d6085c03b80670462015a03ac02b00e607743da831080af00ac17e810b19da287c02b406f8066007c06f8035002e002c037805f13aa0c742bd83e9192201e4061406f805607744ea8310808700cc01a80170086013e0158005076e104a021c0df09ca021201fc425000900de00280c502e6000c14a401b806a0014005846f018a0d7400d85530ab627ac11684cb0535006e002801f02fa006c23780c506ba117401a800b019e0a6c01f80970fd600da01fc0df000a141c661846d071a029201bc02b012e042c2e44035857a00ce0018035005600dc14c831b016a00ca01bc035000a109400f845701be033c01b84fb10ea23244ae80ab064e026201bc03501be065400283b9006e09e201ac1b90056089c00f82a70bea07fa00fc035003e0f5a01ac0cf006a007c06f800306ca082c10c8c34806b0b3c00fc02b0042007c137800501be033c01a80e3007e0f5201ac0df004a0ba401a867707d900d6002816d0cf60cb453d8242803f007c010c0a70009007e015831101be007c33b8226803f0014015835b00e609bc0058417034e022407185d8801700ac027801f0016010c1718035061e001422c8020809f001400580650085007e012800b0086001400f83d30401010e06f80350086065451a836b0c25010e0058005014e090a01ac0350006005c0dc40358006002c00280a700160a4c015829905d2001418d80df08b2010a005c003001600ac00b803503ba0c44025c02b000a01cc3da816d001e0c3a01ac00b002e012c27e80350016005c2fa800b081e012e00580df009e000c00b805f0bea07ec18e80790af607bc025833b0b8d012e06f82e505de012c0e2835112ea287a031c12d05fd017e0d782a903b615ec17480ee809f00ac002807303ba0c443da816d061e0f5c007cceb0009002e00580df00560014027800f00c6017c03981dd061a0b9c00182991066065403a82070a4219e202fc00300be0ba40ed405f81be0e2c054805f019d018e0158265009d012e0258323058a0d641ab806e801f013c005802b01be003c11382ef000600ac18482270a3a00140dc82c30666018c180815f0292090a031c3090096018c1d983a9079a0202031c04b078e091a007c04f0016037c0028091035e0ad400181b1032a01d41398063086a117c014825b04b20eac21b800f0c2d024600580df012202b400180da815b002c06f800306d60ab2048c0df0666037c32383710789013e027800b0107020c01580df000a024403981dd05ce15ec4fa805d0b9211741998027071a0ec2048c0df000a00cc0e88003084a089418d403381be00142bd89f50b92083c0b6845d194200ca041c02b000a089c0e682ff0af6057c2e4824308ba2d3a027c00b009d00ee0028083063e27d401d40838056001432a807313ea083c0b68ca107e5013e06f80cf010607340278244810700ac02f8655083e15ec039405f800a0b6418f80290077083c0b681428017037c002803b00be020c04880cf015a0c7c00582d313ea01d2056c4e518f102460e6857b0352171a041c05f005600ec0418227039a0bf42bd82310b8e056c12140838076017c06780df01061204002845700061ef4021c9f502da010a041c02b00e60bf4118809080bf02b41b3805f010502b6056805f0076037c05a8833019e12043de8242816b00ac001838b053102b602f803b01be02b4122883305a502b602f808595da033a041c3c501bd017e1a883910056017a01dc03b01be13940428082812318040e840858056021415e830d05a617d4154408580560aac18780030bea005a041c34d049a1804012406f946a064c0cb80b9015a0c4a02dc00518ee051a01dc351005600ec191805b00bf0b9408582b718c1016e1a8803b0646001463f8be300de016c22b810301f2017a037c1d500b72c441b98c2880770d540da831d07e200ac2fa8072806f02ac0cc402b800a04840e88083004a00ac10882f113e9) (q (ReplayFast.packedGroup 6 0x21e2010c11b0009007e009887c8037109c0024011859a0012004c00500120474002801f17de00445e7802900120a2c00d842901e203ec5b88b5b01260374016401f800a0024145801b085203d45fc8011179e00a400f8aff01e203ec07f8b7116b62e3c049846b029a04f41e78bfe803f0014004804d02390026009802704d6006c01080f101f603fc5b88b5b171e0024258802305ee2f7a004c005003600840788b7101fe2e3c0a68c0100222f3c013826b085200941b18bf917de0f34019800880230014013801f0036109c0ec8aff180200441c18be904260c640058a488053006c043808b01fe2e3a013c01f039e008657f8c0100220e0c4428be8803f001400d802704fe007c07880fb01fe2dc45ad8b8f029a024c014802103a62f3a014c0050036007c0788b7101f62d6c0498b9f006203fc5c7814d004e09fc214826b02ea00945fc802917de0c5c0238033882a00b62358bfe80530014013827f06c5009e01381b703ca00a45fc8b9f004e006c07880fb16e22d6c016803517de0c5c0248032806b00b400d80f116e203ec5ad80ff171e009c1b184b1004600ce10f8bde805b293c013402981ea009c0db8029004b001400d80f517de109c60082eb004a12dc1b580f101f603fc0288b41064a2fa45b88b5b171e17c41a983a50e2500a60f08221099d009e1358005003e009c0fe8c0103a6006c5cf842900522fa424d822b00b224c2014c0050b0a071400d8051084e2a6c00180950691009e00f81d3179e006c07f8b8f01e22dc40a680fb16b6024c0104025800a006c213861101ea2fa41b58bee804300140458b9f0062300400d842704460d8c5dd8bef02ee0dac2f28be917f218441148b41037a2f7a00fc00515fe006c2138c0100220e0c1b18be90b0a07f41a3839b12f600f42d685af01b1006e002828100362ff41098be90702300200dcbfd17de0dd46004017805e35240024013800a0b240108013005e0014311801701ee009c00d8025064a137c0198b5e8037001401486230036008400f841b05f200b44b685ec805b0084482402587c20014311841b00660fe200bc00500260084311841b006600bc00b802d07fa009c014800300260cb41be837f0032039457a4017806a0084009802f0066006c0138029000600b401b80d506c200ec1968331004a22ac45684df002d00ee0028021002600bc01986490c4500d60028021002600bc0198623083600d201bc02705c22dac579821307062d9201ac3cb07fa0cd447f402d80660014016862301f6009c5af810f06e22d5c1098b58805b001401485d10c5a342431180f101f6106c17c8b5b171e2dc45a08093029a04cc016807f02c6189c312830519ca32d405b810707c60182019c0450052007c00982f9005e02c42f6402b8af215ec192402982d200142e881168037001416586230ba2094400d80ff02ae14f2013c9790009009600286b70aaa2a32010c7050009007e00280030e0a05c200dc395000900660d6838906fa0dc45894017988a0db4590401395160012008c2eb10ad003e0a08004801700142c286c305ea10ca003c7e511162412002c003001e005c015800b000e2d0c24a8005019e00441d2825d0192102c05580330a1609e411b812504ea14a40bb831103b6150c20f82fb011d0046067800f002e001c0158005002201cc173831100520082008c007000a002c0078b430a0200440fd831d04020cec1d683db0af60d040d3852709be03a2008c00f000e005c0058b430a020ba45a9863b07b9001e001800f00160a9400780170056004400580050bb20afc009800704660ce40bd8add18960e8c1ad8037075a009c0d740078022002c00280c7017a006419e8405000e0afc01585d9001e002c280833902f6049c56e8b8500fa0d2c08a802480330014065800b017a1774055800f002e14044c3817e80270044005800f0a02001400c82830026100c0df8c0480270afc01585d9001e002c280800500260cb4200801f034e01f41a5800f002e00ac00d830e803f00ac2ec800f0016140419c817b15ba2da403e834b013e04045cd8d530571004e0058005001e05645968911068a004a00cc00f034a002a008c00f0016001456b81b315860694194400f8006002c015800f0032004417340198056003c005821d019e003c0158227061a0014039857b05322c94014845d028e0304188400f8016001400f820f02da00d401d803f1686006402183bd001e0f6c12282a900aa097c09b8111073d003e01a800b007e2d0c002801f02da010c00783bc808700d401f8005003e05b40218303001f003c1004043809e00d401f8005003e05b401d804300ba012c029404f801600fc5a1803b054e0aa40698aa88097003c0ff4043807e001400f816d041e0ecc19689ec807f05c400f803500160014107816d007e345c1cf81111a0e009201fc0350076007c01f800b09f200140558279031e0a0c0038004807f00d415f803503a2033c01d857b01e500ee00f80050076031c00281590016001455f80ba8077001400f83ea806f0c7c1f782d8806b00440054033800a002c26f8386803f002c00f831d0af6117c2e283770675007e015800b05d2352c18d840d00c601b40d7401b8bea0092005c00b003e0094001865f02e1002e06f800b0066139400f801b03a208544fa8003006a10740b8401b803e) (ReplayFast.packedGroup 4 0xd448287e50a1e137c1768be3045a303a000c035000200940078325000e009a007c035004a010c00080370056000c20d800f02e2007c49b80411259007e1aa8203003e24c43538a2b09be143c05f80b3015e0e5c0c184be801f003c0114025808600dc01a841b004a009c1018022804b010c0008003004a0cd4016804b064a136c3bc87888097077c01b402d806e010c01283350096000420d8c85064a136c0758025006e010c19a80010836321419284db0ef2039c01e8553005a1cfc044866f0dd9009601a87f105da147401a800111fe04e41aa8363004a2f72021c035009600ba007c0370836080a000c037083600d4021800f005e007c00181710002013200fc7f700821fc2000c02f0162095400f80410002008a00fc6ab003e035c482404d800605c431080368097006c01b404997da2f9c1bc8afa80770ffc57c4035806a00de00480370076084c024838506de2fd2024c0370076084c439403b806e00ec5f5836706c62fc201dc03706f60dbc1b18be6802700ec19a8012800b0474002404784fa0012022c1fd0009010e13f8004807300e4002403f8d86001201ecc970009004e00987b88077004c22240378502001201ac429000900ce2c3800480631614002402d8b9a0012014c01310f5009e0098072804b004c17b40238026))) (q (q (ReplayFast.packedGroup 3 0x3401880210b46006c00380a1014602740388489002a0124009803a801b005c003c00101e200da001c01d06b900060008003007e16b424481d7110a0004001800f0016073c106400386c6005c01b800f01fe073c0ec800704d6002400f83c9004a000c1aa827b16de2e2c006815c8007003c0c780350006008a012c00f002e073c0c78035000608b4131802382e20e5c3f9401f806a11ac605837117e5005e1b1820c801f00dc000800f037600d400d832d000e00dc20d8c85005d003e0008007006e106c2d680210aaa0604196801b190a005a003c0270002001c022818f006a000c3c383970fc9001e1928001008e) (ReplayFast.packedGroup 2 0x3fc135836304c60024192812f00060724046830b02a205345ba400b800a0002003c001000e00141188001006e03c40e9829f05ca0d8c13182fd0051001e00081c103c1000e5c68b93082a2db2000c00d001e00dc00d80070002002c00180e10012005400c40038002000c070400f845200040708001006e)) (q (ReplayFast.packedGroup 1 0x40028037000603c40038001038a08b435440078006000401981c500a201aa001c46b00060004019803d0a35000e00080370516001c00580f1039e) (ReplayFast.packedGroup 0 0x880010072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24388 : (runProg 6 (evenMask 217) (s24388,get4 s24388 0) p24388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24388 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5497,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6260,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2173,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2173,Z2173⟩,Z3382⟩,⟨⟨(R u7 Z337 7),(R Z5639 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1336,Z6518,Z1336,Z1336⟩,(R u57 Z2512 57),Z4351⟩,⟨⟨(R u76 Z591 76),(R (R Z5797 u48 48) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6844 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2816 126),Z5042⟩,⟨⟨(R u65 Z843 65),Z6036,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1832 36),Z7362,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z3033 57),(R Z5375 u48 48)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5536 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z6332 u104 104),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u36 Z2250 36),(R Z7780 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3446⟩,⟨⟨(R u65 Z427 65),(R Z5722 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R (R Z6562 u28 28) u116 116),Z1389,Z1389⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4623 u48 48)⟩,⟨⟨Z632,Z5826,Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z6876 u104 104) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2885,Z5237⟩,⟨⟨Z897,(R Z6094 u116 116),Z897,Z897⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z7527 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5567 u48 48) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u84 Z1209 84) 87),(R Z6396 u116 116),(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2342,(R Z7817 u116 116),Z2342,Z2342⟩,Z3521⟩,⟨⟨Z473,Z5750,Z473,Z473⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6622 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2652,Z4723⟩,⟨⟨Z689,Z5854,Z689,Z689⟩,⟨Z1756,(R (R Z6996 u28 28) u104 104),Z1756,Z1756⟩,(R u57 Z2940 57),(R Z5282 u107 107)⟩,⟨⟨(R u87 (R u84 Z948 84) 87),Z6138,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1975,Z7652,Z1975,Z1975⟩,(R u63 Z3229 63),Z5432⟩⟩,⟨⟨⟨Z269,Z5606,Z269,Z269⟩,⟨(R u57 Z1254 57),Z6460,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u63 Z2418 63),Z3823⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5774,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u126 Z1545 126),(R (R Z6684 u104 104) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u36 Z2674 36),Z5010⟩,⟨⟨Z772,Z5976,Z772,Z772⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7137,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u121 Z2962 121),(R Z5308 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6200,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2086 57),(R Z7737 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3320,Z5470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z6276 u104 104),Z1103,Z1103⟩,⟨Z2185,(R Z7765 u28 28),Z2185,Z2185⟩,Z3388⟩,⟨⟨(R u7 Z341 7),Z5645,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,Z6530,Z1340,Z1340⟩,(R u121 Z2535 121),(R Z4413 u93 93)⟩,⟨⟨(R u76 Z595 76),(R Z5802 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1654,Z6848,Z1654,Z1654⟩,Z2826,Z5049⟩,⟨⟨(R u65 Z854 65),Z6052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1837 36),Z7428,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z3059 121),(R (R Z5386 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5546 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z6344 u116 116),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2287 76),(R (R Z7789 u104 104) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3472⟩,⟨⟨Z436,(R Z5732 u48 48),Z436,Z436⟩,⟨Z1393,Z6576,Z1393,Z1393⟩,(R Z2608 u116 116),(R Z4655 u48 48)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5833 u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5262⟩,⟨⟨(R u84 Z905 84),Z6108,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,Z7538,Z1928,Z1928⟩,(R u126 Z3199 126),(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5572 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z6412 u28 28),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨(R u126 Z2377 126),(R Z7832 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨(R u76 Z480 76),(R (R Z5757 u107 107) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1438 84),(R Z6636 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2659,(R Z4945 u48 48)⟩,⟨⟨Z704,Z5860,Z704,Z704⟩,⟨(R Z1760 u100 100),(R Z7004 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2947 57),Z5290⟩,⟨⟨(R u87 Z961 87),Z6154,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1986 7),Z7659,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5436 u48 48)⟩⟩,⟨⟨⟨Z293,Z5614,Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z6476 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3868⟩,⟨⟨(R u76 Z577 76),(R Z5779 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1557 63),Z6700,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u36 Z2683 36),(R (R Z5022 u48 48) u107 107)⟩,⟨⟨(R u76 Z796 76),Z5988,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1820 36),(R Z7164 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 (R u121 Z2996 121) 126),Z5322⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6218,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2095 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324,(R Z5476 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5514 u48 48) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,Z6294,Z1124,Z1124⟩,⟨Z2196,Z7769,Z2196,Z2196⟩,Z3415⟩,⟨⟨Z387,(R Z5708 u107 107),Z387,Z387⟩,⟨Z1359,(R Z6540 u28 28),Z1359,Z1359⟩,(R u121 Z2548 121),(R Z4453 u117 117)⟩,⟨⟨Z599,(R Z5809 u107 107),Z599,Z599⟩,⟨Z1658,(R Z6854 u116 116),Z1658,Z1658⟩,(R u63 Z2833 63),Z5206⟩,⟨⟨Z871,Z6060,Z871,Z871⟩,⟨Z1883,(R Z7449 u28 28),Z1883,Z1883⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5397 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5557 u93 93) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z6358,Z1182,Z1182⟩,⟨Z2310,Z7793,Z2310,Z2310⟩,Z3498⟩,⟨⟨Z459,Z5738,Z459,Z459⟩,⟨(R u84 Z1425 84),Z6592,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2613,Z4685⟩,⟨⟨Z657,(R Z5840 u48 48),Z657,Z657⟩,⟨(R u36 Z1723 36),Z6925,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2913,(R Z5270 u48 48)⟩,⟨⟨Z909,Z6120,Z909,Z909⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7592 u28 28) u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3203 126),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5577 u93 93) u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1226 84),(R Z6432 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2386 126),Z3645⟩,⟨⟨Z485,(R Z5764 u117 117),Z485,Z485⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6652,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2663 u116 116),Z4964⟩,⟨⟨(R u7 Z714 7),(R Z5869 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z7058 u28 28),Z1765,Z1765⟩,(R u121 Z2951 121),Z5298⟩,⟨⟨(R u84 Z1001 84),Z6168,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),(R Z7693 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3303 126),Z5441⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5625 u48 48),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z6488 u116 116),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R Z2501 u104 104),Z4243⟩,⟨⟨(R u76 Z581 76),(R Z5784 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1566 63),(R Z6712 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5027 u107 107)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5998,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u36 Z1824 36),(R (R Z7252 u28 28) u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5333 u48 48) u93 93)⟩,⟨⟨(R Z1046 u23 23),(R Z6228 u116 116),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2126 121),(R Z7750 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R Z5488 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5519 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z6308,Z1128,Z1128⟩,⟨(R Z2215 u171 171),(R Z7774 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),Z5714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z6550 u28 28) u104 104),Z1373,Z1373⟩,Z2564,(R Z4561 u48 48)⟩,⟨⟨Z620,(R Z5818 u48 48),Z620,Z620⟩,⟨(R u65 Z1689 65),(R Z6864 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u87 Z2858 87),(R Z5227 u93 93)⟩,⟨⟨(R Z885 u20 20),Z6080,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1895,(R Z7463 u104 104),Z1895,Z1895⟩,(R Z3119 u116 116),(R Z5401 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5562 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1202,Z6380,Z1202,Z1202⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7801 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R u76 Z467 76),(R Z5743 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1429 84),Z6604,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2626,Z4703⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5845 u48 48),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1743,Z6975,Z1743,Z1743⟩,(R Z2928 u104 104),Z5275⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6128,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1968,Z7627,Z1968,Z1968⟩,(R u126 Z3207 126),(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5582 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),Z6448,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2393 126),Z3696⟩,⟨⟨(R Z514 u12 12),(R Z5769 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1539 126),(R Z6668 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2668,(R Z4977 u93 93)⟩,⟨⟨(R u7 Z722 7),Z5964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,(R Z7130 u28 28),Z1782,Z1782⟩,(R u121 Z2957 121),(R Z5303 u117 117)⟩,⟨⟨(R u84 Z1008 84),Z6184,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z2036 36),Z7727,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3315 u127 127),Z5462⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5632 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6508,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2505 u104 104),(R Z4299 u117 117)⟩,⟨⟨(R u76 Z586 76),(R Z5791 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R Z6839 u28 28),Z1606,Z1606⟩,(R u126 Z2809 126),(R Z5036 u48 48)⟩,⟨⟨(R u1 Z823 1),(R Z6012 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1828 36),Z7287,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 (R u57 Z3029 57) 63),(R Z5348 u117 117)⟩,⟨⟨Z1077,Z6244,Z1077,Z1077⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7754 u28 28) u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372,(R Z5492 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6264,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R (R Z7762 u28 28) u104 104),Z2177,Z2177⟩,Z3384⟩,⟨⟨(R u7 Z338 7),Z5641,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1337,Z6524,Z1337,Z1337⟩,(R u57 Z2518 57),(R Z4403 u93 93)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1638,(R Z6845 u28 28),Z1638,Z1638⟩,(R u126 Z2818 126),Z5045⟩,⟨⟨(R u65 Z845 65),Z6040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1834 36),Z7367,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z3034 57),Z5377⟩⟩,⟨⟨⟨Z35,(R Z5540 u93 93),Z35,Z35⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6334,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u36 Z2256 36),(R Z7785 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3469⟩,⟨⟨(R u65 Z428 65),(R Z5723 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z6566 u28 28),Z1390,Z1390⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4631⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5828 u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1700 65),(R Z6879 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2888,(R Z5243 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z6096 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z7529 u28 28) u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3195 126),Z5409⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1210 87),Z6400,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2344,(R Z7823 u104 104),Z2344,Z2344⟩,Z3522⟩,⟨⟨Z476,(R Z5753 u107 107),Z476,Z476⟩,⟨(R u84 Z1435 84),Z6628,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2655,Z4929⟩,⟨⟨Z701,Z5855,Z701,Z701⟩,⟨Z1757,(R Z6997 u28 28),Z1757,Z1757⟩,(R u57 Z2941 57),(R Z5283 u107 107)⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z6142,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R Z1976 u104 104),(R Z7655 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3231 63),Z5433⟩⟩,⟨⟨⟨Z270,(R Z5610 u48 48),Z270,Z270⟩,⟨(R u121 Z1265 121),Z6468,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u63 Z2420 63),Z3825⟩,⟨⟨(R u76 Z573 76),(R Z5775 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),(R Z6686 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2677,(R Z5012 u107 107)⟩,⟨⟨(R Z779 u12 12),Z5980,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z7142,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2963 121),Z5310⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6204,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2089 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5511 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z6284,Z1108,Z1108⟩,⟨Z2186,(R (R Z7766 u28 28) u116 116),Z2186,Z2186⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R Z5647 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6532,Z1341,Z1341⟩,(R u121 Z2541 121),(R Z4415 u93 93)⟩,⟨⟨(R u76 Z596 76),(R Z5804 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1655,Z6849,Z1655,Z1655⟩,(R u63 Z2827 63),(R Z5052 u117 117)⟩,⟨⟨(R u65 Z856 65),Z6054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1838 36),Z7437,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z3069 u107 107) u127 127),(R Z5388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5548 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6348,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7790 u104 104),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3488⟩,⟨⟨Z440,(R Z5733 u48 48),Z440,Z440⟩,⟨Z1421,Z6580,Z1421,Z1421⟩,(R Z2610 u116 116),(R Z4661 u48 48)⟩,⟨⟨Z652,Z5835,Z652,Z652⟩,⟨Z1706,(R Z6896 u104 104),Z1706,Z1706⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5266⟩,⟨⟨(R u84 Z906 84),Z6110,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,(R Z7588 u28 28),Z1931,Z1931⟩,(R u126 Z3200 126),Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5573 u93 93) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1219 84),Z6416,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2380 126),(R Z7843 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩,⟨⟨(R u76 Z481 76),(R Z5758 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z6644,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2660 u116 116),Z4950⟩,⟨⟨(R u7 Z707 7),(R Z5863 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u100 100),Z7006,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5292 u48 48)⟩,⟨⟨(R u84 Z997 84),Z6160,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z7682,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5437⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5615,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z6478,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z4095 u48 48)⟩,⟨⟨(R u76 Z578 76),Z5780,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1559,(R Z6704 u116 116),Z1559,Z1559⟩,Z2731,(R Z5023 u107 107)⟩,⟨⟨(R u76 Z797 76),(R Z5990 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1821 36),(R (R Z7165 u104 104) u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5323 u117 117)⟩,⟨⟨Z1023,Z6220,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z7744 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3325,(R Z5479 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5515 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,Z6296,Z1125,Z1125⟩,⟨Z2202,Z7770,Z2202,Z2202⟩,Z3422⟩,⟨⟨(R u1 Z389 1),Z5709,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6542 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2556 u117 117),Z4531⟩,⟨⟨Z602,(R (R Z5812 u107 107) u117 117),Z602,Z602⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,(R u63 Z2836 63),(R Z5218 u117 117)⟩,⟨⟨Z873,(R Z6064 u28 28),Z873,Z873⟩,⟨Z1885,(R Z7450 u28 28),Z1885,Z1885⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5398 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5559 u48 48) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,Z6360,Z1196,Z1196⟩,⟨Z2313,(R Z7796 u116 116),Z2313,Z2313⟩,Z3500⟩,⟨⟨Z460,(R Z5739 u117 117),Z460,Z460⟩,⟨(R u76 Z1426 76),(R Z6596 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2619,Z4687⟩,⟨⟨Z663,(R Z5841 u48 48),Z663,Z663⟩,⟨(R u36 Z1724 36),Z6928,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2925 u104 104) u116 116),Z5271⟩,⟨⟨Z910,Z6122,Z910,Z910⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7593 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126),(R (R Z5422 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5578 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6434,Z1235,Z1235⟩,(R u126 Z2388 126),Z3649⟩,⟨⟨Z486,Z5765,Z486,Z486⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6656 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2664 u116 116),(R Z4968 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5954,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1770 36),(R Z7072 u28 28),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u121 Z2954 121),(R Z5299 u117 117)⟩,⟨⟨(R u84 Z1002 84),Z6172,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),(R Z7694 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3304 126),Z5454⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5628 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6492,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2502 u104 104),Z4245⟩,⟨⟨(R u76 Z583 76),Z5786,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u63 Z1569 63),(R Z6743 u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5029 u48 48)⟩,⟨⟨Z811,Z6002,Z811,Z811⟩,⟨(R u36 Z1825 36),(R Z7253 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3020 57),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨(R Z1049 u23 23),Z6232,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2128 121),(R Z7751 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R Z5489 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5532 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z6312 u28 28),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2242,(R Z7777 u104 104),Z2242,Z2242⟩,Z3428⟩,⟨⟨(R u65 Z415 65),Z5715,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R (R Z6552 u28 28) u104 104),Z1379,Z1379⟩,Z2576,Z4571⟩,⟨⟨Z621,(R Z5820 u48 48),Z621,Z621⟩,⟨(R u65 Z1692 65),Z6865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z6082 u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R Z7480 u104 104),Z1897,Z1897⟩,Z3120,Z5403⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5563 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z6382 u104 104),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7808 u104 104),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R u76 Z469 76),Z5744,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u76 Z1430 76),(R Z6610 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2631,(R Z4709 u117 117)⟩,⟨⟨Z679,(R (R Z5848 u48 48) u117 117),Z679,Z679⟩,⟨Z1744,Z6976,Z1744,Z1744⟩,(R (R Z2929 u104 104) u116 116),(R (R Z5278 u48 48) u107 107)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z6132 u28 28),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1969,(R (R Z7647 u28 28) u104 104),Z1969,Z1969⟩,(R u126 Z3208 126),(R Z5426 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5584 u93 93),Z247,Z247⟩,⟨(R u57 Z1245 57),Z6450,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2394 126),Z3754⟩,⟨⟨(R Z515 u12 12),(R (R Z5770 u48 48) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),Z6672,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u36 Z2669 36),(R Z4984 u48 48)⟩,⟨⟨(R u7 Z723 7),Z5968,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R Z7132 u28 28) u104 104),Z1791,Z1791⟩,(R u121 Z2958 121),Z5304⟩,⟨⟨(R u84 Z1010 84),Z6188,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z2042 36),(R Z7733 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3317,(R Z5466 u48 48)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5633 u48 48),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1319,Z6512,Z1319,Z1319⟩,(R Z2506 u104 104),Z4303⟩,⟨⟨(R u76 Z587 76),(R Z5793 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z6840 u28 28),Z1614,Z1614⟩,(R u126 Z2812 126),(R Z5037 u48 48)⟩,⟨⟨(R u1 Z825 1),Z6020,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1829 36),(R Z7297 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u63 (R u57 Z3030 57) 63),Z5350⟩,⟨⟨Z1079,Z6248,Z1079,Z1079⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7755 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3373,Z5494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6268,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2180,(R Z7763 u28 28),Z2180,Z2180⟩,Z3385⟩,⟨⟨(R u7 Z339 7),(R Z5643 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1338,(R Z6526 u116 116),Z1338,Z1338⟩,(R u57 Z2521 57),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u76 Z593 76),(R (R Z5799 u48 48) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,(R (R Z6846 u28 28) u116 116),Z1649,Z1649⟩,(R Z2821 u117 117),(R Z5047 u117 117)⟩,⟨⟨(R u65 Z847 65),Z6046,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1835 36),(R Z7389 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z3046 121),Z5380⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5544 u48 48) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6340,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2281 76),(R Z7787 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3470⟩,⟨⟨(R u65 Z430 65),(R Z5725 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z6568 u28 28),Z1391,Z1391⟩,Z2596,(R Z4633 u117 117)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5829,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1701 65),(R Z6891 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2897,Z5245⟩,⟨⟨(R u84 Z903 84),Z6100,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,Z7531,Z1924,Z1924⟩,(R u126 Z3197 126),Z5410⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5569 u48 48) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1212 87),Z6404,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2345,(R (R Z7825 u104 104) u116 116),Z2345,Z2345⟩,Z3524⟩,⟨⟨(R u76 Z478 76),(R (R Z5754 u48 48) u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1436 76),Z6632,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2657,(R Z4930 u48 48)⟩,⟨⟨Z702,(R Z5857 u117 117),Z702,Z702⟩,⟨Z1758,(R Z7000 u28 28),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z5285 u48 48)⟩,⟨⟨(R u84 Z952 84),Z6148,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z7656,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5434 u107 107)⟩⟩,⟨⟨⟨Z290,Z5611,Z290,Z290⟩,⟨(R u121 Z1270 121),Z6472,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2423 u48 48),Z3854⟩,⟨⟨(R u76 Z574 76),Z5776,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z6688 u104 104),Z1553,Z1553⟩,(R u36 Z2678 36),Z5016⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5984,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7147 u104 104),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z2964 121),Z5319⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6208,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2091 57),(R Z7740 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3322,(R (R Z5474 u48 48) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5512 u93 93) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z6288 u116 116),Z1114,Z1114⟩,⟨Z2187,(R Z7767 u28 28),Z2187,Z2187⟩,Z3412⟩,⟨⟨(R u7 Z343 7),(R Z5648 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1352,(R Z6536 u28 28),Z1352,Z1352⟩,(R u121 Z2542 121),(R Z4443 u48 48)⟩,⟨⟨(R u76 Z597 76),(R Z5805 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1656,(R Z6851 u104 104),Z1656,Z1656⟩,Z2828,Z5054⟩,⟨⟨Z859,Z6056,Z859,Z859⟩,⟨Z1871,(R Z7446 u28 28),Z1871,Z1871⟩,Z3071,Z5394⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5549 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6354,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2295,Z7791,Z2295,Z2295⟩,Z3491⟩,⟨⟨Z446,(R Z5735 u48 48),Z446,Z446⟩,⟨(R u84 Z1422 84),(R Z6584 u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2611,(R Z4679 u117 117)⟩,⟨⟨Z653,(R Z5838 u48 48),Z653,Z653⟩,⟨Z1712,(R Z6899 u116 116),Z1712,Z1712⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5268 u107 107)⟩,⟨⟨Z907,Z6112,Z907,Z907⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7589 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126),(R Z5418 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5574 u93 93),Z141,Z141⟩,⟨(R u84 Z1221 84),Z6424,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2382 126),(R (R Z7844 u104 104) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3548⟩,⟨⟨(R u76 Z482 76),(R Z5759 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6646 u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R Z2661 u116 116),(R Z4959 u48 48)⟩,⟨⟨(R u7 Z710 7),(R Z5864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),Z7008,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2949 121),(R Z5293 u48 48)⟩,⟨⟨(R u84 Z998 84),(R Z6162 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),(R Z7687 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3301 126),Z5438⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5618 u48 48) u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1282 u93 93),Z6484,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z4103⟩,⟨⟨(R u76 Z579 76),Z5781,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1560 63),Z6708,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2735,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z800,(R Z5992 u28 28),Z800,Z800⟩,⟨(R u36 Z1822 36),(R Z7192 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 (R u121 Z2998 121) 126),Z5324⟩,⟨⟨Z1032,Z6224,Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326,(R Z5481 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5516 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z6300,Z1126,Z1126⟩,⟨Z2207,(R Z7771 u104 104),Z2207,Z2207⟩,Z3424⟩,⟨⟨(R u1 Z392 1),Z5712,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6544 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2560,(R Z4539 u117 117)⟩,⟨⟨Z609,(R Z5814 u107 107),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6858 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2842 63),Z5220⟩,⟨⟨Z882,Z6068,Z882,Z882⟩,⟨Z1888,(R Z7452 u28 28),Z1888,Z1888⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5399 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5560 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,(R Z6364 u28 28),Z1197,Z1197⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7798 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3501⟩,⟨⟨(R Z461 u12 12),Z5740,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1427,Z6600,Z1427,Z1427⟩,Z2620,(R Z4695 u117 117)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5843 u48 48) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u36 Z1726 36),(R Z6936 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2926 u116 116),Z5272⟩,⟨⟨Z915,Z6124,Z915,Z915⟩,⟨Z1957,(R (R Z7595 u28 28) u116 116),Z1957,Z1957⟩,(R u126 Z3205 126),(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5579 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6440,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2390 126),Z3663⟩,⟨⟨Z491,Z5766,Z491,Z491⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6664,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2665,(R Z4971 u93 93)⟩,⟨⟨(R u7 Z719 7),Z5956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),Z7110,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2955 121),Z5300⟩,⟨⟨(R u84 Z1004 84),Z6176,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3305 126),Z5456⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5629,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6496 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2503,Z4291⟩,⟨⟨(R u76 Z584 76),(R (R Z5789 u48 48) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u87 Z1584 87),(R Z6746 u116 116),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5032 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6008,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1826 36),(R Z7254 u28 28),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u57 Z3021 57),(R Z5338 u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6236,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2145,(R (R Z7752 u28 28) u116 116),Z2145,Z2145⟩,Z3353,(R (R Z5490 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5534 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z6316,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u36 Z2244 36),Z7778,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R (R Z5718 u48 48) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z6554 u28 28),Z1384,Z1384⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4595 u48 48) u107 107)⟩,⟨⟨Z623,(R Z5821 u48 48),Z623,Z623⟩,⟨(R u65 Z1694 65),(R Z6867 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2878,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z6084 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z7483,Z1902,Z1902⟩,(R Z3121 u116 116),Z5405⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5564 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6386,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2332,(R (R Z7810 u104 104) u116 116),Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u76 Z470 76),Z5745,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1431 84),(R Z6612 u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2632,(R Z4711 u117 117)⟩,⟨⟨Z680,(R Z5850 u48 48),Z680,Z680⟩,⟨Z1746,(R Z6977 u104 104),Z1746,Z1746⟩,(R (R Z2930 u104 104) u116 116),(R Z5279 u107 107)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6134,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1971 u104 104),(R Z7648 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3209 126),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨Z267,Z5598,Z267,Z267⟩,⟨(R u57 Z1248 57),Z6452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3756⟩,⟨⟨Z519,(R Z5771 u48 48),Z519,Z519⟩,⟨(R u126 Z1542 126),(R Z6680 u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2671,Z4989⟩,⟨⟨(R u7 Z725 7),Z5972,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z7133 u28 28),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2960 121),Z5305⟩,⟨⟨(R u84 Z1013 84),Z6192,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2054 u48 48),(R Z7734 u28 28),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3318,Z5467⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5635 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1320,(R Z6514 u104 104),Z1320,Z1320⟩,Z2507,Z4305⟩,⟨⟨(R u76 Z589 76),(R Z5794 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6841 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2813 126),(R Z5039 u48 48)⟩,⟨⟨(R u1 Z828 1),(R Z6022 u116 116),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1830 36),Z7337,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u63 (R u57 Z3031 57) 63),(R Z5366 u48 48)⟩,⟨⟨Z1082,Z6252,Z1082,Z1082⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7759 u28 28) u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3375,(R Z5495 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5504 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6272,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2183,(R (R Z7764 u28 28) u116 116),Z2183,Z2183⟩,Z3386⟩,⟨⟨(R u7 Z340 7),Z5644,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,(R Z6528 u116 116),Z1339,Z1339⟩,(R u57 Z2522 57),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u76 Z594 76),(R (R Z5800 u48 48) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1653,(R Z6847 u28 28),Z1653,Z1653⟩,Z2825,Z5048⟩,⟨⟨(R u65 Z849 65),Z6048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1836 36),Z7392,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z3048 121),(R (R Z5383 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5545 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z6342 u116 116),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u76 Z2284 76),(R Z7788 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),Z5730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z6572,Z1392,Z1392⟩,(R Z2607 u116 116),(R Z4649 u48 48)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5832 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5260⟩,⟨⟨(R u84 Z904 84),Z6104,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z7534 u104 104),Z1925,Z1925⟩,(R u126 Z3198 126),(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5570 u48 48) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u84 Z1213 84) 87),Z6408,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2346,(R Z7828 u116 116),Z2346,Z2346⟩,Z3545⟩,⟨⟨(R u76 Z479 76),(R Z5755 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6634 u104 104),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2658,Z4935⟩,⟨⟨Z703,(R Z5858 u117 117),Z703,Z703⟩,⟨(R Z1759 u100 100),Z7001,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2946 57),Z5287⟩,⟨⟨Z958,(R Z6152 u104 104),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z7658 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5435⟩⟩,⟨⟨⟨Z292,Z5612,Z292,Z292⟩,⟨(R u121 Z1271 121),(R Z6474 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3866⟩,⟨⟨(R u76 Z576 76),Z5777,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,(R Z6694 u116 116),Z1554,Z1554⟩,(R u36 Z2680 36),Z5019⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5986,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u36 Z1819 36),(R Z7153 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5320 u48 48)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6212,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2093 57),(R Z7741 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3323,(R Z5475 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5513 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,Z6292,Z1123,Z1123⟩,⟨Z2188,(R (R Z7768 u28 28) u116 116),Z2188,Z2188⟩,Z3413⟩,⟨⟨(R u7 Z344 7),Z5650,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z6538 u28 28),Z1358,Z1358⟩,(R u121 Z2547 121),Z4451⟩,⟨⟨(R u76 Z598 76),(R Z5808 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1657,Z6853,Z1657,Z1657⟩,(R u63 Z2830 63),(R Z5201 u48 48)⟩,⟨⟨Z864,Z6058,Z864,Z864⟩,⟨Z1879,(R (R Z7448 u28 28) u104 104),Z1879,Z1879⟩,Z3079,Z5395⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1177 87),Z6356,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2308,(R Z7792 u116 116),Z2308,Z2308⟩,Z3495⟩,⟨⟨Z450,(R Z5736 u48 48),Z450,Z450⟩,⟨(R u76 Z1423 76),Z6586,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2612 u116 116),Z4683⟩,⟨⟨Z654,(R (R Z5839 u48 48) u117 117),Z654,Z654⟩,⟨Z1717,(R Z6922 u28 28),Z1717,Z1717⟩,Z2908,Z5269⟩,⟨⟨Z908,Z6114,Z908,Z908⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7590 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z3202 126),(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5575 u93 93),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1223,Z6428,Z1223,Z1223⟩,⟨(R u126 Z2384 126),(R Z7851 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨Z483,(R Z5761 u48 48),Z483,Z483⟩,⟨Z1461,(R Z6648 u116 116),Z1461,Z1461⟩,(R Z2662 u116 116),Z4961⟩,⟨⟨(R u7 Z713 7),Z5866,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),(R Z7014 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2950 121),(R Z5296 u48 48)⟩,⟨⟨(R u84 Z999 84),(R Z6164 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),(R (R Z7692 u28 28) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3302 126),(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5623 u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1288,(R Z6486 u116 116),Z1288,Z1288⟩,Z2487,(R Z4239 u117 117)⟩,⟨⟨(R u76 Z580 76),(R Z5783 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1563 63),(R Z6710 u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2738,(R Z5026 u107 107)⟩,⟨⟨(R u76 Z803 76),Z5996,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1823 36),(R Z7250 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z3018,Z5325⟩,⟨⟨(R Z1044 u23 23),(R Z6226 u116 116),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2119 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328,Z5486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5517 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z6304,Z1127,Z1127⟩,⟨(R Z2210 u171 171),Z7772,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3425⟩,⟨⟨(R u1 Z396 1),(R Z5713 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6548 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2563,Z4543⟩,⟨⟨Z615,(R Z5817 u48 48),Z615,Z615⟩,⟨(R u1 Z1672 1),(R Z6861 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2848 u23 23),(R Z5224 u93 93)⟩,⟨⟨Z884,Z6076,Z884,Z884⟩,⟨Z1893,Z7453,Z1893,Z1893⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5400 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5561 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,Z6368,Z1198,Z1198⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7799,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨(R Z462 u12 12),Z5741,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6602,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2623,Z4699⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5844 u48 48),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1729,Z6974,Z1729,Z1729⟩,(R (R Z2927 u104 104) u116 116),Z5274⟩,⟨⟨Z917,Z6126,Z917,Z917⟩,⟨Z1960,(R Z7596 u28 28),Z1960,Z1960⟩,(R u126 Z3206 126),(R (R Z5424 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5581 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z6444 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2391 126),Z3689⟩,⟨⟨Z512,(R Z5768 u48 48),Z512,Z512⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6666 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2667,(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R u7 Z720 7),Z5960,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,(R Z7129 u28 28),Z1779,Z1779⟩,(R u121 Z2956 121),Z5301⟩,⟨⟨(R u84 Z1007 84),Z6180,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),(R Z7696 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3306 126),Z5458⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5630,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6500,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2504 u104 104),Z4295⟩,⟨⟨(R u76 Z585 76),(R Z5790 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6823,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z5034⟩,⟨⟨(R u1 Z817 1),(R Z6010 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),(R Z7256 u28 28),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z3022 57),(R Z5345 u48 48)⟩,⟨⟨Z1076,Z6240,Z1076,Z1076⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7753 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3357,(R Z5491 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5535 u48 48) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z6328,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2245,Z7779,Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u65 Z424 65),(R Z5719 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z6560 u28 28),Z1388,Z1388⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4603 u107 107)⟩,⟨⟨Z625,Z5825,Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z6874 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2884,(R Z5233 u93 93)⟩,⟨⟨(R u84 Z894 84),Z6092,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z7526 u28 28) u104 104),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R Z3123 u116 116),Z5406⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5566 u48 48) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z6394 u116 116),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2334,(R Z7813 u116 116),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z472,(R Z5748 u117 117),Z472,Z472⟩,⟨(R u76 Z1432 76),Z6620,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2634 u179 179),(R Z4715 u117 117)⟩,⟨⟨Z683,(R Z5853 u117 117),Z683,Z683⟩,⟨Z1755,(R Z6993 u28 28),Z1755,Z1755⟩,(R u57 Z2939 57),(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R u84 Z945 84),Z6136,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1974 u104 104),(R Z7651 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3210 126),(R Z5429 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5601 u48 48),Z268,Z268⟩,⟨(R u57 Z1253 57),(R Z6456 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u63 Z2413 63),Z3821⟩,⟨⟨(R u76 Z522 76),(R Z5772 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1544 126),(R (R Z6682 u104 104) u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u36 Z2672 36),(R Z5005 u48 48)⟩,⟨⟨Z758,Z5974,Z758,Z758⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z7135 u28 28) u116 116),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2961 121),(R Z5307 u117 117)⟩,⟨⟨(R u84 Z1017 84),(R Z6196 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2083,(R (R Z7736 u28 28) u104 104),Z2083,Z2083⟩,Z3319,Z5468⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5636 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1331,(R Z6516 u104 104),Z1331,Z1331⟩,(R u57 Z2509 57),Z4307⟩,⟨⟨(R u76 Z590 76),(R (R Z5796 u48 48) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z6843 u28 28) u104 104),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2815 126),(R Z5040 u48 48)⟩,⟨⟨(R u1 Z830 1),Z6028,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1831 36),(R Z7358 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z3032 57),Z5371⟩,⟨⟨Z1088,(R Z6256 u28 28),Z1088,Z1088⟩,⟨Z2164,(R (R Z7760 u28 28) u104 104),Z2164,Z2164⟩,Z3378,Z5496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24388 ok24388)
