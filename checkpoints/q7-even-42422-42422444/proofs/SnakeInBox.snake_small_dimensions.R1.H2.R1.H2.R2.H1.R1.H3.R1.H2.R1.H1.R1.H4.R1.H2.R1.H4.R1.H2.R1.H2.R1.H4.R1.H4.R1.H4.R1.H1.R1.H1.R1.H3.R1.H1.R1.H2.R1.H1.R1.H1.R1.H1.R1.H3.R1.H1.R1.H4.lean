import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150404810258172526636) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 6272523563778688778248) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 7453376411968333201450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130745)) (node (node (lf 1269899) (lf 1116992771199664182) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 7305793433487435923464) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 972885277557784644) (lf 52232775721031) (lf 52232775721031)) (lf 3178801)) (node (node (lf 14295474323) (lf 136347495612488) (lf 14295474323) (lf 14295474323)) (node (lf 12416639157) (lf 909804095912099852) (lf 12416639157) (lf 12416639157)) (lf 14967062734) (lf 918828891312324652)) (node (node (lf 1946370060) (lf 8855464099248444571744) (lf 1946370060) (lf 1946370060)) (node (lf 14161584323) (lf 828753601907441700) (lf 14161584323) (lf 14161584323)) (lf 130857723052202) (lf 1026943867054456843))) (node (node (node (lf 1597575) (lf 8855392013067104190508) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 8191029983444245594120) (lf 1515697) (lf 1515697)) (node (lf 1695823) (lf 7969885249331675054128) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 6346382602072256233604) (lf 126456051843126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 8191327221019652587528) (lf 12953460911) (lf 12953460911)) (lf 66526426882121) (lf 3293511)) (node (node (lf 954862087519273092) (lf 9150539935839179931724) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1531963) (lf 828753600967917590) (lf 1531963) (lf 1531963)) (lf 15369789603) (lf 98960878764043)) (node (node (lf 15101075613) (lf 1103464381204840456) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289283) (lf 7453340379872779288612) (lf 117111747289283) (lf 117111747289283)) (lf 16175194287) (lf 774702703623634968))) (node (node (node (lf 11074084997) (lf 864790089333997620) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 7305658325498614562824) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 972885284000301124) (lf 16040845519) (lf 16040845519)) (lf 3260685)) (node (node (lf 1695919) (lf 12885491776) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 7453223273088327909388) (lf 12550840499) (lf 12550840499)) (lf 123709622493337) (lf 3162479)) (node (node (lf 5905784854) (lf 1008922871206690900) (lf 5905784854) (lf 5905784854)) (node (lf 34638576148527) (lf 7231979443291280621590) (lf 34638576148527) (lf 34638576148527)) (lf 1892455) (lf 105562176667712)) (node (node (lf 15235063971) (lf 1103473179177041956) (lf 15235063971) (lf 15235063971)) (node (lf 47834057990211) (lf 8191147093527231856678) (lf 47834057990211) (lf 47834057990211)) (lf 679987) (lf 7822338305145354944536))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 8781442887394336833544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 7305793463174249873470) (lf 14698586323) (lf 14698586323)) (lf 3195163)) (node (node (lf 1812127763) (lf 981896874993221704) (lf 1812127763) (lf 1812127763)) (node (lf 12416622757) (lf 855785093665898508) (lf 12416622757) (lf 12416622757)) (lf 122610245001371) (lf 954846693215076376)) (node (node (lf 14563877001) (lf 1117012562409111638) (lf 14563877001) (lf 14563877001)) (node (lf 532528) (lf 7453232287984164061210) (lf 532528) (lf 532528)) (lf 1892581) (lf 13690830859)) (node (node (lf 15369347237) (lf 1103492971191943216) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 7969903258232626429990) (lf 48933703852101) (lf 48933703852101)) (lf 8121147479) (lf 8486529178191163850776)))) (node (node (node (node (lf 286739) (lf 1008900880974020652) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 7305541231908302716936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8781559999676346351658) (lf 42336231399437) (lf 42336231399437)) (lf 9445854497302812229816)) (node (node (lf 42334217805837) (lf 954863182332723254) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 8191237149027105013768) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 8191264204709729747014) (lf 65427317907479) (lf 65427317907479)) (lf 3211583)) (node (node (lf 12147957893) (lf 14630469704) (lf 12147957893) (lf 12147957893)) (node (lf 12416639129) (lf 972854491232206860) (lf 12416639129) (lf 12416639129)) (lf 6510329944) (lf 94567328825388)) (node (node (lf 1286285) (lf 126458870415456) (lf 1286285) (lf 1286285)) (node (lf 15235342531) (lf 7453250307880231714852) (lf 15235342531) (lf 15235342531)) (lf 1941733) (lf 1117015861950873696))) (node (node (node (lf 1335443) (lf 1116987273641639980) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7453178234893030866952) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 972874282441506864) (lf 7449747535) (lf 7449747535)) (lf 3293443)) (node (node (lf 253969) (lf 864793387868880954) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 6493929530858903093260) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769429) (lf 3244363)) (node (node (lf 84022336846697872777953286) (lf 9150593979034708475980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34088820293658) (lf 6494019608349008805910) (lf 34088820293658) (lf 34088820293658)) (lf 1859779) (lf 1116991672963498036)) (node (node (lf 15101075601) (lf 134702523547656) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289221) (lf 7453367401470543560740) (lf 117111747289221) (lf 117111747289221)) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 13221601413) (lf 1116991671688036404) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 8191102041038283653128) (lf 26391299309604) (lf 26391299309604)) (node (lf 53331750395977) (lf 108863999836230) (lf 53331750395977) (lf 53331750395977)) (lf 3211535)) (node (node (lf 3288473613) (lf 116561118134336) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7453232280287582666764) (lf 12282388643) (lf 12282388643)) (lf 123159866671256) (lf 3187075)) (node (node (lf 14563877015) (lf 8486484175180238897236) (lf 14563877015) (lf 14563877015)) (node (lf 106115691405495) (lf 7305793441184017317910) (lf 106115691405495) (lf 106115691405495)) (lf 531485236082262086) (lf 116557561364552)) (node (node (lf 15235113123) (lf 134701180911652) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 909828290939273254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023635) (lf 954846689658306584))) (node (node (node (lf 9739988966106397196292) (lf 131953475846196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 909828288926007304) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 7453376422963449479230) (lf 14698569875) (lf 14698569875)) (lf 3326235)) (node (node (lf 1269907) (lf 1080976068271767624) (lf 1269907) (lf 1269907)) (node (lf 531458844581576726) (lf 101164465651724) (lf 531458844581576726) (lf 531458844581576726)) (lf 122060489179290) (lf 1116976279532273688)) (node (node (lf 85231410240267290920763402) (lf 15033172054) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 855785094605422618) (lf 141300197744817) (lf 141300197744817)) (lf 2040037) (lf 1026937269984591883)) (node (node (lf 125906229502117) (lf 134703463465030) (lf 125906229502117) (lf 125906229502117)) (node (lf 396360752573235268) (lf 828759099868315690) (lf 396360752573235268) (lf 396360752573235268)) (lf 7986667575) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 918828887755554860) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 5682272789415183171592) (lf 1515687) (lf 1515687)) (node (lf 43985633050636) (lf 972878686393663536) (lf 43985633050636) (lf 43985633050636)) (lf 17181868268)) (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 7969885227341442498568) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 8191327255104513048646) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 14295474309) (lf 15301640264) (lf 14295474309) (lf 14295474309)) (node (lf 106115288703129) (lf 7231817313704694988822) (lf 106115288703129) (lf 106115288703129)) (lf 17248821465) (lf 1008900883859898412)) (node (node (lf 4228112407) (lf 9150621013826612281444) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7453277329477995986980) (lf 1613893) (lf 1613893)) (lf 16175177901) (lf 1080989262411497483))) (node (node (node (lf 1089541) (lf 9150593961442522431532) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 828752500516749320) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 909831590682116158) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 1187979) (lf 116560715481146) (lf 1187979) (lf 1187979)) (node (lf 16174817457) (lf 675616915288408076) (lf 16174817457) (lf 16174817457)) (lf 66526426865689) (lf 3244369)) (node (node (lf 100615582834835) (lf 9150611993433217990732) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911211163) (lf 7453277321781414592534) (lf 105015911211163) (lf 105015911211163)) (lf 6778798116) (lf 100064886964278)) (node (node (lf 123158188490896) (lf 134699301863432) (lf 123158188490896) (lf 123158188490896)) (node (lf 1026932878448541828) (lf 891802891542118436) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192107185) (lf 954846689523990552))) (node (node (node (lf 1105927) (lf 9150503893848021368884) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7453250292487068925960) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 111063023091786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326223)) (node (node (lf 5436219409) (lf 9150593972437638709312) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 7010528436916257636364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1117015867454554264) (lf 702645114081869848)) (node (node (lf 119307280507017) (lf 8855464092651374805076) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144299327662) (lf 7969885235038023893014) (lf 864796144299327662) (lf 864796144299327662)) (lf 16040911047) (lf 123154631229512)) (node (node (lf 10773132750418740527108) (lf 1103490771497566246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663250566) (lf 1071957877524906022) (lf 126457663250566) (lf 126457663250566)) (lf 1728691) (lf 116558433779736))) (node (node (node (lf 9731907717) (lf 864791188845625398) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 1071957875511640072) (lf 4228243499) (lf 4228243499)) (node (lf 48384216547396) (lf 909831583702794302) (lf 48384216547396) (lf 48384216547396)) (lf 3227943)) (node (node (lf 12013723795) (lf 1008922871206674504) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 855760900383555596) (lf 100617327796375) (lf 100617327796375)) (lf 53332690034775) (lf 819740903416971292)) (node (node (lf 120407060603027) (lf 15435874390) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559281) (lf 101165405175834) (lf 17248559281) (lf 17248559281)) (lf 16040960203) (lf 123154362794070)) (node (node (lf 56628540137507) (lf 1103492972131467326) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500821782538) (lf 891813892698193962) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 136356019617974) (lf 1116978477548617756)))) (node (node (node (node (lf 1597573) (lf 9150503889449974857772) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 7305586267904576503816) (lf 12416491657) (lf 12416491657)) (node (lf 129756131049668) (lf 882802289357127728) (lf 129756131049668) (lf 129756131049668)) (lf 17248952545)) (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678096) (lf 8781559980984648679432) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106603545) (lf 1071967769371213898) (lf 48934106603545) (lf 48934106603545)) (lf 3162439)) (node (node (lf 954848893111255172) (lf 16643981384) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526425) (lf 6272631657866327261206) (lf 12953526425) (lf 12953526425)) (lf 6778806339) (lf 11543085067)) (node (node (lf 12953297049) (lf 131956831289446) (lf 12953297049) (lf 12953297049)) (node (lf 55531042054213) (lf 909828290805055524) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 16107044875))) (node (node (node (lf 2483134469) (lf 9150666019036560490540) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 738665111048454152) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 1071961177267748926) (lf 14966972619) (lf 14966972619)) (lf 3326217)) (node (node (lf 1433739) (lf 126456320278586) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 828747003226963980) (lf 3959857203) (lf 3959857203)) (lf 66526426767385) (lf 3277145)) (node (node (lf 100065759912070) (lf 9150666036628746534988) (lf 100065759912070) (lf 100065759912070)) (node (lf 104466155389082) (lf 101165136740374) (lf 104466155389082) (lf 104466155389082)) (lf 15906676933) (lf 12214919222)) (node (node (lf 2885984291) (lf 1103473177566429196) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 828755801064947750) (lf 56629748359235) (lf 56629748359235)) (lf 974931) (lf 1035911484024619032))) (node (node (node (lf 581639) (lf 1116991671688151092) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 7305703361494888349704) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 130854232637520) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 1187977) (lf 9150620994035402981440) (lf 1187977) (lf 1187977)) (node (lf 3557179428) (lf 7010555458514021908492) (lf 3557179428) (lf 3557179428)) (lf 51683154083866) (lf 819738704393715736)) (node (node (lf 1777817) (lf 126458065109076) (lf 1777817) (lf 1777817)) (node (lf 105015844192430) (lf 6272631660065350516762) (lf 105015844192430) (lf 105015844192430)) (lf 131407143526599) (lf 954875280517398604)) (node (node (lf 15369281699) (lf 1103492970789290026) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 882796791798988838) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 119856968712216))) (node (node (node (lf 221195) (lf 981884780365283382) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 855758701360300040) (lf 7449600047) (lf 7449600047)) (node (lf 14564368595) (lf 8781650082664010203198) (lf 14564368595) (lf 14564368595)) (lf 3195179)) (node (node (lf 10537345171) (lf 14227767368) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651925142) (lf 7969876222341210996748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123160269373646) (lf 810742500255236140)) (node (node (lf 981886983818403978) (lf 125358956118106) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5033730115) (lf 8191210137324945391642) (lf 5033730115) (lf 5033730115)) (lf 16040878251) (lf 704523)) (node (node (lf 10847144912193109417990) (lf 1103500669249847366) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 7453340383171314171946) (lf 14698520779) (lf 14698520779)) (lf 8121139288) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 918828887084433452) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 6493884492663606050824) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 909820588586516522) (lf 1679437) (lf 1679437)) (lf 17249018073)) (node (node (lf 1400971) (lf 12214403126) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 7453367386077380771848) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 999906875724660804) (lf 52232775720983) (lf 52232775720983)) (lf 3211569)) (node (node (lf 14295670931) (lf 704584) (lf 14295670931) (lf 14295670931)) (node (lf 136901614297269) (lf 7969903243938975268876) (lf 136901614297269) (lf 136901614297269)) (lf 1843297) (lf 954857684640038923)) (node (node (lf 237580) (lf 9150612004428334268512) (lf 237580) (lf 237580)) (node (lf 15235326147) (lf 7453232293481722200100) (lf 15235326147) (lf 15235326147)) (lf 129757540335786) (lf 1035951068658057312))) (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 828747002958528520) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 909823887121399856) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 7526974222789667537028) (lf 9150666024534118629430) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460909) (lf 8781623031379431981064) (lf 12953460909) (lf 12953460909)) (lf 48934106505241) (lf 3342663)) (node (node (lf 1237015) (lf 116561923440716) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7453232285785140805654) (lf 34638576050203) (lf 34638576050203)) (lf 1892579) (lf 918833285130780683)) (node (node (lf 12953264273) (lf 1103472077786349576) (lf 12953264273) (lf 12953264273)) (node (lf 125907840311491) (lf 855774094523088932) (lf 125907840311491) (lf 125907840311491)) (lf 16040911055) (lf 94568200896536))) (node (node (node (lf 13221568645) (lf 954862082686779444) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 7453232278088559411208) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 999906881764573252) (lf 44535523156041) (lf 44535523156041)) (lf 3293453)) (node (node (lf 927837190414745734) (lf 7822338327135587500096) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170915) (lf 7969732107153134878732) (lf 12148170915) (lf 12148170915)) (lf 136903762026649) (lf 3285391)) (node (node (lf 1253527) (lf 1026937269984608340) (lf 1253527) (lf 1253527)) (node (lf 96111964126363120197550110) (lf 7305766419586253045782) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 56631493189671) (lf 1026926274868150283)) (node (node (lf 11476983971) (lf 1103478676735262756) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 855785095410728998) (lf 56630151012419) (lf 56630151012419)) (lf 64877763379250) (lf 8265060162915189489688))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 855785093397463048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 882809985938522174) (lf 14295916739) (lf 14295916739)) (lf 3244315)) (node (node (lf 3422740499) (lf 1008918473160097864) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296319140) (lf 882806691430170636) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 120410684874907) (lf 83571944112152)) (node (node (lf 14564139161) (lf 14630469718) (lf 14564139161) (lf 14564139161)) (node (lf 106115691389105) (lf 8191102050933888303130) (lf 106115691389105) (lf 106115691389105)) (lf 1974503) (lf 116557561380948)) (node (node (lf 12148056197) (lf 134701986218032) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 8191264187117543702566) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 125354526933016)))) (node (node (node (node (lf 548883) (lf 1035922479140896812) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 7453115184498247565320) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 972870983906623530) (lf 44535388872717) (lf 44535388872717)) (lf 2105589)) (node (node (lf 80999653353768227677749252) (lf 8265096208204882935862) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 8781532959386884407304) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 972886377069412422) (lf 65426780905495) (lf 65426780905495)) (lf 3244351)) (node (node (lf 14295441541) (lf 1117015860944044104) (lf 14295441541) (lf 14295441541)) (node (lf 16711622839) (lf 8781623033578455236620) (lf 16711622839) (lf 16711622839)) (lf 6510280784) (lf 981879282806915083)) (node (node (lf 2080595991) (lf 9150666047623862812768) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 7969759141945038684196) (lf 14161633475) (lf 14161633475)) (lf 1941709) (lf 1117015862219309152))) (node (node (node (lf 1597587) (lf 8412724198492798189612) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 693629114774667272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 8781623053369664536624) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 385041) (lf 1116994970222919738) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 828744804203675660) (lf 132504104607917) (lf 132504104607917)) (lf 53332287332377) (lf 3342667)) (node (node (lf 84023517438318590189256710) (lf 123158993305676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32438948806682) (lf 828755799991205910) (lf 32438948806682) (lf 32438948806682)) (lf 1859747) (lf 837769595577647158)) (node (node (lf 105563586494608) (lf 1103489669972656136) (lf 105563586494608) (lf 105563586494608)) (node (lf 125908377182341) (lf 882795692287361060) (lf 125908377182341) (lf 125908377182341)) (lf 62129856716849) (lf 7527136356769936703512))) (node (node (node (lf 1351813) (lf 12080185396) (lf 1351813) (lf 1351813)) (node (lf 26391299309580) (lf 6494019600652427411464) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843418185) (lf 972886383511928902) (lf 62127843418185) (lf 62127843418185)) (lf 3244303)) (node (node (lf 5435957261) (lf 1116998268757917760) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7969741114352389636108) (lf 12282388627) (lf 12282388627)) (lf 1117015867454554264) (lf 3219847)) (node (node (lf 10268893321) (lf 119860995244116) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405487) (lf 882787995705966614) (lf 106115691405487) (lf 106115691405487)) (lf 16040911075) (lf 9060401224)) (node (node (lf 8338730055520019054755) (lf 1103478676869480486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 101166210482214) (lf 113263053914246) (lf 113263053914246)) (lf 2023603) (lf 8265096191712208519192))) (node (node (node (lf 79791760533807327459983364) (lf 136351522422836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 101164197216264) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 891817185193279550) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 1466515) (lf 1117004865827602504) (lf 1466515) (lf 1466515)) (node (lf 105015777091735) (lf 972878683977744396) (lf 105015777091735) (lf 105015777091735)) (lf 120410617757850) (lf 10201653272)) (node (node (lf 85232590831888008332066826) (lf 1035953265466703958) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 882806692369694746) (lf 17248559295) (lf 17248559295)) (lf 2040049) (lf 1026937272601968724)) (node (node (lf 125906229436549) (lf 134703731900490) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 7010555475006696325162) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 1008892084880998428)))) (node (node (node (node (lf 1138821) (lf 8265060173910305767468) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 828744803935240200) (lf 1368201) (lf 1368201)) (node (lf 130305886871749) (lf 999900284157935664) (lf 130305886871749) (lf 130305886871749)) (lf 17249018097)) (node (node (lf 95118293082253) (lf 12214517814) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 8191246156226359771144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 8781623065464292442182) (lf 53332287348821) (lf 53332287348821)) (lf 3195205)) (node (node (lf 14295670941) (lf 15435874376) (lf 14295670941) (lf 14295670941)) (node (lf 136902151184565) (lf 7453178242589612261398) (lf 136902151184565) (lf 136902151184565)) (lf 140752589668568) (lf 1026915279751708683)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 7969786163542802956324) (lf 55530505150531) (lf 55530505150531)) (lf 15906676941) (lf 1117018061242564708))) (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 7231862342004387381256) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 104465953325118) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 1187975) (lf 12482953274) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 6051225687487578062860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 66526963769417) (lf 3293521)) (node (node (lf 819738705199775878) (lf 125358016593996) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 102816351084699) (lf 882806692101259286) (lf 102816351084699) (lf 102816351084699)) (lf 55531914428452) (lf 981884783653765174)) (node (node (lf 123158188458128) (lf 1103500665089097736) (lf 123158188458128) (lf 123158188458128)) (node (lf 1026937276495052932) (lf 7969885242734605287460) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 141303419363505) (lf 83568655663128))) (node (node (node (lf 73735) (lf 112162266251316) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 828759097586614280) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 972888582535184458) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162391)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7453250294686092181516) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 774702707851493400)) (node (node (lf 119309428007063) (lf 9150611997831264501844) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565935583414) (lf 909809593470238742) (lf 105565935583414) (lf 105565935583414)) (lf 16040911015) (lf 125351037042699)) (node (node (lf 10773348923200854310916) (lf 1103492970520854566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 7453340380972290916390) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1108019663920054450) (lf 1008889885857857560))) (node (node (node (lf 10268844169) (lf 9150449851752004452406) (lf 10268844169) (lf 10268844169)) (node (lf 7449468971) (lf 7231979435594699227144) (lf 7449468971) (lf 7449468971)) (node (lf 5704925252) (lf 972881979022901310) (lf 5704925252) (lf 5704925252)) (lf 3260711)) (node (node (lf 14161207443) (lf 1035944469373550664) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7305793435686459179020) (lf 105015642742935) (lf 105015642742935)) (lf 52232909938767) (lf 954848892238331932)) (node (node (lf 120409073885339) (lf 16107044950) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231119024) (lf 972878684917268506) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960171) (lf 131950455947350)) (node (node (lf 10846928735012479320070) (lf 1103490773510832196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893214411) (lf 909828291207708714) (lf 13893214411) (lf 13893214411)) (lf 2039929) (lf 9150611967044938924060)))) (node (node (node (node (lf 1138823) (lf 954857684774584364) (lf 1138823) (lf 1138823)) (node (lf 1515685) (lf 7453160220494521352200) (lf 1515685) (lf 1515685)) (node (lf 129756131049612) (lf 7969876242132420296752) (lf 129756131049612) (lf 129756131049612)) (lf 17248952513)) (node (node (lf 112710479093893) (lf 8486529194683838267446) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 972852292208951304) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 999917870841004112) (lf 53332287348809) (lf 53332287348809)) (lf 3211591)) (node (node (lf 954862087519273106) (lf 954875276960628812) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711688377) (lf 6493992586751244533782) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 11543863340)) (node (node (lf 15100780697) (lf 136354877866086) (lf 15100780697) (lf 15100780697)) (node (lf 55531042086981) (lf 101166076264484) (lf 55531042086981) (lf 55531042086981)) (lf 1648379043718479918) (lf 16643981323))) (node (node (node (lf 4630618117) (lf 136350985551916) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 7969732104954111623176) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 891820490707484740) (lf 16040714443) (lf 16040714443)) (lf 3178765)) (node (node (lf 1695883) (lf 9150666026733141884986) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 7453178237092054122508) (lf 3557187603) (lf 3557187603)) (lf 103971162662587912732344344) (lf 3342681)) (node (node (lf 100065692762246) (lf 131955086458956) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816283967642) (lf 972878684648833046) (lf 102816283967642) (lf 102816283967642)) (lf 15906676901) (lf 1116994971498381370)) (node (node (lf 2886000675) (lf 1103478675124649996) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 7453250308979743342630) (lf 47834058006599) (lf 47834058006599)) (lf 974899) (lf 1080947480969412632))) (node (node (node (lf 1122439) (lf 12080300084) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 7453277314084833198088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 999917876880851032) (lf 5839167571) (lf 5839167571)) (lf 3293463)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (node (lf 434212) (lf 7453277316283856453644) (lf 434212) (lf 434212)) (lf 51683154018330) (lf 837753102903230488)) (node (node (lf 14563877001) (lf 9150666041026793046100) (lf 14563877001) (lf 14563877001)) (node (lf 1581121) (lf 6493992588950267789338) (lf 1581121) (lf 1581121)) (lf 135805726941383) (lf 112159514869836)) (node (node (lf 125906229436579) (lf 134702523875376) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 891803991053746214) (lf 48933703852103) (lf 48933703852103)) (lf 2007221) (lf 8855446045267516456984))) (node (node (node (lf 352267) (lf 1008906378532159542) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 7969849198544423469064) (lf 11879702699) (lf 11879702699)) (node (lf 14295916741) (lf 891820483728162884) (lf 14295916741) (lf 14295916741)) (lf 3244331)) (node (node (lf 12147957907) (lf 119852807929928) (lf 12147957907) (lf 12147957907)) (node (lf 9076626847213796245654) (lf 7453376395475658784780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15034212570) (lf 819749699509993516)) (node (node (lf 1286173) (lf 126458467762266) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 891797393983979546) (lf 5033746499) (lf 5033746499)) (lf 16040681643) (lf 1138774)) (node (node (lf 88859811120685952352403462) (lf 134703731048522) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 8781505956480817807402) (lf 13893198019) (lf 13893198019)) (lf 991320) (lf 819749695013699628))))) (node (node (node (node (node (lf 286725) (lf 954857684640268332) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 828739306377019400) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 7969903260431649685546) (lf 44535388921925) (lf 44535388921925)) (lf 17249018041)) (node (node (lf 1663115) (lf 7822338321638029361206) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 882780299124572168) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 909835981749305414) (lf 48934106488855) (lf 48934106488855)) (lf 3244337)) (node (node (lf 12147990681) (lf 1008926169741606984) (lf 12147990681) (lf 12147990681)) (node (lf 12953526455) (lf 8191264172823892541452) (lf 12953526455) (lf 12953526455)) (lf 53332690018385) (lf 954857688331354156)) (node (node (lf 1286299) (lf 125359358771296) (lf 1286299) (lf 1286299)) (node (lf 13624729795) (lf 828755800930730020) (lf 13624729795) (lf 13624729795)) (lf 130857051963562) (lf 1035951068926492768))) (node (node (node (lf 1335435) (lf 116559775957036) (lf 1335435) (lf 1335435)) (node (lf 1515657) (lf 7231817306008113594376) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 7969903263730184568880) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 131953610063926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 6051207673089068548108) (lf 11879686289) (lf 11879686289)) (lf 66526426882073) (lf 3162443)) (node (node (lf 47830836387863) (lf 1026932871938097228) (lf 47830836387863) (lf 47830836387863)) (node (lf 32439015923739) (lf 747680006884605974) (lf 32439015923739) (lf 32439015923739)) (lf 15504007363) (lf 1008905281906409524)) (node (node (lf 15100747921) (lf 1103473177297993736) (lf 15100747921) (lf 15100747921)) (node (lf 125908377182403) (lf 8191210142822503530532) (lf 125908377182403) (lf 125908377182403)) (lf 16040911023) (lf 98966247473176))) (node (node (node (lf 1155205) (lf 98961818452020) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 747672310303211528) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1071964475802632260) (lf 62127843434573) (lf 62127843434573)) (lf 3326221)) (node (node (lf 1187857) (lf 9150503900445091135552) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 6272640659568023879692) (lf 12148170899) (lf 12148170899)) (lf 136904298930329) (lf 3309935)) (node (node (lf 10268893321) (lf 1117009263874195540) (lf 10268893321) (lf 10268893321)) (node (lf 11732417495893667069982) (lf 7453340372176197894166) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029808136231) (lf 12885426187)) (node (node (lf 12013854883) (lf 1103489671851704356) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 882806693175001126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007267) (lf 8412634115505134338072))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 882806691161735176) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7969876249829001691198) (lf 14295916691) (lf 14295916691)) (lf 3277083)) (node (node (lf 5570224147) (lf 1026932871938015304) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 891813890684928012) (lf 1499191) (lf 1499191)) (lf 122060489244874) (lf 1008889888475185176)) (node (node (lf 1269787) (lf 1026943867054456918) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 7453250302382673575962) (lf 12953575609) (lf 12953575609)) (lf 2040039) (lf 1008922873824018516)) (node (node (lf 15369412773) (lf 1103512762401538096) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 972868784883367974) (lf 48933166948361) (lf 48933166948361)) (lf 7986798679) (lf 126454038577176)))) (node (node (node (node (lf 548899) (lf 1116987273641525292) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 630578719991365640) (lf 1368229) (lf 1368229)) (node (lf 43985633099788) (lf 909828291610361904) (lf 43985633099788) (lf 43985633099788)) (lf 2105581)) (node (node (lf 81000833945388945089052676) (lf 8855392018564662329398) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 7453376393276635529224) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4353854988144777773126) (lf 999907975236288582) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3277119)) (node (node (lf 14295670937) (lf 15033172040) (lf 14295670937) (lf 14295670937)) (node (lf 136901614297241) (lf 828747003898052630) (lf 136901614297241) (lf 136901614297241)) (lf 15101321433) (lf 981879286095626284)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 828759099465662500) (lf 15235375299) (lf 15235375299)) (lf 1941677) (lf 15033171979))) (node (node (node (lf 1597603) (lf 8486511174787770613804) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833034) (lf 6272631650169745866760) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989323) (lf 882809992917844030) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 385055) (lf 12482838586) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 7231799293808627335180) (lf 132503030833297) (lf 132503030833297)) (lf 66526426865737) (lf 3178833)) (node (node (lf 84023517546408279848181766) (lf 8486529206778466173004) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276715) (lf 7453250300183650320406) (lf 105015911276715) (lf 105015911276715)) (lf 1876069) (lf 918834388870463542)) (node (node (lf 123155772539024) (lf 1103490769484300296) (lf 123155772539024) (lf 123155772539024)) (node (lf 1026937276964839618) (lf 7969876235535350530084) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7584202832) (lf 105563317338136))) (node (node (node (lf 1613957) (lf 918833285802065972) (lf 1613957) (lf 1613957)) (node (lf 24741830492172) (lf 7231889363602151653384) (lf 24741830492172) (lf 24741830492172)) (node (lf 62128917192781) (lf 999907981276201030) (lf 62128917192781) (lf 62128917192781)) (lf 3260687)) (node (node (lf 3288473609) (lf 12885606464) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8191102043237306908684) (lf 12550824099) (lf 12550824099)) (lf 136354006204568) (lf 9060401163)) (node (node (lf 12416393367) (lf 9150593983432754987092) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372719) (lf 7969876227838769135638) (lf 106115691372719) (lf 106115691372719)) (lf 15504007367) (lf 5771952139)) (node (node (lf 1351717) (lf 134702523793446) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 972878685722574886) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 8412670144302153367576))) (node (node (node (lf 9740205138888510980100) (lf 8043618185729653817398) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 972878683709308936) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547396) (lf 7969885257028256448574) (lf 48384216547396) (lf 48384216547396)) (lf 3162407)) (node (node (lf 1728659) (lf 13690830920) (lf 1728659) (lf 1728659)) (node (lf 105015642841255) (lf 999900281742016524) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 10201686040)) (node (node (lf 85232590957989897410068490) (lf 1117018059967332438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 891813891624452122) (lf 12953526449) (lf 12953526449)) (lf 136355549855972) (lf 14228217940)) (node (node (lf 8412526040113556504708) (lf 16443179088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 7453277332776530870314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130743) (lf 1116978477548503068)))) (node (node (node (node (lf 1204357) (lf 8486421102795223040044) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 7010438362724686807048) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 7453340386469849055280) (lf 112713566560397) (lf 112713566560397)) (lf 17249018081)) (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 8781541966586139164680) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603593) (lf 972888576092667978) (lf 48934106603593) (lf 48934106603593)) (lf 3227973)) (node (node (lf 14295670917) (lf 1117024657037197384) (lf 14295670917) (lf 14295670917)) (node (lf 12416622745) (lf 693636811356061718) (lf 12416622745) (lf 12416622745)) (lf 1859683) (lf 1080958476085461003)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 882806693040783396) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 15301640203))) (node (node (node (lf 2483101701) (lf 9150611975841031946284) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 7305649318299359805448) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 972881985465417790) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 6272586616372495335436) (lf 1466419) (lf 1466419)) (lf 53332287234073) (lf 3342673)) (node (node (lf 83573018345606) (lf 9150621000632472748108) (lf 83573018345606) (lf 83573018345606)) (node (lf 104466155454634) (lf 891813891356016662) (lf 104466155454634) (lf 104466155454634)) (lf 6778552356) (lf 1008906381418037302)) (node (node (lf 1335331) (lf 1103503963624030216) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 972867685371740196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1153054011731837104) (lf 1008889885857742872))) (node (node (node (lf 188423) (lf 954862082821095476) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 7010555456314998652936) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 118759604551760) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211543)) (node (node (lf 1187981) (lf 9150611986836148224064) (lf 1187981) (lf 1187981)) (node (lf 3557179428) (lf 7969759128750899150860) (lf 3557179428) (lf 3557179428)) (lf 52232909840411) (lf 774702708119928856)) (node (node (lf 1253513) (lf 125358553464916) (lf 1253513) (lf 1253513)) (node (lf 105565935583406) (lf 972859988790345750) (lf 105565935583406) (lf 105565935583406)) (lf 16577781959) (lf 136347495497739)) (node (node (lf 11611185315) (lf 134701315129382) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 8191210143922015158310) (lf 44535120453701) (lf 44535120453701)) (lf 2040053) (lf 1116976278525362200))) (node (node (node (lf 684626317392527492) (lf 954863182198407222) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 7305766411889671651336) (lf 4228243495) (lf 4228243495)) (node (lf 5906276420) (lf 999903577189777470) (lf 5906276420) (lf 5906276420)) (lf 3309863)) (node (node (lf 12013756563) (lf 1080980466318344264) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7453367388276404027404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 105784551419033653416149022) (lf 10469212171)) (node (node (lf 837755303000948874) (lf 16643981398) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1597507) (lf 999900282681540634) (lf 1597507) (lf 1597507)) (lf 15906660555) (lf 136348502523990)) (node (node (lf 10847144907794593103878) (lf 1103500669115629636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 972878685991010346) (lf 120410282221763) (lf 120410282221763)) (lf 8121139288) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 8265096202707324796972) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 675614716265152520) (lf 1351817) (lf 1351817)) (node (lf 1062962225558880396) (lf 7453376415266868084784) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248821441)) (node (node (lf 112711552835717) (lf 8855464076158700388406) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 999873890375827464) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 1071975465952673872) (lf 66526963769431) (lf 66526963769431)) (lf 3227975)) (node (node (lf 954862087250788484) (lf 8486457149184428113996) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622809) (lf 828752501456273430) (lf 16711622809) (lf 16711622809)) (lf 1876195) (lf 819754097556504628)) (node (node (lf 12953297041) (lf 136355548954736) (lf 12953297041) (lf 12953297041)) (node (lf 97926090784102505085681668) (lf 972878685588357156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175194343) (lf 16644137080))) (node (node (node (lf 9463472261) (lf 8043600170231632674868) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 828753600028393480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 909834889216999492) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 828752500785184780) (lf 3959873587) (lf 3959873587)) (lf 103972048137830297584074776) (lf 3244383)) (node (node (lf 1253401) (lf 136353133035596) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 999900282413105174) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 12482723851)) (node (node (lf 11476967587) (lf 134699570298892) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 828759099599880230) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 1116976278525247512))) (node (node (node (lf 1237127) (lf 119858847760436) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 792708306576998408) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1071975470918910040) (lf 6107603027) (lf 6107603027)) (lf 3326231)) (node (node (lf 1450129) (lf 136352327729216) (lf 1450129) (lf 1450129)) (node (lf 12416622771) (lf 792710505600253964) (lf 12416622771) (lf 12416622771)) (lf 50033282596890) (lf 83571943997464)) (node (node (lf 14564139161) (lf 131955623329876) (lf 14564139161) (lf 14564139161)) (node (lf 4362584112) (lf 7453223280784909303834) (lf 4362584112) (lf 4362584112)) (lf 9076870067985174806694) (lf 981896878281670732)) (node (node (lf 12148121765) (lf 1103489672657010736) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 7969885243834116915238) (lf 44535120453641) (lf 44535120453641)) (lf 2023543) (lf 9150593950447406153752))) (node (node (node (lf 614411) (lf 1026920777310076982) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 8191210127429340741640) (lf 12819243183) (lf 12819243183)) (node (lf 14564368581) (lf 7969885260326791331908) (lf 14564368581) (lf 14564368581)) (lf 3260715)) (node (node (lf 14295441555) (lf 123151745466440) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361651826838) (lf 891789697402585100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123160269373646) (lf 864785690750451723)) (node (node (lf 1946370060) (lf 131956025983066) (lf 1946370060) (lf 1946370060)) (node (lf 13356277955) (lf 909811792493494298) (lf 13356277955) (lf 13356277955)) (lf 130857723248842) (lf 14630469643)) (node (node (lf 11745419427) (lf 134704670638160) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 7305793452179133595690) (lf 14698537163) (lf 14698537163)) (lf 17249018103) (lf 8486322023603420708908))))) (node (node (node (node (node (lf 548869) (lf 94563771940908) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 7231754255613330292744) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 8191264189316566958122) (lf 44535388921869) (lf 44535388921869)) (lf 16711884985)) (node (node (lf 1155085) (lf 8855355989767643299894) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 7969876220142187741192) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7969903275824812474438) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 14295474329) (lf 1026940568519524424) (lf 14295474329) (lf 14295474329)) (node (lf 136902151184567) (lf 8781559983183671934988) (lf 136902151184567) (lf 136902151184567)) (lf 53332622901328) (lf 94567060389932)) (node (node (lf 10537361549) (lf 9150621011627589025888) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 7010528450110397169700) (lf 14161600707) (lf 14161600707)) (lf 1974509) (lf 1080987064931844192))) (node (node (node (lf 1597579) (lf 1035922479141011500) (lf 1597579) (lf 1597579)) (node (lf 828759099600830600) (lf 7305604282303086018568) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 8191264192615101841456) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 7527046286980775231620) (lf 136351656640566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 6272568601973985820684) (lf 16174686381) (lf 16174686381)) (lf 53332287332425) (lf 3195211)) (node (node (lf 47832447000599) (lf 1117004865827684428) (lf 47832447000599) (lf 47832447000599)) (node (lf 34088820293674) (lf 8191102048734865047574) (lf 34088820293674) (lf 34088820293674)) (lf 15504007331) (lf 1080962874132037643)) (node (node (lf 15101075609) (lf 1103478674856214536) (lf 15101075609) (lf 15101075609)) (node (lf 125908377247941) (lf 7305793448880598712356) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317645164718) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 1035926877187407924) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7969741112153366380552) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 909835988728627270) (lf 62127843434569) (lf 62127843434569)) (lf 3162383)) (node (node (lf 1140957193) (lf 9150539929242110165056) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 828753600296828940) (lf 12550856883) (lf 12550856883)) (lf 136354476007636) (lf 3252619)) (node (node (lf 12416393367) (lf 14227783764) (lf 12416393367) (lf 12416393367)) (node (lf 11732412989545260630046) (lf 8191210135125922136086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 65427854647335) (lf 112159514787912)) (node (node (lf 12013887651) (lf 1103490771363348516) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 891813892429758502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 8855355973274968883224))) (node (node (node (lf 40133852274697) (lf 9150666023434607001652) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 891813890416492552) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8191237178713918963774) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 1237139) (lf 1035940071326974024) (lf 1237139) (lf 1237139)) (node (lf 34638307581975) (lf 909828289194442764) (lf 34638307581975) (lf 34638307581975)) (lf 122060489244826) (lf 1008889888743620632)) (node (node (lf 50031738724379) (lf 1117015860944044118) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575601) (lf 7453277323980437848090) (lf 12953575601) (lf 12953575601)) (lf 1974501) (lf 1008922874092453972)) (node (node (lf 15369281669) (lf 134703329247300) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 8781650069469870669862) (lf 48933703852041) (lf 48933703852041)) (lf 7986798647) (lf 131951596797976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543314476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450151) (lf 7969624018563054534664) (lf 1450151) (lf 1450151)) (node (lf 42336164282380) (lf 101166881570864) (lf 42336164282380) (lf 42336164282380)) (lf 2007277)) (node (node (lf 81000834017446539126980612) (lf 9150539923744552026166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 891787498379329544) (lf 1450033) (lf 1450033)) (node (lf 4353854988144777773078) (lf 1071965570347958342) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3309887)) (node (node (lf 12147990661) (lf 1117018059967332424) (lf 12147990661) (lf 12147990661)) (node (lf 12953526453) (lf 7010456384819777716246) (lf 12953526453) (lf 12953526453)) (lf 17248821471) (lf 1008900880973791243)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 7010555471708161441828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177933) (lf 15033524320))) (node (node (node (lf 7158066364012550996100) (lf 8855446056262632734764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 6493992579054663139336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 891817192172601406) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 7822338323837052616762) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 7453160222693544607756) (lf 12953460881) (lf 12953460881)) (lf 48933972287513) (lf 3211601)) (node (node (lf 84023517546408279781031942) (lf 8855464088253328293964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 8191120063133374562326) (lf 105015911276699) (lf 105015911276699)) (lf 6778798148) (lf 954863185889493046)) (node (node (lf 123158188490904) (lf 1103492968507588616) (lf 123158188490904) (lf 123158188490904)) (node (lf 954875284410613892) (lf 7453376408669798318116) (lf 954875284410613892) (lf 954875284410613892)) (lf 7583957040) (lf 918817891968155672))) (node (node (node (lf 13221798021) (lf 8486421107193269551156) (lf 13221798021) (lf 13221798021)) (node (lf 26391299260428) (lf 7305676339897124077576) (lf 26391299260428) (lf 26391299260428)) (node (lf 62128917192777) (lf 1071965575314260038) (lf 62128917192777) (lf 62128917192777)) (lf 3293455)) (node (node (lf 5435957257) (lf 8412724209487914467392) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 828755799320117260) (lf 12550824083) (lf 12550824083)) (lf 136354476007576) (lf 136348502523915)) (node (node (lf 14563877015) (lf 123159530176596) (lf 14563877015) (lf 14563877015)) (node (lf 105015911309487) (lf 891795194960723990) (lf 105015911309487) (lf 105015911309487)) (lf 16577847527) (lf 123154362794056)) (node (node (lf 55528894341157) (lf 1103489671985922086) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 999900283486847014) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 9150539907251877609496))) (node (node (node (lf 9740205143287027277830) (lf 9150422830154240180278) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 999900281473581064) (lf 3154468903) (lf 3154468903)) (node (lf 5906276434) (lf 8191246185913173721150) (lf 5906276434) (lf 5906276434)) (lf 3211559)) (node (node (lf 10403111059) (lf 116554004594760) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7453340366678639755276) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 774704907143184412)) (node (node (lf 102814874558611) (lf 15301640278) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559289) (lf 909828290133966874) (lf 17248559289) (lf 17248559289)) (lf 16040960227) (lf 119856096297046)) (node (node (lf 1368103) (lf 134704671424600) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 7969786166841337839658) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577781943) (lf 10469572636)))) (node (node (node (node (lf 1335429) (lf 8855355984270085161004) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 7231799291609604079624) (lf 1450149) (lf 1450149)) (node (lf 130305886822541) (lf 7305793455477668479024) (lf 130305886822541) (lf 130305886822541)) (lf 17249018049)) (node (node (lf 112711552868493) (lf 9150593966940080570422) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491191824) (lf 909801896888844296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 999910174259544138) (lf 66526426882133) (lf 66526426882133)) (lf 3342661)) (node (node (lf 810733705035399300) (lf 16107044936) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622837) (lf 8191048005539336503318) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 1080958477897957420)) (node (node (lf 10537345169) (lf 136354743648356) (lf 10537345169) (lf 10537345169)) (node (lf 55530505183301) (lf 891813892295540772) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 15301959780))) (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 7453223270889304653832) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 999903583229689918) (lf 13893198023) (lf 13893198023)) (lf 3293449)) (node (node (lf 1695889) (lf 125356808634426) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 6493947545257412608012) (lf 3691421747) (lf 3691421747)) (lf 66526963769369) (lf 3178841)) (node (node (lf 819738705199775878) (lf 126457528238156) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 104466155454618) (lf 909828289865531414) (lf 104466155454618) (lf 104466155454618)) (lf 15369789637) (lf 1116992772475125814)) (node (node (lf 2617548835) (lf 1103512759717183496) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 6494019617145101828134) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974947) (lf 1026904284635660312))) (node (node (node (lf 319495) (lf 116560312827956) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 7231916385199915925512) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 122058139484240) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227927)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (node (lf 434226) (lf 828759097855049740) (lf 434226) (lf 434226)) (lf 51683154083914) (lf 810731505138958360)) (node (node (lf 1515673) (lf 9150621005030519259220) (lf 1515673) (lf 1515673)) (node (lf 105565935550638) (lf 1071939182068891670) (lf 105565935550638) (lf 105565935550638)) (lf 15503777959) (lf 1105992)) (node (node (lf 12148056227) (lf 1103512761730449446) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 7305793449980110340134) (lf 48933166964805) (lf 48933166964805)) (lf 2007269) (lf 10201251864))) (node (node (node (lf 106507) (lf 100061330079798) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 7453340364479616499720) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 8191327250706466537534) (lf 119311307530437) (lf 119311307530437)) (lf 3162411)) (node (node (lf 14161240211) (lf 1117009263874179144) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 882782498147827724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025195727) (lf 10470121500)) (node (node (lf 981870491076804746) (lf 123159932829786) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 7453340374375221149722) (lf 4765294659) (lf 4765294659)) (lf 15906463915) (lf 136348770959446)) (node (node (lf 10847144912192639614982) (lf 134703462613062) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980291) (lf 999900283755282474) (lf 13758980291) (lf 13758980291)) (lf 991350) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335431) (lf 8486457131592242069548) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 7969669054559328321544) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 891809488611885104) (lf 129756131000460) (lf 129756131000460)) (lf 1157561459784024256)) (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 1071931485487497224) (lf 132503030849709) (lf 132503030849709)) (lf 53332287348761) (lf 3260743)) (node (node (lf 954862087519223940) (lf 8855392030659290234956) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 9150449853405433594008) (lf 7453223278585886048278) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15369789635) (lf 837768496066019380)) (node (node (lf 15100780689) (lf 1103458883646619656) (lf 15100780689) (lf 15100780689)) (node (lf 97926681079912863791333380) (lf 999900283352629284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194319) (lf 702645109585575960))) (node (node (node (lf 1122437) (lf 100067638165556) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 7231871349203642138632) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 107764488208452) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 1695879) (lf 1116998268757803072) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 7010501415318493364236) (lf 12282405043) (lf 12282405043)) (lf 136904298930389) (lf 3318163)) (node (node (lf 48929945346057) (lf 981901273039814740) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 1071957876451164182) (lf 35738356244535) (lf 35738356244535)) (lf 9003074083391570215076) (lf 12483387450)) (node (node (lf 12013838499) (lf 1103492969715548186) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 7453277330577507614758) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 10201137176))) (node (node (node (lf 1368199) (lf 8486511179185817124916) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 7969786148149640167432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1071978769453793374) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 1204243) (lf 954875276826345544) (lf 1204243) (lf 1204243)) (node (lf 12148170917) (lf 7969786150348663422988) (lf 12148170917) (lf 12148170917)) (lf 122610245066907) (lf 918817896196046872)) (node (node (lf 12416393353) (lf 136353669906516) (lf 12416393353) (lf 12416393353)) (node (lf 532542) (lf 828753601236353050) (lf 532542) (lf 532542)) (lf 16711999717) (lf 1008918476045942860)) (node (node (lf 11611185285) (lf 1103490772168654896) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 909818389563260966) (lf 48933166964745) (lf 48933166964745)) (lf 8121147495) (lf 123155503644696))) (node (node (node (lf 1155211) (lf 1035927976699035702) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8781505937789120135176) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109380) (lf 8191246189211708604484) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309867)) (node (node (lf 12147990675) (lf 125351037157448) (lf 12147990675) (lf 12147990675)) (node (lf 106115288719541) (lf 7969885229540465754124) (lf 106115288719541) (lf 106115288719541)) (lf 15034212558) (lf 918828887084204043)) (node (node (lf 237594) (lf 136354072559706) (lf 237594) (lf 237594)) (node (lf 13624713411) (lf 6272640672762163413028) (lf 13624713411) (lf 13624713411)) (lf 130857723248810) (lf 14630871130)) (node (node (lf 12282290339) (lf 6051162634893771505672) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 7453367404769078444074) (lf 14698504387) (lf 14698504387)) (lf 16712130777) (lf 8855256905078282829868))))))
set_option maxRecDepth 524288 in
private def p22785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d402b80790e72300c6d484270c8e363469286c9090e15043178c0100da0f8c1e7837d17fd0d1613a818d00f2134c1ad8345180e1a3e286886d09f10d16070827500ae063403c83450d161a3c36386bf0cae193c09784f3015d111e5e98c1516ee2fe453b8b4515de015c1348079037603340c58033048608ac33d86790d8e1b2c31986490d0601b40578295088e31c2221cdc30886199e5b08b6715762d9402b827500ee090c69f44439b8636ec03c818d1b82063403c827508862fb45988323037603840b686619abe08ba221c275031a01e4221835b0cc203346dc8d3d1a1e04fc602866710da35aa6bdc607099d35ae28684fe90db015c210843d088234946008545181120f666784fe8ccf0ce4274886d061e335441e4661831a01e45288a1b064635ec0708d6b02d9110e2218db68cbf02dc27f444384ea015c0c680791a7a03843338a5115a603346878033027a04fc602850d035e05ec0b58c030cc6198432f86c70d961b2431986490c7601b405784430119199e13a8057031a01e419186669a7b09d402b8079165a2abc1918d05048634f41164dc58b1a097a6e1cdc316c20b9c5894dc380f206346df8dc1977e2eec5918ac904d60c8c070824302da08b46afcd5f0cc936fe0c6807900ae09d41738b3114362cb455780cd064606ec0198243045e19ec33c86c70d9618cc324868300da02bc14a844716a536ee5b78c311b6a36ec5e44dbd8d7e1a3a6dcc27500ae06346bd8db91a0936ee13a8057031a01e45f98b3706460384333cd0502da199c33a4db98ce21b1c3454db789d222526dacbc91b670b9c59b46ab8d221aaa6d8c6c90cbd36be03b80c9048e00e40454d159a2a08ba03ac05b007e01d267fc0af0b5633fa0fac05703e936b606c8dab80b601d26d4c0d1084e02ba6d3c23f1aa135d602b8d749b4b34cc0474da38542030a6d0c3dd1b3f16ac22946998d3218ba6cec17b0355366e18482f69b3300140344d259a4a02ba6cbc26f1a091a9e36586a69b2b037406142ad855a030a6c9c0dd0359349e0578d27025536461f184509b1b063403c8d8c9b1f0b9c6874d8d81c20b9c6a24d8b8066023a6c4cd470cf5361e35684529b0b34cc0454d8381aa030a328c651015d360605786470d9218bc0364d7f9a8e1ac26bec647015d33fe67f82989a0f341c0fa464d8c9a02ba6bbc0531aed35ee19183429af3351c342406f80a601ba6bbc03500d133f60298cfc9a1f014c69886bf0cea07cc00480051a1d34c602986370cb634c2692cd2503f11936326868d8d861a326bac0e1031601ec19182e702d2358c6b9cd290cc535c635f867e9adf039c09ac05d026935b60c680791ad91a5636386948d471a443514d6d868605a46b5c68f0ccf1afc3334d339a6602ba6b4c649015d359e1918d17815e345c0b44d659a8e18fa6b1c0e10251117e22f84f109b1358613e83549abf1b0c33e4d5d8d6a1a443224d5b8cfe1afc3214d5980fe035c12a8d408c5718ac35a4d579a5219ea6aac64f015d335615c82d68cef19dc66a82929a7f06ec69f8d049aa70c141b94d5181aa33ea350c0d30d41353e0af836501b206aa6a6c2b905a934560578d150cf1352e36486769a931b1c3384d478d8e18ca6a2c055015e349c0974d4385060d52695c6791a560a52666c03f199918f6365863c9a03340414a4d41808e028269fc22b1a7b19bc69dc6cb0cf1349669286709a6b015c69a4d338c8e1b2431d4d238192091c14a46a180fe00f4050462d80ba00fc699462b815e18b432846238cda19d4311862b0c5e1a84691464b8c9602ba691cd2300d934e605783c70c961a76363869c85d7017417581389a6f19d435f86a09a6b06ec0fa4d1b86ca346a699c14b00e934c60348003025134be04582931a5b18f4695c6cb0d0534a636386569a4f195c692c6c70c951a1e31586869a47001c1e34cfb80fe062467d4d218d92194a67ec069015e33f43174d1f8d861992685cd0b0cd934760c581289a3706240d54d198d9219b234cc6c90d31345e3308d158d961922689c27d06ce0d520bcc08102f1344607381328cb3196436186729a1f04a40348d0d8ca6342e364862e9a1318ac33a4d078cea02bc315864e9a0b06ec0f94d03852634060578cff8d0233f6364864699f701140504cf9816a0d6267bc28b06a933d604a841e99e7177c2fa4cf1851e0d722fcc49d0bf133be22d846e891b17941df848c99db127c2844ceb86aa33a606084fe99cf17b42ea8617060e1822672c1c1005d338e30b85d506361822670c2830479337e2c583f90831337624a8cdb88b611b260dc01500560eba57ccaf9048e306a66cc2df01d6045a65ac3851969335e073811699ab1b243404cd3816e13e2668c43d09f1333e05b81ac879701841e54ccd80b603640aa807499971b0c32c4cc98a9a15542e94cc785820b8a662c0bb017e00ba0e0c1bf0382174a661c061086e0f2a660c60702c6134265fc0d9029606aa65ec0d900b6058403a4cbb81ce046265cc0dd056532de13f85a6996b021421b8400996706ac0d683cd8c3a18420f5c06106fa0f320edc1eb03b600ba658c5e3096e17e20e1c1c3047932be2cb861081ef03dc0bb4cad8bc617e2655c46308ca00ba654c2910b5d329e15e833f064d32960e182810411328e27884d788be135a650c2910491327e225844f1251) (ReplayFast.packedGroup 6 0x1ec12081b90ced0d0e007834317920cf456486490192090c03d81b90ce30d7c33b466587060e042e94657831e1afa329c0691a1a32f21a1c3431791114e2d5842908a50eee14583568687274c0fdc15709ad05b615b82d4801f05b40fd800f16ce2fb460a81bb04e20c8c17ec2e50ca50536134812f819200e412386ca801f05b40fd82fd16ca0d0c569800f17e605346b740af872a11b2007cbf905ea2cb417280c904d2063403c80e1015e2944019868900ae07cc3398d09199618dc6aa812f084201b400783bb06ea290a057c269043202bc5c442fd83f606ec134834302da0b9417e8abb048608ac33d8d49198d0bf60dd826905fa08bc115832304862bba1a1c1fb02da0b9432b834303f605b43328b650ce22942344c1b704362e22338c0cd04d21a2433889d909ad2c8e2868c07084e300a521c3cb18011a265fc818d13b20b945968d0f027a135e022818909ad19960fd866502d9199e1178d3b0d11199617281bb04d2331c3378d3b1b4e08aa1a1c1fb02da0b941a18657982a2d9c5f68271064606ec329c22f05fb19ec6a481f285eb0bd42e582fc86870d0c332464d83f213ce69b83c6868707ec134816d05ca06ec663866f1a7608bc11582410c9a0c8c32b41fb82da0b945b08bd317762efc1918271031a07ec564824316ee08b20fdcbd317762efc0b682e503f6290c5b084f31646199c5b0818d0646062406a82710356194c1ad867d0d1a0d0a33bc2670ced1b2e03b8d2e8d9301dc6d246c780ae341a362c0d11b41188e02c8622888b09c422246c3819e3642360c0771b1501b6029806c80d3014c034406b80a601aa0b4c07902d107ce02b81f2811f01dc047422b80f608aa0b5c07902d50f1e02c83c6811701dc04543ef80fa0fba1e2c05907890f2602c83c883ef015c0fb41f980ae07e2097c055025d04ae02a812a825b0154096412980aa04a21f6c07d07d90fc603e83f0811b01dc046422f80f608ba116c07b0459189e36386268d7f1b246be46218d92188235dc6c90d811a9636486a48d231a4435d46b58d221ad234bc6910d2d1ae635f86c48d271b0c35c46258d961892335c6cb0d2518a6365866a801f18a400746278c4e003a312c625001d1886310800e99b30c8c0c682710685331e02b8d96997b038402a8d1c994b020c6704c1d80963362200c0850801029e03f80a6814b01fc052420980be082211ec0830479070e04181c28277017409d40a380fe028a050c07f014114fe2eb853e88ff176423f42e38bb60b8a304c5d50c1103de04080f682ef02040bb4175810205d21e7c061079d0f4603083d097c3051c1754bdf8bb6331a5c1c38519852c4e0218cbc93e3017c65246778cee08aa33fc51f071d19e602e814d1a2119d6294802e826f017409b4671829a2fca0b6c16d0cdb050c09c4667829a2f2209cc05d0271135e06a807f09ad04ce02e814b0265198611586790cfe1b2c35f86830c860a4c045835b1b39111603d818d064619840b4416d82da1114326464f97420864618464d844a30c2222c64d16ce2efc5f68b3100f20634191827503760b9c5bb822e815f032402b81b7048e00e40f986750cda1afc364864f0c861a04057808f052a1114601464d83f61934332c22517e5196e2cb84188c9b09ac3268b1305ce06ec03d80571a0a19c4363867b0456090432bcb5d04322dba326c1bb00f609ac191822f0cf61b1c338805704d634141128db48c67063402b82e71ac507ee1128bc882db07ec0b68c31031201144f8807f01aa055c26bccfb01460d162cb8cb282db07ec1a28bbf1776290c5b08b2300f60c8c0c680e10c6605b426b81688c93086c5c144d782f6014c03d826b01aa194c33d86c70cae19245f1864d09ae04aa324c6790d961924333465380f601fc117822d037208fc6a08b828c670c8c03d826b0c6513ce070818d019a014c191807b04d619940b6816902f613cc5f1865301aa1932329c18d019a014c191826b1ac6194c364862f00a601ec69886bf0cfe3664117464d827a04fc14b8be089e713cc097865b1b7a0d1a279c4f30c9a0d1a332c07b0c671994361867d1b4e08b21a2c1fb04ea0d146da82e716262cc450d8b2d00f20c8c0dd822f0cf21b2c34180d50c660d6c0c4868f82ae06aa319c0cd04ea369c149434584ea015c1a28b6500f606ec68286710d8e19ec6a8823f04550d1613a805700f21a3c0c6827500fe2fb45968a5113b2033468780d5027a04fc6028189008a35440518597052e36dc1a28447835e110e2888610852f14340d641fb888e07ec6da8443177e2eec5218b6116462b24135807b0646014c066818d0066090c116867b0cf219fc36386cb0d7e18cc32486830c8602bc6c5808b02f6055c3338be3052e0d6c0d7850d17c22f7c09f83e700d50a5e1358297088a2f7a333c05304d636a45ef444385ce36fc58941fb888e199c223844300f206340fd8bbf17762b241358323048608b45bbc6790d961a241a346478a1a06ba0fdc18d00f2015c13a864714b62fb45988adb064606ec07080c7006608bc33d86790d8e1b2c31386710c92003c0fd80af07870dd41e18541084221b660e83d380c20f4a323c27500ae01e4323868f864606ec117867b0d8e19c4682464784ea063403c84d3165a294456980cd1a1e04fc602868f0066191c6034739848e0742323c0cd031a)) (q (ReplayFast.packedGroup 6 0x7ac57d4123801e2b4c14d8363078230c41e08123064a188232cc58b0b050c9613781bb1aee18bc68c8d4b198e34d411785e7064a0ba21e0c26f037601ec02b832315b608bc0bd867b1a7635646a38d491ad235dc034806f1a6a108401b83bd0a822ea40f58bae86c709bc0dd83c1168a0c8c56d822f02f619ec6a38d7700d22c7c0198362878309bc5838d0f05ce30c407083c10c4308545d043c184de343c17381bb00f6015c01a8d770c5e348468c86bf0c4204ac69a842106ea0f042a083d318d10d8e6ac8aae84ab08fc12a89d317410a6e569800f0536193c06e822306c6286c5f08a6886c729a41b1865902f61a3a32cc36704fa09bc0dd818b01c227ac190835105ca196214dc00f01ba003c14d864f9452087c5b7429b95a6003c14d826f03761a343278a77064635d41178a1b0cf61b6c336464f84de0f0c327826f03760c8c222822f01be19ec6a48a990d9604ca346c26f0cfb06ec0bd8b6714ee0c8c117867b0cfa34a43468633165a286c0a181aa96cf2d9c13781bb064608bc33d867d1a921a3454c8b2d197d2a6610f8db5198d282e66382e5026d0a6e54c8ad304de06ec007829b14ee282c1918d75045e286c33e81430d1a062459681aa85372a64569826f03760a6c5778323088a35d411780df155e19ec09986db9a921b2a14dc29b03121b6a14dcad303120a6a5b3c21f18612a6654c817b15a609bc0dd807b00ae1b6c53b8a0b0646063403f822f0cf634ec6948d690c66108450d8b6580ba030a36dcad304de06ec03d8057001e016c5b28aef06460634117867b1a7634a46b4863308422abc0a580c306721b6a5b2c26f03761a8411f822b0cf634a41518cbf043e30c43198b36960f06340c58b44953305ec569829b84de06ec02b800f04fe01ec5b28b07053629dc5b38a9885370a6c3504b65801e2c045b282570b012c1e03d8aef160e2d9e191818d085234525b2ca970d422c025aec5170a652cc6063803300d12cb61ad836d19b20b943368db495b72b6c3178069000600142224adb864609c46d88d4b15b600241174b2386ce09f45284adb864606340b44ad39792296e110800e94a30d541ab82c7067528de2c8826093c3046409080eb05c527662d385230b0521b61bb83c482bf167c061400f801e057c60646cb85ca331a0afc00f02be2fca344c665076519ce22086608c4f10f41e843438a3a160a0afc00f02be2dba10cc37d03f710f41e5400f801e07ec10c8343177d0f0e122868886872fb40dd8b6700f209bc56d8365044a296c063803317c2055c598818b01c20f0c09f8c250c4e05ec1a1824513b1189e0dd826f00ae06bc0d5850d016a02dc6118c27146e109c317864b0d8e01b4313854107720dd443643438066031c33942eb8816023210cc34304d207ec00782eb16ca2aec0dd8243019208ac33d8d711a8e190c10c8a29006601b43608b8908962df210cc2191a9e2d740bd868885d70d0c134805703f6003c0af8ad30192089452886cb027a27841758b2c93c301e40c5813f180a2b4c0198c0313c21afc317806d07c60f745ff8c01009a0df423e83af07662c162c9841a93c31084591842709fe301a365c22514a2032413486cb17c22cb2365c03300d218bc1b2807900ae062c32986bf05ca300c21483bb18110d0e1a18bba83f71b2c0fd43c380f2038413781bb00ae01a43178d190d7e18841e18d3493b3086c5c841fb93c207ea365c6cb13b207ea581c0b506a9096612c861095830df41e549bf805a0ec2365c15f137e07ea35cc6bf1b0d19de01481ec8ce303fc0eb802e8cc30a2c2d34647825635cc0b5431f8d72166a0afc67702be03341a18267001e198405a831f027a068c51b862f00d200cc0ab8ae6863f03340dd8267063e191c6288ae7048600cc1158b890cf635c46a3864300da112c3604647819a06ec133807b067a0d945f086710376015c5808aaf0316038409f8b030c8e0c841aa464780f608bc33e8d3b1a3e35a40b4842702f6191c582431f819a06ec13386cb182a03341338365146e18bc034806f00662f845578b01158219641f382e105ca0c7c5814a37837634646a581f3045e0b9419083508cc319dc0af80cd068606ec133800f0cc204f40ab86cb95ce090c01986ca8cc303340dd82670cc2314c57381bb00ae01ec1b28be103662abc0c5813f160614345808b05084e35546848d71146d314e0dd8661182a2b0410d8ae68cc30334133807b048600cc330431f8c0e0c7a4f5c1691abe08ba33bc15f019a0d0c0dd807b001e03544f5813d1aa2062411f81ab06b619da0e0c1c103d92e666a3806c93d703340dd826713d6055c6a88159047e08ac33d8d4700de314c1f38c5088a703341f3845293d72e644f584d6982b0334133824113a52e6606a8d1a946f07cc11782e506420d4a0afca370192057c6668a0a82bf28dc0688a9701a22e640af8c50973300f40628daa8ce3090c3384b8984ce34ac1154a378686003c5c48a691732090410d8a3697f3162c3084b9986ca06ec133822b0cf635240f982e51a761a0c14a83bb152e16ac54c4b89971209041128b988cb3331c32c8cbc97a70a2c0614b89801e2e241a14b99843a2e625c4c1bb00f619dc5bbc33d06bd2d866a3806e9593351c0344a4386fa0eca4e9c1b9006a1b2e1158d8900d11a2601c81b90ce7022c6ad822a8c93) (q (ReplayFast.packedGroup 6 0x17e43688abf0de21cd4386872f0e621c7e2f08a1a8e1b18742ec8b5b0e66059c377c07f01022ae40448bf90e591b9e042808301be01fc01380130dc3162c56246d7873614ba368c6d1033206843b386e7096232b439a46d18342044c66a87248bf317e437786e10da206642fc86f68da31b5c65886d08daf044c6588cd50dad1b86377870d0a06066461286e08e3b037c3b5470d8dde309437946ef8a061bc43778c310e5e1c340cc86d88e1b14242778085010213a45ac87328ddf044c55945f98dde17e43978b5b0e66059c384c45f0e6117e637785f9195a12743b145f996b6178c38481670bf11c265ad85e30e1217e62fc876e8e13117c3bd47058b06161437cc5870b4d1bbe2548cad095217d42f087308dab1bec36a8ad10e091b5637d836d184e1be45ad870d01021b5438486ef02ce2b645864709834232c438846f98bc617d437c81a70e211be624e870886db0c6c394836d0e3e1c7437d830f0df20af416b4ad9824e1c22568c5e30bea125c3844ac58766107238ec2a300fe020c12d81cd061e17dc2f18d4d0e392afe2f185f68e5701fc04182ab19110db61b6871f8e560c3c38f8ab7856e0b5a1b6cc27061e0db4559ccd50e390db6187836d06ca2acc03f8083156e2afc1088ad1048e2a9c1738ac495a32ca41738bb6957f01fc0418beb048e2b4255bc30f06da0d945598083156e08445bf4ab7810a020c11f8013004a325a559c23f010a01fc0098083004a2acc1918ad9192e2afa559c23f010a004c0418025156e2acc64bc0df03d92e3e0e78d4c95b309141208ad8956f01fc040824504822ada55fcabf04862e3a5c3c08500fe106a370c6e10e5e32c43b34b7f970e2c641738b7e96b702140408c948e77116c24c846e8e531ca439d448f8bd2049c24c848e8e531cdc15e830f05ae1ca25acc45d095611ba559c07f010602045598b5904862d6a64ac46109d5152e2a585d29913164412f4329857a0ca2638c1dd04c131a62ed86108653059c1944c53806601ac6b286c098631cbc254873486bf0cfc1af4c27804604ea612c4a91959308e22e846e982b071c0e485d2981b01ec1338d548827104c3084c0998820f8c62a4c07887e0f42602c1bd0479300e0208daa9803117426c435d85220d725ffc033080e02325a6c3e707c62d325f9c04b023905a60c580e102d12e4601c8b9095932b2431f4bed9aca022a5f0c0830506030a5dfc58b0afd2eee02a8d26975f013c0174ba98a4a17bc2e94ba184ce06e4120822a9723101c123808f1a5a0a525c4c0ef02752c3e21b8b0e96fb0cc46524b798bda0c0c3044b6f867a08a419a4b6784ae035c0524b5388b6124c2374b478a2e14c25a2c1dd05c52cde30b8610824303a40ba411b8242005408d4b2d85060d5a591c46108fd2c7e2c38610962f11042d34b0f870a0f4a583c45b08e52c06309861095f701dc03d83b7839e09321d6c3ad00320eda57ac5cf0a7d2bbe160833a95bb01dc03d824a883f027c20f4adb8c321842569c3a70a7d2abe11b833a953314742be4a7f87f2139253bc17309cd0cae2e0832a94c319ac3574a5b8c36184252ac5210a3e00ba156c46109c90a7e14f82ac9453067c061424b8522092a50dc4970be9282e0f282e293f708dc2bf49eb8bc217d24e9c5d90c211b6e11b83348d9701f403b844d0819060603c8077030110be03e842f0d7d1a3e03f8d828d1b0124051467d8d1a062c33e468d8d1a2c3c0c98b788d1b06440c68195162d19f60c7818d168d137e21e84df018519e631e869a8ceb033c06380cd15b90f1e1e3869900d9137e21e844709be067c27c464f8c9e295413c8a608ccf148c2be464f84da09ac53f4633807a028a2adc5970839111e26f80f6868706441738128843f03a40c281748267032c01d840b011d037e2c48342815709040dc8b88801f003c10f80ab001e2b4c06f864f019e031c5808c5113f604f41b6813316a604fc64a8d510312095c223413396fa09bc5f0813318e1156621f838e888b00d403643c38a5619d21e0c4d309f10a6e14d84270862321214dcc97084a3222117c02b01d603b41e985590ab6174a0ddc4d30a01037e007829b001e02ac5698b2301ba04f4333822f027a06ac0bd8c310376111406f80e1026a2cda117c0dd04de06ac0bd81890c6609bc0dd8323088a08bc070867b1a920f0455783c3042a2c7a333c26f03760db43338c308c670854319464f801e193c1108a688ccf0c8c3338b2c8c9f088c007463395de0f0c5d0462187120e1c2e942fd80f609c46b340ab801e02ac10fc22117e5048e6da8c308157048c055800f019e0884628414786e21842099c1bb06460bf433c40ab801e193c0078b230c662b4c09180ab001e04cc53481bb14ee0c8c117867b1a9218840738147141504ce10f8c31037602ac1918445045e037c33d8d49198e0b940998db28c672b4c09180ab018a19f40074621837629dc50d83230c66355c11741238246296c5f94363836e35dc68581f2864b0afc1714123801e2c8c091800f053708845b7425580660f8c205806b1aca0232091c29b15a6003c1b18123031a18840c6826f04aa3542091c00f15a60a6c1b1826f0376048c192822f06461886577803300d218bc68c83c1998e0b94336432584de01ec02b867b1a76351c6a48d6900d201bc69a8421006e00cc1de854115ea) (ReplayFast.packedGroup 6 0x287c5238a9b07aa2a1c10d8a3b036e143c0ab86110a7208841d88a5f0806105c2cb80d104d2283c01c8247077a049636981250e0d1d2e02d854307b60f5c542850f00b626c401080110c2214e42c583b08e83018402d8a6714da0f6c53546838c521a0a392c5910c211b7613481b7048e0ef6364808f077a18fc6a481f48a8f1dcc3a082910e0d150e030805b15422a4c1ed8a9c81cb11f407244f989f2016c2a18547153a29bc1ea815d0c0e2a2423e84cc8a8f143424540e58a8e03922e1c42500b6170c526807b0b0e16243ad45c380b6161c2c485770eb601f4541454788fa1c922a1c05b09f20184245850d152513e624584f907b20f8c030850d191913e6245850d004200442a183dd0a22320c0ac847d076613e41d7454380c200840088c7f189a11f41d983af02ba144427cc59301c9122e2a184f909161d443c1448b89161b743b684f90916151c02d85c30e3b29941ea8a6a8b87122c36e87468a8f008400885c308fa151a2e1c3d907ba01843b7874b04362eaa245c4f90a861b743c4848b07be1c72245c4f90a861b743c4805d00b6170c50f848b0ee11d461df877089f3150c36e878900c2016c3c284f90eca12b43a8877b952231f41f18c8a89f313e424885430dba1dea27cc785017e01842e18c9109f211fa3c2c54300c2016c3c2878708fa1ccc2e18a911896086c50882211842286e059806102ae06b40d9817b03120d6c0a68afe8f0f1b743c480bf017a018401080110eca0ecc25684c71896159c2b082210f0e30842d585a719251e162a186dd0f0916ee2dd82d68b87150c36e85c30f111e163c4806118921d3c3c2473380c2017c5ee873317b528465d983e717611e162e18c8a8ef71e2438ec9eb0ee1170e25087708a8f15841d9448b891617d22a1c5030e39039600e801118d20472071c26900a235a436386250a8e150c07180e50b851d2e36e874f02ba02cc02f8bd904421d2c0d6818918320d6c0bd814d15ed1d8e1108c288e3b1c7436e87630a0d1d2e059874a8edf31243a4c3d9187d1c7636e806100b61d2438e8a6707ce1ca4625876d88fa131a3b5cac901191cb62fd86e88e3b02fc39683e70ed6057438e476b8e5a0f9c36e80bf099e1c7627f871c8ecf0fe42be47638966126c3ba472d8e92016c030872d15251d7e27084fc883f165c20f44f988c213e23aec36503651d6e2b682210436150452b8a330eb306dc36347518dba131a3a7c15d08fa13423a4c3dd07b61b7405f805b09fe1d223a5c16303651d265508a6f0e8f0574267473f86f60fb2398c45d08d91cbe0e78534878f1ca45334005801a00141e3439f806e01ac1cf866b0c611c6e1cc84748dbb1b74303872f017e13fc3ab871b00b60f74537472987ba0f8c61d47258042004429c83b28dbb1cc439786dd0e5a1c76030805b15420f7464846dd8e5202cc36e871d0e491ca6398831d0e511cc639786e5063a1cb439f873107ce1d5a39fc74b07b61c6a399c06100be016c1ed83e714811cbe397831d0e651cde6bc82948e671ccc05981b28dcb1b9439b8771096a1d2a39bc49f09461d3a372c6e50dba126c37147358cd60e72399c31b0e5d1cc6030805d00b62a84510848515251cbe62b872d817e13fa392c0bf00ba1c94394813f09fe2cf2394c0bf09fe316a392c0bf00b613fc537471d863606ca38dc06118991c5e2ca81e915ea0b8a363c2690d8d188e31181f48e2317342e881ca8e1b0ddc1eb83c48e1306dc380c27703e91bee2288b990d611bde01e80d31b551bce66283d28de310fc1e946ed86fe1002373c26d0192192a36fc055032635521c6c38d0ba51b660a18134830702240c146d18bda0c2c30445b98b7211ba2fcc3970a5d14261fc841c891f145c297436d8b2e027c12f425b8092029a057c0af001d059e03f80830b2a07a413040af80fe020c15181dd04b5003e39f8509015e17e438d81a10dee0db430e86d1184e123c2698167001e1bb4304400f810201fc55c8089097e13142868b750162004c6d58085004e020c04080df0dce003c1d9875b0dbe049c36c448f86da123a376c0bb0172021404185c70bd61c12247c61d0de21dfc042808109d213ac3bd876d09de11642e4848f0c12131437646f196b61dfa2fcc5f90f3902be2fc80af0f391bbe1238ace815f02bc3bd46d980fe020436c875d0e8e13545088b1507c62c42057c0af09de1b54370c085010213a236cc6d91562101455646d9880e10245a540af815e14241b68c27017602e41ac84ff0332020c0408b75186e0c8c3768127165d02be1b680bb010202bc27c86d516ea1dfc0b386f68dab1dfc278878e8da302e40128565041102be30b836d010a02045ad86d10c12124427484eb09de116437380af0e221c0436a855f889a141a057c6170c121b9c042807f004e004c04183af015e1bcc3b387590e9202242248af7072e1c72057cb53015d1236042807f160902be2488751015e157c24687848abf021403f80270026157c37040af8ea202bc3af46d58ad61c5a368c0bb010a02042e484ff09d9142604280810da21cd436a873316b61cbc398850909de13a2284c4930a111b5639a86d50de21cc40cc84f119da1b6236ac1670e121cd2368c5f90e6e0db4368861703421bc40b385d50dde1bea368c61706da02ec04280810e6613a427585c91ad618222fcc36d0daa)))) (q (q (ReplayFast.packedGroup 6 0x1e403e807715ba1b4c365840f09b61a8c1c8839b0e161c0c3638b22876f16342c4807700f61bf41db8742881b188c328840d0d961a8a206c6230c1a144c32886c70d9a1b3c2c4807d00ee10343a946d38b1a162438946cf8ca201f403b839b081d1b3603b807b0b1a162438183b70ed11b1e248865100fa01dc25f840d0eaa27ac3a646a380ee01ec2c685890e1e0edc3c0469b82e61152328c6510b261d82328c79515f616342c586fe8c570b1c17b46238c56188a319c4bf0c1118ae03e80770e42161c393840d88961032311c58b0e45170e2e882fa800b0014311454792260e5c49b44f992ae0e6c49a429b80660a6a26bc1b704ea07ca245c0d30c65122601f80e7028a046222ac46109cd110e2e986650793149c01743658c3616d21b0c379080a0fb216dc5510de10a6e0638bed00d107c60c280f682bb10e43af40e58b1614a41fb857c81c7186439240bf846e097205ec3e1081600ec065842506ee02f4386869b0d3a19ac358839d0956114205ec3e1081600ec0658499093e0e7453084508167126424f84a51299010e0218daa80cf151438040658c2a184202fc4e102ed01762ea84c680b70a441b040518732125463e40218b1e2b6a008c06501ca018402d80e3016605746bd806501ca02cc010806100ba016c028850300be07c40088067150228640b1844303262a3c26b8427141201dc01d80cb0816088452c826908aa1b242d58243152a15cc52740678022017402d8067142e05740c98443150a135c3038a070196170a033c37707aa10c400880bf017a016c028806702ba064c243844309ae28341108a5d05361a8c1e485410a8a1be454f429b80ee09a4064865083e30194072806100b6038e38e8a6680cf017402d8a17003b0f5450e4011803a00442ed85d902ba047202fc06501ca018402f805b148228fc1ea8a4480cb018402f806500ce0f8c5ed80e300ce0f8c03280e50166018462482db02ba181c22184ce81c7019c1f1806500c207c407181b704362ec20f8c06707c603940f840e38166181c110806707c601940308c1f00ce0f8c02e806500c202cc5a78491004213bc06682690b0e038c2a081f51a120d9436f842d086a0a6c2b88c8e811f091c04743658bf61b3a071c5890ad9019e03280e501660084030805f00ba30ec4f98b4917ae064c63d80cf084e181c03385110c22038c24582210b0e305c134848903e607d4173854118c215b41b285950a8d122e030805f09162f5a071c0210166039403280611876019c63d89f30a22184421380cf00ba2d240c9805f17ae038c0938221182e09a424481f3091706dc10d8ba68913018402f8bd704d201446a48d090c96303403b8bfd15e6094c6a840e381ca0194030805d1692008424480b31876181c0ae84910bea1ba2033c6070e8d0196072806107ba1dbc071806707ba0f64010843101ca017c02e8b4b17b2064c24386cd0436088403241f180c21dba071c3dd01ca01843b780b302ba008405980e507b2038c24386e281c7124402e8b330c0e05743964065975630640db806507721b1a032c269019a0144369864b00ca1a7407183c9001207c46a244558c5611521dec1b703e50396059847d0166056407285110c061342059c02109de017c02e805b09160ef436e8707086213e452f8a9b143e291c0688269090e1b3410d86df147634240db81f305ca0b9c53d80b30dca144a059c0b302ae1d7227cc70709de120437584f88e0f018402d84ef00ba2a3c5488a190a0a120c3b886eb8a2618140ab877509721b8a36ec3bd00c2017436e86eb07ce2d3c09f848302ae1b8a375c0610e6613bc02e8c8b18422d44067842704d2064c10d8a11006a286c059806100a2144c30e8157035605ec0c48aff00ee091c6c246dd877a017c02e843107be0f745f28b551852086c0c98487019a1b745da86cd00ca06dc36383b901c51b9605e861d06ad1b7621880510326121c36686d3819a09a435f8bbb0c5e000c03444f982ae1b92245c221077b01843a086eb07be0d8e1ee8c5485b727dc1f189f2804313e41de86d307ba0f7c010822118a900861de86d3091613e40104125839e0b6a010c36307be0f641ee805f00ba0144010801117ca27f46408c5516aa30a4308821b019a055c29c8bb5076200d42018597082e2c2412381250db91b4e24584f9077a0d8c030805d0042004438383e507ce31ec6248b4f13ee086c09f8bb102ae18441108539183e0ec42cb84170da6091c57e47078e66018402e8051004200446258b51191627e41f180cf18fa086c5d98157006a184429c82210762308420184130b2e105c1348c8715fe108c383436380c20d8c3a586eb00c2088460f83e718411d2e1ee83df0ec631521b1c36307ba0f7c2878c9a86c7018437583630e651bae625854387ce31221b1c36304d21d2c06680610a86086c5d94543827e0f9c2a181911b1d150e30e80bd00c231ac1ab83090dd50d8e134874b019a187405e80610a8604fc1f3836305ca0b9c1ab8c6a8e97018402e8b5107ce2d3a2a1c50f19210ef627c848b00c2016c2a18741077a2a443998a8f07c22a04287805b00c2086c51a805d143226b45478051004200440ab86110a7208841d88a590806104c20b859701a209a45468a09084600e4383c247024a1b221dec74100b6150c02f805d00a20084008874b1366) (q (ReplayFast.packedGroup 6 0x8f40e4857c99b30dac3084cbf8a3a15fa658cbcd05ce30d2174c2bd05d132a629189fa992f0b1c17d4c9586120bd2279c433036e13ca647c1cd168d320e2e785c705f531fe2ec84790ba531f611b8622986327ec11b878093f716344fd459d8b0e16722adc09f0ab52b4e2c98ad2811f032404745098b16142236cc0e70db130962f68615061a3092279c54509e6019a154c3e3006e01aa14ec2a9053a030a613c5d9099a27ba612c4c50c11306602683ae84ff09fc6ca4c178afe070c2ae414d98222e74575814d1799294603f8085083904c609882fa8037020404180b914a2006a069c0d30149222e2e785c705f11d563aa888a981b041c4f54c09816a06ca5f7c04d02392e9e5d388dc93e700bc0b789f297d30afc5d44bad877e25d22cec59d0afd2e4e58181b2970b0204041833a8ddf2fa43778b8497172fd4608824315d52b560428bac95872b0c5f78adf048a2e4a561cac30482091c56a4ac39586090c5c54bfd820a06ca5f6c1710f7d2fae27f84e897b709ec13f857e97af09ec11e4bbb973a2bac1238c108e631cc44bf42eb80760baa5dbc0ef026d2eb61bf802e9757030411e438b871610025ccc13505f51d563aa84b317312e9e45e833f114d2e6643a887b095222020edc0ff03b52dfe2f788430ba525861be8854893b12744b04b5d85f603ce07985d296b330445ce824117e92d2e2c185a104792d2607f802e91fb2024254880490ab0b0c162802e90870b244214823901a20c4253882290870b2c01746e58dca215424d8842911f027c20d488b9116223a3d4c33f0f5112ae25588fc966f1f6427887d69277245c224893a965f17b43e84b2d81d603b42e94889816e06ca3e8c2cb05ed065e0cb80c28f93181c61f44b1889212c23dfc46909cd1e0e3c185f689630e542538c8086970d2c06144af8f7e12c425784950fad1efe4a387d1094623e2258c90309321efa24bc497096212b425c87c88963125c47c84b10f65125e24b84a111f11e1e3c38abf11112c561608af68f9f1f3c588cb11128b12bc24c89028f9f25143e784a311ed2c463de84950fa9285e5a58a1707ba2d22586c17309d52c16123829a9603172423f4afb89d6140257cc6150da12bde0c28a4c95eb02d41ab4af386fa0f3a56ec12716752b6613e835695a32ae417148e187362382433c839039e219a564caf917592b1635386ae91c30e64475452587360e6447043c98a4a0f22293c527005d1d7630d875c9573075c0f1802e956735742284ab181a216ac1368d0091d30e6c1cc88e891c70e6c1cc88e28e67012c33b449389261cca556c39912452a6610682fa952b05cc4228a7695230c3430444d982e6293216cc2d909b116fe16a85bf0a612a0e0b98c9494c3011408e48fd94c223bc24f87b08fa71f4c47e84990f691f4e24a84af0fa5298624d84b50f91293e226844911e9293619d8b2d066d29062258ca894672afc43a4897802e00b41d7488b912e129c4404755911612b443d401b8102006c4f946e3926a0cd2059c7550dc612743e780b312891c1e3aa86e30e0e257a3aaca330eaa263a519c941129a12844784a218bea286e2f185df1141284609a82f48a4314840ec853e8b83170423f4a0790ba13c442d49f3866e0ce40418934896f02040418338893b12dc24e84b30f6527ae05881b292c3258425284b911f925863da84a10fa524d616682cf005d21162758795887213fa3c8c44d0b5d1e260e78b46888700bc16684428f0f17842fb4785808a02822e0c107099d149e2f785270ba50b662e082d88f07177c2f089708f03173c19a477588c211fc3b9c37f0ee301341d8476f858e0d3c19a476d892211fa0bfc17f0ff11da62ea82c70bda174a1b2c59106c91d961ab833488bb117422d89608c57081c315476381122bb23afc5ed060e0bda3aec2b106e51d6e2f782fa8eaf129c24989028eab125c25688fc8ea7138c2e945e78bce17da3a8c1cf16b91d360e7816c871b0e2c1c6474b858e0d2419b462b8bde18aa126c08904991d1e19e8cf08e87073416a4741887616d2366c6cd08e51c3e38789828e67116c1cd846c813b027412f472d810a32ac23f837f0e4f040401747238bc6224a390c0e902ed1c7618282f48e2b03a408b47138056006408e40658baa0192387c49312d91c2e15382628dd303bc0bb45bb8b7617da36ec2a30dd112ae25586dc8e0f127425988ee8d73034435c4703981229b2380c5d516011bfe2ea8b368dfb178442d46fb8732337237cc2a304c50046008875686cb0aac1b246eb8446098a374c1e104c51b9e227850a8dcb129c24988448dc7129c254849312011b7625384930f651b4e15282628d9f11bc366c5c105ad1b1e06786fa89bf018426f467183c619c217ec18d05f91b1603b86e68d830e5c247422f887e08ba351c4290d8902fe2c680be811f00e404742eb81960baa12ac0cb04a90d8621183608ca3031c360462385820cd2140c5891531070e14081c289b7011405141f18b0e07c42c487910c46163438a81cf09b5011e02381ec89b701dc03d824d0e29103e2b183d2800b1514002440d88820ede14280c283e3188c20683b70ca21b2c35181a10c46194420683b70d961a8c0f881a7023507c603e80770ca2103c1c886cb0d46163403c807b0d8e11fc6a8846103e22aec2bb8ab4876f16341db84ef0ca2) (ReplayFast.packedGroup 6 0x45c08d804d164504ae0c5812a801334a46a4800906852a06024837f082a0ec21b4c3690c21193613b864c8b8717242e1477b8ef62aa41ef83db07ae2a123bdc77b15020f941f08a8e950331ec1f38a80878f0f1c6244e0b897e382630a85129c0f171c2e78dee923f185c48f45b78bea16dc2fc4c898b22274a174c33f05d12a462618a9095df049c5aa409d8b2e0ccc04e89348e3b2e0c32d45e9840e1c72174c5e9024e0ba256ec59713a518962528adc8557186c15542bb92c227c419a41d1991207b2006c1b700ae091c01c80770cde0034314862505760742326c4330a8a19324a0c1091a01093e044824e8a130fe46ab84690232013402285088fa7160c2be82850b4d1f2e30e8c68895712ac3e988f10f96128c4a04aa788fa2c62552c04d15dd021e0438aa5154d381606e81b29c07049c0a04e018476072a6ffc04d08fa306c08e4dc786a630d2594c22712c30a1c104430386060c9248fc31311eb0b8c2e5860891d3145c36b481b8b12371a253c80f094e126c40d45b391d223d41cb891e8b6316cc2d8861080c301844b04b19809a1c4c1d94087810e2a9458c8247165137f604382430ddd37ee31083ca9bf3005c01481189bef02d40d54689809a1a226fac2e117e50c4618882e29be70cfc4604be98b1a1bfa293c2bf17d2149a6f8c0d509b537be31083ce8c33186458f4ded8b0e163415947678b161d9a6f5c02d047a0a140724de98b1a08dc130470b8b22077c385415f8b42057a6f3c1dd1a9d37962cb82629bc700ac00c81169bc320e4418844d1031377e042843901853776306837285f317242e882f885570aac1b9475d8eba15b26edc5230a3a15b23afc6171b0a1d7a340c63b0c5e1a043288d4508960a526ecc5950a7d191e07086469baf163411b85829bab0fe432c4dd38c1a1062447c597111d19a62e785c705ed0fb621381950d7d001e21380cb080e13540b586691a3e1aac32083ed000e02326e8c5a70876160a04dc07f013627ca6e7c3f31b9b162c3334da9806e0f8c6d44dcb8aa2301a6e4c03500da18bc6a58ba09b4f099c6d342f187ba36a20e2c1c505e208226e3c51d0a7d370e2a881eb05b615b41c485890a7d37061be82da9b7f16341314dbd803236aa6ddc6b508a121b61ea886c89af0b9c26b4db9819e21ea5b2c0dd16c936de211837907dd1ae62d586b881e703c40794afb8af62bea6dac5ab052936ce2a88b0e975f053c09a41f38cca2eba004c00903e536a6067806c9b4f090414a454f81a209dc1ee80048a97153c2a54b1b820e0482554caa9150e0f746404aa987aa0f6454d48d785c6012c08c48b98b220a9c6c747ad91b622e419f88a08f53227c46b833f116d1e9e3d387a90f592a96552824504822aa2552caa504862c6a4c8c4f9132136266c489fc9b4b06246d04c53818e314a6d0c045023d357e02485d70bb2357a6bdc04d023d357e1bf8d7a919b01246af44fd89fa28bc06148c981ea05d2458c89111620cfc46448b39166224c19f88cc9b3f005c644c02d07652fae2c98bea98e301fc0418c7097d70e9c52846dd8b2a1b720e9c083170a173c0e98704946f01fc0418a36945f02ec042808117d5280e03f80830c1a0982057ca2d015d280603f8083191127664ec858093ff280451789ff0482280a517c243048a28ba6cec085010217242754705817602e404280830e092bbe23e83b2949702ec27f4a2d810602045774a01940228b41238a4a85a300b401582d08e0316443804d998056119c6cbc17509d53646041808501bd028e13080d70145363e0ee825c85770aec16b4d8d851615fa6c5c43b0cc1300e06c8c02938f0f744e34d8987ba27e26bcc0cf019a278a14ccd79053107de0db81f69b0f05cc3a546998d320f126c2c20f06e528ce51988f693cb09dc13489e49b0706dc6c0c26903e935f610d89a89af710541da4d758c7a02326b9c209044d0aa606782a89acf101c3634d638baa1764383470f8e1e254a6afc5d70bb2290a59bcb370fbd33fe0688cfe9abb024c1314d5b8bb2356617d8b5d0269355e09084ea8f931f2464049bf802e26fa6aac0cd1aed1d4e06c81ac8e9f0e9c23f427f888209fa341c4410872199a2cec05300aa016450c41b9819a099c0dc803504820a4c34181d081a7181c3a7401f805a009400f80170dc500f601e80d28a33013423f43938ea60cea0e9c5230b390036123800d000e19bc31e8629011e074c28c83930a5d1efe07487be9a9f0c041924005886600126a2c0c700d9350601383b0825703840954d3f81c205aa60acc15047934f626981769a6f090c13382929a6b14f46824d31982a3292697cd79052501ae019806a8bc7178c2f088769a4f00546934d2b80f601e455a4cff84da33fa693c02b07613496016802b05a21992681c07b04ce09046814d1d8a8206dc0fa4d1b978e0b9c6174d178b1a019268ac0ef0269335e01f8cd69a2300fc08e4d0f81b206ca65fc589197d343637b82269a17164412e4d0987f213aa683c4f70a251cde066873700d9341602781ec9a0303ec0174cfb887210025f4c5db17d133c62c586fe99db32ac23f4ce187fe139264cc2ff0649000e0278ad4800301e400080031a2d10b62168427086a326266ec4d516bd328e0688d9e90f7014c6c0487990f221dc651887a8e1b1094242870c878b10ac1bd83c48393))) (q (ReplayFast.packedGroup 6 0x42c52a41e982ce07a438b82e3021239e274cca1b0bed35762638bcc946f28dc14f8d5d018539360f28e4c9d2f1c8419d4e7987462152724cad31bfb04440808a549b87107c56a888e9a1b0a9c2c8825d04c627c46864b5b879e0e1c23f4afb8582392253bc6e114ed115e0688456957711ec73c48fd80f22aea3afc2ef16b50c1e183875e8d03032c34048d7887e370a411c2bf11ad20762208afa8d7309b435c46e3851e37f2003c18f000d12a62548822896712dc37141db83b63a22254c8fd095212cc40e4e95809a278248dc5c91b451b4e1108de4812f165c04b86d28f830e641cb88850f82049c48d46658cca0ed602683b49d270e641cb87c08eab2afc3aa48af87320e5c45746898bb61a22712c0b91c493a461038e729d1b0c5442a8e8c88cb0c3c2e884651d1f118c56842018e4617da0e5c20103953a36680802915a1392618a8e48839708cc0e5424f8522093a385c0990e153a2e3388e8985c6043c42a4e87874a3a1616185269d072cb408c4e8188ca076273fc46909c939f60f28d4e9cf7068408d41d983ce07640174e7981da2fba73bc4f1131139d605b81b0839307242c04d5788c2355a739cd6f05f539c60b1814f05f539be1a780c28a4f04542934e6d9cda11fc1d08e0c9cdb118c7064e6b834a2f4a293c103005d0c262f78207061204c42ed81090a4d04c616581308c570d24182862a87db09ac1f64e6981ce0bea733c0e9023138861fb8dd2949f388462a48df949e237a732c3ff1bad33e667c81ac9c3b0ffc2be48a98546343437c48778bc6246238fc8810e3e21da2d2c5a30b4a030a438ce1d115221c26f9c353110630d4454ce1d1be622a270ec8ad067e220a701ce1d0ccd127e24f8e028bc7178c2fb47bf8f7e0d0a595c0b503612c7605b81aa95cf2aac58e824516552b8e7328ae7080e10145714ae7987a102c5734e6595d231442048c3e95071dd454148ab90860bea424c8ab19aa2122708c7750559241e48388489b4717342e88e10920f073c40645258a4a241a206c2af1b450046008840c99ff004467f4469802211a2542c0111509075600881d49c1b004470643b780220eda4a0c01112810276008809c9bbf00446ef43c980220f22293c0110a4d057e008815e8137004404d41f3802207ca001c01100052f4e0088bd296ff00445bf4a558022295227ec01109f9368e0088da299db004467646e380221b8a14ec011053934060088d0084ff004413f49f3802227ca0cbc011032d2b560088ad483b700440ed434b80220d2a393c0110e4d21560088854908700444214ab980222ae249ac0111269110e00884428e5b00443964d95802236525f0c01117c10a7e008829e8d1f00443474a29802228a2338c0110ce1030e00880c2805f00440174cab802232aa731c39b0f5d398616083151689397e1e189fa9cb324544758e4b1cb2242a72ec5db163d396e08284c89cb311346404e578bb6008260bc523182d39562ed8cae84c3165c04f8260949f293c4784e538e0e17d2423c48f10161cbc42348fb89aa23ea728c5d50ad91e0611b87811bad393e24989029c9b0c545ef4e35888213fa53bc01102e629dc0878e349c9723dc470890e99c300442348ce1005d0f0e00883c29c9303ec568c01115a1388e00881d7157214a47114e15812619e23dec7bd1c29391e2c686109c8b06140d54da1802201fc6d0802f1956390e1d0847e9c830cc40bc4133890e04ca5a4c011021e2d22079c0f30269001613b80049c7f0ddc1ce44f386ee13ca71ec58b0f9527fe30d89d2810f27fc561813f010d100626984009bcb027c6f24cb199622cea71dc4c108fd38e628b83990a5d38de2f586089a37346c5a14e358ba211a4719c23b067538c611b8aaf0672173c16383bb13f538be2e98333182938b62be8583050a3052715c0c106b12a462f68a909c53101c3284cff8102030a503ca0710c12af62148cfe8483090455e4e2786fa02dc1e54abb80ee01f455d4e25945a0d5269ccc8b0b563082391c5e10e4510ce1bb8059086634e2711c5d308d311a4233802e9c4331742d58c1088af10a42d584569bb3375c21d89fa9b8b14746ec492d899e1dd2436c58d0a5608d42bf4679846e3712099c86d0cf204ca206c0830819195e03c86569193120c095432f865e232248ec8e7123a0e644964005818e0012404c4f1120512a625684a91011387e29483ff0b0938765c1855c8d7310a435c4e1b843a29aa70cc07b04ce192a3dec49d1216127c3de4e17894e207270ac49d0faa240425a8966890312042418b429bb307846ec4e1380e6089a708cdfb0ab934b63a785cd15a5348e0478d2d1a4535060098d408d93032c3644e0f8876100208fc02b0032047a143c2f9050e170a65fc04f0a7a290a0eac1d503be00ba364c40708461b22138c27504e22ee2144c9f104120a2465f4b5b81e204ea36acb5b0da9383607e810b005d36661fa8d989a6f032469b4ca38852328a26fc08109bd1cfe215873e9c0f10146db45c58b8a381a436c42510d937c60ad807499af051466b406b818e01aa6a2c0331a89052e0a58d0e8037009c00d4d2b831237c2672c1850e412e4603b8d2a96bb0b2c5ae4b4b8b0e2d2a558c42915611f3e0648b908037004c00d4497892e1f3a63dcb8308350ede2be8583087e0eda554c0d50d192a160258ce48687) (q (ReplayFast.packedGroup 6 0x3c050820508fa04340f28575015e075c293837d0df221da102c00f0142081423e891e840b003c0268569014233c46938d41078626fc56a856515e6185c086835b039a077410682170f7a029c1b981390b3a11f430485cb0dfe1d240d482051a0e38ac67288fd067615cc37c867d000a29ac5298a2314e2284c0c58abc8ec70f9c1ee8afe8e933a14667883d0b4e38443b186f98a860d8a1a5c34b0fb6112c3e1400f8142003c6ed86f905c6206c2e8856d08fe0b8c1618c99015e149c2e585d117be043426787cb0b1a1ae41138bd7144a0e3c2b8855c8d7306a410786b88df3003c050810d03ca15d42b680a103ae078c05785270056176c16f86f8801f02842b28cf1001e32641718bdf123e02bc2e885cf0586045425f85270e922fa437f8b6717ae19d41c783c707fe203c40484fb0fdd19d65c18674801f028430b810d03ba078c0eb82170f7a003c65583730a4e14a43d0847e8ec720243b1800514dd1e862ed84bf0bfe174c1608cf88f3f2e0c60382808ec71e843d787630f3d1ef608689368f733a9c51e401d942e1f7400e400f945a003a37ccb29078e21da2bac56d041a39c200ec01d143110ce27d877b1d450a5e14b87bc8697112422787c68543185c71b4297893a1f52050cccd01410a2604283f71d1908161a58ca517a61612050c5db0142068e30d8b1e8143068c050830f040a0a2464c8df91d2a1d2440d856c851308140d1830f014239cc0e681e503c6075c0ee82a105120a5c2198575014e19f437c8617126e0dcc4b080df15c6362c00287b914d6299c53280bd14091ee65438a0f08162a6a37cc20503ca15b233ec7b9168e1eda2bac43303ca0c3c05081e305120a5c71e8cdf095613ec751443383ca0c3c05081e303ba0a2414b81a30bb6133426486171c7a0dcc2ff80a719b209be137835995c623b2002c2ff06b204fc59a8aab000a2cfa1accaeb1896001462e42ff979a04fc5904297814208140f182a1052e1dea150ca41079d0a5e0d180a1061e176c2668617126e0dcc2ff829715c20f3c1608620852f0c3c1e3426f8aea3a0a102c1a301420c3c29182ff04de0b8c5ef82270b9627842ab82050aa6011414b8c1706b2377214bc58d0df109be0508565092e148c17f856103c60a2413785e319750a2652083b284df078c0508565099a1dec29185db0aaa3a0a0d1c30f014239cc15882af05460a8410b8c991bf23a541718bdf1036173c1628bd713c2006402281a3051208242b6891f099238f41ac829702ea374433e8b91078e203c4768ae30ae22b9c4778bdd04de10cc173887d11d221fa188cdb910f6031c57442898aca13341f541a397060b6c2c240df91ce2d1c47240a1861e028464c83110586037c30d8ea081bf04240508c99015e0c4442a82c3061e2f7c06f82270e92068c35c82890ad91ae610286b9018638ac6ee47498c2e15943a440df8212028418885cf058a0b0c1878bdf05462f5c06f88791932259c43b856d02b21dec512cb830aa216124b3c0a102b2247a06fc81b15aa037a43cc3ad15aa19623f7caed173e09145fb40a181421b1630d8e5c8d731694102866707f6030a33acc070b0902860eb81e502120c3c10681a7014215b426381a305be1b6474e875b015e3a342d280e5075a0fae3bd887681430c3c10b81a7041a07740eb81e50212185c2b2896703460dcc0578e8d02b2338c05083ad0533162c63440a1805604ec29480a1027a0d6c14c83eb17060f443138c07084216145be8ce10fde202462b86b900ae1b14537867500dd1b166a38b7515da2cf462f8c1303161b1235cc8fd17822f8c5248acd16c62c9c5f3840700a6062c35c47ef91fa1fbc02b887907ce0f845128a8b1512295c0c78abc90f329ac1f28c3e8fdf1fbc52283e517b11fbe1f383e1147d0fae2e48529067a1dec1c783eb07fe0fec43c834b115a1fbc1948908853304cc6038a4f053104ce2e4802b027614a41c783ff07f613ec5f0813292b7327c49c895b0962262a1b1cc4b06c629b2753cbc707ba2f2a752c58d0af60fdc0514dd19ba215fa751c80918b50a16142823c996f160465b8dd10a5233122c0c57f0b0202141e14ea18562158c3a44e9f94762ed41ee8bb2987301341d94bdd97022b1c1228bb895c338ac1e84a47948e2f741ee8be4886730e45708c2f14c630b4063854508652fee61b8b3d05ce2f3a137c26f04ee09d45fd4823980e0e3a17fc2ff10453a762ed82df01f62ca274dc02b00320462742c0b5035904ce5c58b3b18b62bac6258c5502663102739c139057e2b4a6cdc5ef1b3539c615f8dfb8bde39ca594c5550c4233146fd48238bb6208a404c909101224324b3cce7057e17b473847dd87c60f645a7474996520dca394c1151b550f1e1e387290e9229aa3eac7dd096a126c3ea47dd8fba128c4b3446588ca11fc1d0810315a33a1456845438a8629ac1ed8a668a870f7c2a14e91836e00346c04823904617bc5964e79857e17bc7484aa5954a3102477c7b110ea049c4774cbb920233bc47b4b31889224e214ccc5d14da30445e68aeb04ee033414c8b308e531ca41ea8a6495a70b8c0258cba954b29b41ec8c4a94ab01345528a418056046249bc5ed057e3264189820d1ce511b623685bd0a5d20de15f85ed1046039c54c44a59226266441b8a41126d042e4b784a50fc503f65f58ad301fa) (ReplayFast.packedGroup 6 0x12442af81610141157e48b890d1012157c476433f8bba12a42b4800f10e21ea42b2833e8f270b8c07d81090b9e0b0c01785650e091c3e3098b1e89f3265c29a8b4709f1145601583ff08d2365a254c81b0e1e12a40f181d7000a145414487ef0a521e7468045159036003c5d385dd0e1e12a40f181e503ae07341a980050fba14542948d010a621e4a40dc70f0ac6286c2ee8e528fbb07941d6856310ee075c3f78b0f043a0282387c00f04022e9c25481e510ee17741a980050bea0eb43ee895b18e6318c3aa870e8beb078c0eb82890b160a142948b871a010a162c58659050a15f2254c81b05c60b0c2e785cb0ba200142ee84a90ace17d44164839872a0e64498482d801e2e9c43b810901f60d4c3f7877515aa265c3aa870718c91d561cb8399124117d62b18a1b0eaa17d2254c81b05c60b0c2e785cb0ba2001408480fb0bba176c10087bd001e21dc5d383530eea0eb4053899712b62e8c6398af118c612a412385af0b65206e0ac80049003365c04283ff1d191f762ee84c68aa7327c2a947bd9036162456a8e2c8eeb176c144858b1c5916e62db85f50b7225522dbc5b70e36248a2eec10d000912e667987ac857707343de425b92ea33bc4af41f3816630d2030c5cd0e0a32aa002cccd105a003c03082c117be2d140eb81e503c607cc2b285dd0ad6085c25c86150c12172416082bb02722f7c0e68a2d0a4e11fc1ba8e4307220df412d80050fba2c746fb85a70ee9001658e8df70b4e0d5c3ba8005147a298c5388a6714260b9c32647758a86291c3848c5d14da31542a78c4a8bbb0184160800f17be078c41681f3097e12e20f9c06105822f7c0f1800f03e612e608c80e9149907ce41685db0c3207cc10087e883e701845ef81e3145a075c65587750a4e0b045a2800f0206176c23f81f306fa04e443b8df71972177410683570972150c3848cb1100221cc14888a28eeb133443b806108fa0f1c5168bdf03ae149c16085db10721882030c00f00c202c40d5426f8c2a1822030c06104de079474a881a84df018474d800f04de30e43ba8565079e21142578dc6908b21c42578aa48eeb003c030826f06a61c8e24b8201174e30d2137c061001e20b42ed826f03ba27840228df70a2236fc30882a51bd914be1008ba684df0184391856914aa20b428885db17f220b428885650bb618442b5800f163a0f441e38df91bee08246a885db1972089c0f185ff04dd0cfe3d685170a5e1b041cc88af110a0cfc4614723899a01860078353105a1dd45a281dd0ba20454422847f00c2215443b87230f4e225a391c353112e2e9c39184b9897217d242ac61511e921163ba882d0a2216346344775908a20b40078103022a21f423f885510fe0ec43ba89bf07060dfc58e8df7047a14042c1860d0a25225e2a1888198e629ec1ee8c6c90ff3a1c505487d8ba23a3a42ac3a115a1211641684bf0922040c08a847908fa14442ed800f06a618446fb83c3163e162465c8877108a075c16f85d30bba17c459480a10bea2e9a422c877044e15b42ab83c6907315542f847758eea355a416c00f035d04be0978a7a81b701d437b80db1b7d1f1e16088551bd61f1a3fdc21d0ef51bc61e986f1161e03040e447f7874238844e945e79232244c2f388828fdf161c5a5857c8fbb14d43db47db82ee29323eaca7b07b231b23e5c3d1175619d20c1c18310711f1e2e7872910a91f0e1b382268f7b1ef441d44a7894e20b23dec93d049a1fe23ddc23d1ba1060e49c81830fed1ece23a895e8f43132c2bac4fb0ae919ce70f867319c11d8e2948581198a169a3a4c20d14211ca61fb86588d8b087c31246b98a521612338c94d1252260c47489868c4b2114273457588ca316a29dc83b0ff2060c49e4465931e25fc27889748747238c47843138aae089a187cb3918660b9c5e541338ec62c22097cc7307c63192050c12f01420f641f18c6a825f318c53983dd18c102be01583b2801f333400781a1001e066405780df82261322057c12f123e02bc29d86fe815f04bc678812f0c2e0c4c304891f0542085c0078373031206745bc80af0ce206840cc811309560734157813317062b8c38180de83732d545a68a1e825f15d4007830f025e06e429e83a3091a3a221b1c383070200ac01685db01ca21e42a582c11bd506e6362800f0aea0c3c0cc81a1052e04bc2b68e79009a02bc2328a4306c621da097c00f03320c3c0d082970aea013436285db055e044c29c853d075e0df42b0812f03721ec467787b2837305ec74f834b153634ac0a38b09160a1c22097c575009a003c08983af06fa066464c8c1b026e225c0d086c5052e05ec1ad85db05a634ac0a386dd044e08244f88265158604bc35c88070c4a1fea097ce9f0e1206e40978763141d1c2652f8c2907ba30820dcca9b0372302a2bac5750df3079440d46b9920222042a98aee8cfb178c72c4575801e044c0cc84970d8a15b41878e790e0621da2a9c91511d6113448542af82260eb2007c30f001d07d638481f504d230aa102c7bb0f5e11343da41a388c6149a050ca7507aa29e2007c0a1021a003c06c8728801f176c0d180a1021a176c007804d040a376c2ba810319320b8c5ef80af0ba2172c16180611d0e149c56a856d0aa638b415782271bba1ae467c42af8ada376c10782af0b4a15722a9c58d0546199c2a982268aeb))))) (q (q (q (ReplayFast.packedGroup 6 0xb40388005001e14a4091857d0d7216341c2c23d016a2ff2142c8b111661cec3d341238a52048c2b2837f07fe00b40028285070a087408288f500ea036c30680b50f750e160028113001e0d4c3bd8871070a041425543858ef613ec4048c76850b00140898284867f028423788f8850b396c0024123800a0dfc37c80710ada0dfc29481130ac221dc091855d020a084c268877a8247172c17184c7024501c6002800f00e2093e745810513d507ce0ee81051a1901c603881f3087e15941e841f3800a01c40898387012e003c1a98201174e093c2db4097810a0e147454071812e01c400281f30ad20cfc0268113076600b401583831b860a1219fc58b14a2156c7458529055f37ac39441f3801e0d4c1008ba7000a04140028113099607ca04bc071000a02141fb8e8a80e301c42b58096849f38d427240df9162336c4594097800a04140388569000a0abc03885690aca0c4c03a8097000a093c06f82e30ef607342a38910862702d405b85a685030f0c2bc856f01721d8a127c5d10b9e093a091c2af0245093e1c787051d1501c6002810500e20774267800501b6003c08980b307d60d4c6f983ad1102158412e41798a521fba038c00f000a133c08980970bb602cc6f98179043a01d417180b1016a01c407f85d10b96173c1618e8b047a1ef443c838e82f3003c1a9852f1101025e0028105012d048e3fd8876812f00140428e8b012e0dfc089800f095637cc666877a812f037c002c1790246025c516800515f600ac160800f049e1f6c23384e5034a03941dd80110669093e0bc8123012e28b40028afb001e00ac16087db08ce139427f844101c905e60918097145a001457d802b0582003c1fa87da824705e409180970582176c516800515f61884015800f0aaa093c2f8861507a2341c3ed424f898a17c2091c005024615ac04b8e4d021a2f7c2b1821d075a116a091c005012e393408683ad02f22f7c0e6821d024613142b283128247025c5ef821d000a393408683ad1cc204240e68a2d15f600ac01682c1001e176c2b682810246178c40687ed11d622fc1278914850312441d68281078e178c19f417982f215ac22e446f8a5211bc23a8c2308b20e3c1ff852488bb025c516800515f60b040bc85631c9a04345ef85db043a11742f8862088bb179c1d684c70ef5116e1e385e6867f243c194c8e108e90a061d683c711ee32b443a4179800a025c0bc800f17be393410e82811cea0f42140c10d075a2f7c0e6828106271dec47c83130b7a11cc4888b4707362472189c53112210a060868bdf039a12441d68281078e11bc2de845b0a6223fa140c3ad078e237c28588f083d30ffc1c741798aca025c516800515f63934084802b005a2f7c08682c10bb60eb426387070246028a0b3ce1f0472030a091c21d16521dea051c3ad0cf9025e002810906522d140ee85d10b9e043404b85670ac216540b387170ad207a40518e8d07220dfc1be89f105021f4c18980b7088205e426d82630cda088c007825d06a6130419f8a330e3e2da461b8123090223ea19fc00f06a61174240833f095a25d2260c00f04ba0d4c260847511f1130622e8475067f22445b48d1b024613544a483bf127d0c4e260828084bb2e9c43885b91441025e002832903ba097419f8313012e003c0d8445d94fa31bc1ee8c748627001419481dd04ba0c4c19fc4c510a90c4e0028109065207742c680a3168a173c086825d18e23a342b289f1046215ac0078353075a0c4c19f845d0afa0ffc1c284f309161baa279c77b09f620245d28c6f18ce31e42798bd488bb173c2e8857b0ab2169a19fc58d0c0631a2189c7a9116221c471c87ac84bb001419481dd021a097472a810914063a346cc8201132e21dc4af839908b909761948b450586077412e82a70b2222e413182310ac6122c6b9425d801e001419481dd021a21dc2af83ad168a0d4c084858d18e23a342b683130b1a21dc2af83ad0b9e17441a9825d0cce0e1411180a08627098c2458313014109761d68ea5067d028e051825c8b6f131c38384fb08ca31da2afc7a9116216e438d45158eaa20e44a944c18fa6110409084ec867f235c1c74329867e0ca4254c5db0c310ca600284a9000a04242ed832903ca0b8c07d85d10b96173c16187bc8653001419f81090982157c30a84c510aa18240eb83291b3a1452194c00f0f52227c3fa88b7065225e22afc4c1132e2afc44f45158a2a3a32260c4c10b6e0cfc2af8855039a151a2dbc005067e13142afc56d09830014086856510ee13040e6855f0bba12b447085348983003c260856510ee0014086810905c603ec2e888010b6e177425688e108bb117423945dd91222afc4af45b9974e12b43c345b7875a21dc1a985b9174e1d54632455f8b6e1d5429a44c1800a0cfc2628877098212442dc87550f650cfe002833f095317d417181090ba2172c2e78774867f12a4002833f0aca1c3c1e785dd0abd1c3e254833f0aca00b429487cb0e1e17760e684a90aca15a42ee83ad0a8e1fec48845478a6a2d1c2a3470f801e14a401684a9067e15ac2b288f50c1a2cac3dd455f85c603ec08485cf05861c14017433f867e12a42b485dd075a0014007870f0f26075c0f18d0101760f2c517856b0abd1c3e2548005067e15a42ee83ad001e176c01685290e1e15943e5855f07fe119c1c7455f86a6) (q (ReplayFast.packedGroup 6 0x812069c0d30ac2034c73e8e9885872c2c56f8a0f16122bfc2a78aca857b00d417841cb83ea072a144c1e303ae003c10680fb0512072c3f78e250cd10a660af857e851b39bc19b41e988d207a212dc20306a9072e1e182af005d05e62c0808307863874017410b9c26030a069c1cb003a034c00781a30216008c71287488217068c0f181d7039a17ec0e5817919561db41c8853502150806250896283fb0cc433941f59c4a1c1409a888a83bb08345cc41cb821a05e62fd801d057e034c2ed87830bde081c2918d59001e081c2f785db0a462d7415f82f70be60414712817915721884383855d0b4639aa0bcc2bf05ee003c5ef8d6102f1068e6a7801c82f30bec2448226826711043e9412f86020072069c3010401028651685270b161fda00ec01d0952001418b812f01a6007405088b90452003c46e88bd194e229a069c005062a028e24e85fa8143001418a8317052e003c0978005062e21dc06980a3174e00742c381790141034e002831710ee0c5424e801d0b0e04bc0518179001e12e4050c00f025e0d4c00282251102034c050412f803a159c09981130bb600742c38adb000a0c5418b80b30396001418b8133025e257c1948996825f068c09741cb814628820d1c00f058200742d087650af6001418b8587014610642f88688825f03940974133801e001418a801d01bf176c30c81ae8147158c00ec005062e04cc00780df000a088418b801d174e22f446e88a7057a0d7441d80a304520c9a099c99d003b00742b08e9881bf007437c81e5009a003c28e82c101be0e446c88561000a0c5c18a8e9903462b5401783a50702257c74d8b0d0265068e1c8810301da03a460d895f1a1204ce5888730825f0b045168005001e0b8408780ff16920f0c06fce01047607f43b240db92ea1fa44af849904b500760028317003a15b2051c58d1b1d025e2e2867480730304104401d800a089404b81dd0072007400281130da60eb204bc039003a044c0878c3906c60eb201cc01d01fe001416e8113001e0c5c18a85db15ee0d4c43b84cd092e04dc3bd81b9025e15446648b830f5222c422c8dcd0f8211c200ec039000a003c18b831505ba133423e8139003a0d4c43b8201174e025c2a6855518fd0076002831500720c5c266813908fa040c08a82dd145a0f2463f85550402007443b4097812e2d0450a83d91685007600e809792ea0a643f44039800a028c18a8317001e0b7406f80db06a621dc0d18201174e00e401689bf026500e600780db06a6001418b83150146086c10882dd0442037c0d18201174e040c43b81150a82176c1698b29012e11ec2a58038834721dc1a981150206176c1008ba7070a0f240fa802d026611ec2e98555051a2202099c097163a0f2a06dc00f000a0c5c18a80a30442086c10880df05ba072c06d89bf0265036e1008115020628b42a085db05a6068c06d8b290a9600e443b4299824e229a01ccaa9051a00e20e5c00f000a0c5c18a80a30442086c10882dd01be080408a8103145a0f242a085db05a607d401681cb026611ec221854b0aaa24641468d5100710a363f484a312e907d60d18e430a4d037e146887701be125c0fa428d81be0b742ed88770a461dec2a885550ba62e0c2c2857d0472183428984df149904ce1608103001e04ca051c005062e003c051861f053104ce59187da8147001418b8315026602cc26883ad014617ec4ad8515190107d61a9855f025d04ce0898005001e0c540d740399d3e1c2452381b703ea19bc314813300721ce2099c133141d0a1648688f91222393c4764179961e1bc4016817885030ab459b425d8f62398c3db40df9d3630e2038c52b00e1036e08a8cec812f036c04b87d481b7318453983df18c9025e1f283d714e901c61e1828101061602002c5db00e2186404b82c1000a003c57b4097801e0d4c04b8071000a036c171810503ae07940f180ff02260974032858b075a037c1428e8b198a0f4c04280b100ea0a32142c00f06a6001406d811300e2097417181e500ca025c0eb8b450a521f2c08280df0b160eb410b821d041a0a14146c18901420d62142c02707f615c42bb828d1451037e45887a910e20e6406f425d81b60b8c0f2838881b701c4002819b05be001404b85cf0e0a3a2c00c82c300e2003c08980db1a2e15a442a87c70f960a1466683ad09220d4c19f40db800a044c16280970b9e1c1474580190586172c2e8800f06a6176c1c487bd092e13343cf80db1be6097444042638312098a1c4c56d012f00140078b15000a01c40cd8096870b08043ce41238402229a04bc0050aca003c0898353099a1c8a038c0050bb601c451682c11d1614a409180970b0e15f41c685630ad617c20f9c17308ce0ffc275409780e200141608a2d1d16048c072810517be0794089800f043a07cc2b283ad099212ac04b824f07a213fc53b8432849f03041ab41f380e22f7c10e8005058228b4745812301ca03fc0f181e503ae0414089856d0bb62ca41d684d101661dec0514123801e0eec00280710582025e0c2833680e30014007824f000a025c091800f00e20064015802d0b0e0e142c041238ac607ca04bc09700e2039204bc00500e2048c04b811307d60e24016857d0b1a1f2a1f5c37d001e0d4c2b28707098e21dc1008ba712b631ca06fc8b111661e9c24c80de871f17242e3838e8247) (ReplayFast.packedGroup 6 0xe1c27243a7961e2bcc20c42518bda0dca0f3c5d70b120f3207ec5610a3a0e9c07e852103ce32ac1288e0c87eb07746968e810e9d0fae21b83b683b30df40ec425b8612222c12d8c8287a726543738910879317b417182f8877717b4171811103d90e8e56a841a87372f6c65b40b38a52399405941a58b1a0ffc09981a486e71854319434f86e606741a680c2854b0b1c36d8aaf069e0e6c0bc82a51c290e6e294816f0786075404c8de8860f0b1c1a483068393185c6c283888187161c061815f0e8207221c7c4fb08ca0c9414b84cf19350e360ce80c287132cbc50843858bda17541b2c5cd0ba23562184cd1506110d8e114848e83d3044408083c303d10d660ee830182221c9a073c2cb01ce0c021a5c0150a3217445cc433f858e1b6a12ec005069616cc12e851702ce0e8c298833f06b2201c402849310050d660e7829110810d2e29683ad000a15b442385ed0c1218341a587fb0ef600f41118359091e129c39786e510bd0d66564871b091e207a1a5cb830b8a301c2be433f8f2223b20b3c16715590976296891d07360972194c71108fd0c962a9898b1662245218bca7f0ece375432f801081f703ec4cd430988c21892181c58b14fe0fe40994301840e1d6a17cc04b03d90bde38d884a85e316945df401f8466007a09ac2070bde17a43e8813484a30e8407283f71045078e0f183a107ee094420e42e786aa0be2171c029059207fc5cc42df9afe01ba16ec16f067504ce099857c85a335946a241a597da0692162c1bd044d0afe67a8daa857703440668a6a8307060c33c42ab855627ca157cbb7026e0b3c19b409d846e078c61886db067216c404e42ab847612ca14ec72b06ca0aac2cf81a917a50a660258677022d07d616681f4851b1b6c3a380be851300142dd82888517148c5bf42898dfa17da142c58705060a6212ec39711e509363e287cd072a1eda114ce9304b907f628c847f1a4e045a0fac52b1c010026173800883cb17645fc41e38a521ca20eec4631c85070600281c083af01146d041cb80661a020d2c6e119c1002613a8008813b020404e41a3819a37220c1c781186210ec14e41798b1a08dc4fd85a51ba1059e1cd839711f10526168838c825f2b5473f4115894a236a089c0c106a9043e23086c4821b15843c141098a321c52082c7d11421040e27d8c5b1896315453683dd101103fe486844b1255037e4598871077e1eb2033c1b7001a019a06dc811077e200a069c327188102862918e02812b164451b40218b9a15f200ec8290112249a002c00500420b0400e8301040e1b643ad4021800a003c2ed8021003a0afc2f782071b3638941aa830901820a2c6d14021825e001473c801c800b008418b8005003a0afc2f68105060603fc0ee4005803a028404a80df004217b415f83170ad2001400785db064a0bec17b81d7029238944a0868916f20e346e94095803a028404a8020814300842f682bf062e040c0868b99041a0c0a04ac5ed062e037c19f40218042007418082c1145a001406d858f01423a2c07283f70b3e106c0c380950519028600e802101b6001472b8d4f03c6075c516810915f603942cf80a108d213fc53f40a181b60014010801d1a9e0c0472b81d701421c1c06984fb08ca131c62d4109803a0c0406d80050042395c6a781d701421c1c06981e30232132c73380ed1a1215d206dc01d1cfa15b2059c2371d2d00860028021001e00746f38301020a353c08780ff03ae072a010c0b301b600741808de7000a034c2ed81a300421c1c14485090f4103ee5d6891881b700142c5801d1bce034c05980db01f604240388705055e3a32059c005003a0c046f3800f021a040c08a81cb03ae353a030c0b11b5500160598061025e034c00282bf1cfa04146a780ff039a13e42f681dc81bf08346a740b3822601860fa8285025e2f7c0f181e503ae0b0451685db00c202cc2c380df15f603ec1ff8e2302f2167c1d683d1071d037e059800f01bd02ce030812f000a07d45ef81e3145a0a1416085db016617b471180fb106d02ce0b38061050a04bc0fa8bdf03c607940eb81cd05822d1451680d301662bec07d8183045209320c1c6730669059e030812f000a07d45ef81e3145a075c142846903ca07341608b4501a6003c178818315f603ec29483ff19c213ac27b81fd0fa6188c2b981a502cd060e733833b04520b12059c00f01a604bc0fa8bdf03ca0b7c1608b450166060c16e8670850b07d4160812f057600142f6834b17be075c5168afb03c60b8c17885db0c42079433283290ff60a121a5c12f03ea2f7c15d81d703c60b8c41b800485e3309441b42e3945a040c65583c30ed20072162c2c5107632840c142bb81a604bc0fa8bdf05822d1474b8229057509361268991168e0bc2126c2e312621fcc1268834867f001415f8ad305f50ca60a48a98864f145472541f580c204bc0028de7001e068c0eb81e303ea20dc10680fb0bda0afc2ed82fb05ee05247128ca50da225041e1860d071a160a0fac12f000a034c73e80610346073427c406181a604bc0028de70bb60afc08681150206003c0fa83c300c217b429d40619ab6174c0ff8060862b07fc10187ba85e325b44a98b5313050b8e29985bd0a2e11cc4ab41e983d200ba16fc8d5118a232c4688493118d0b76285805b1bc10b1646a88d9118a23a446342058696))) (q (ReplayFast.packedGroup 6 0x2d7a14ac25b179603142288407080a2b1c5e280d7177a09b414a42a380da0a7606a8ac684df096c5e584571b662f42036cbcb179e109c12d80c5016e01dc0368b2100aa064c35f86ad08a2102c137406d97962f3c213825b018a02dc05a80b101b22d9451e8bbd006601b4363863908161ad45e28457052b37045e84293947a00cc5e5842704b6359a131cac1178d096e12d80b704c609be5608bc484c72f2c1f1825d81b228f212dc0d90f710926629824303f315ec5dc41f787f2223a0f6c1731c6107a63038c2083cf0f9c36341e18bb2104a0e4c53d0759070e2708cfa837311f45f74137819a2bcc1e7802b026e06e20dec477076506a626984fa82171034085417f83520a243a58165060e05fa0d4c2c7170a00140cc810c834717dc2f0890282e30d745b7824880c3004c030414d8bee177c489413580b201f4215864a825f29a453784d5144504560de800503d9043e0828ac506c103260648e18820b108c20286c282070c4c0d940e789b21402069c485143902be58e83d0802b005405740cd87a20f3c05b8dbc818717b413740ab9bc60f3a051c0a30135028613480c28137026c08682e5015603342a085ef0aca0b8c14b8bcd0aea27bc05080e71bf60d0c163817b01a62c6408e8bf314c231040188b9d15d60c9c20181031a2229b2081c1f7018e35d433740d38a3204bc2e040cd8156026c08680cd052e15b40d7857513de02841c38a95021e2c6462083270b1e2124552803f057d0336055809b021a0e1466680cd0ad617b417181030956312c58c8c4106ee2f3408d82e501a62a943268c5d054a33dc08241038bda1824306834b08fe040c08087270e5a2e641638114825f0c240978ceb05e904561c185831a860e22081cde3022e210c73440ab8136133c2f684c9021a040c08a803f020236ac5cc80b5058e02aa08ac103099e17b404d8cd7007e378c4554103821a026c267810301a5043e1848b9305e9040e2ea86031c8d034e2f682e305f2089c1c48d6f192e3582066c5c507a21da406080ab86aa0e2204dc09b0be6083c10682070ada0434055859104c606ba055c09b0be6133c24e821314da08345ce8035041e304406682070ada16a410181ff021e05ec0558b190e260f3c552806d0c6218dc31e86871b5e369c5758bf514c2070c0768a95020502ae53680cd02220d646768af302062a0c11e80ab17e9026e04d810d01a6084c2b584cf052e0a9c6088591047e15d42d48207040607fc53680cd035e1c2c1c38469152a0d5461a826b052a1a146a3811516323104552803700d904560ff8469152a2c8c080872d04b60b9c2be40d38426026c2b5810d052e133c2ba820703fe04540d78135075a034a09ac4cf08c224b4541821f09d5045614b84cf070e06bc1ac82f916322e745528907121d026e04d8115041e08346958dbe822b0434107820d1bca06ba04dc09b021a081c1098115099212ac12e83ad18aa0e3c38182050e76237a04dc2070ada17b40ff810d0426083c1068115099212ac3048b9d14da304430680cd006a06bc0bd83a70e262c64552880f00da2d645dd862f0386026c0c38db106420bcc5b98169167504560ff8115195604440874115840e15b40ff81150ed2043c2948300822b04340a6810f040607fc11e82070ada17b404b817103d2096c1c883150c1a18242488135091e04520b8c20303fe08f410380970ada17b4106820f042613ec088810107860c543068609154e0f1c4048a6f18262fdc0d18b9e829b043c103856d03fe0d6430181e4826b0f4c467898100b620aa087c1af021b011c0868305008e175c08780a1026a053473d41358ad20c1426782970ace04d42ba851d062d043e10380470ad20c140b884cd092e046c0d08567021e1e0c18281a1040e15a42ba8d870a3a162418a4171829a081c3c1414d808e079c2b48305099e0a5c1fa8567026b0c9462a410f82e20a8c0f08de4818700341de40a18b920d92023cccd060a02841b380c30bde0b8c1038047044e0be40ef81a10db21d6c16581168187011c08783050ada0a740508349069a011c30e83670352043c061856c81430c1409a810f01420ac42b640a1808e18746a94047821e0c142678297014205ec0e4834f0ada15042f7820705c60c145e68349069a0d6c1728367182209a40fc8d490d0a011c37b8c030299011e5e68c1104d229b411380cd052608fc602804717150d3e18282b10c3627bc392861b06920d3a0e4c30503921d72050c753021e0a5c26783050142133c14b8ccf107a0f443df810281430c144f785ef040e18ac17181c907762fd465285230b1a356405085d1065e15ec40e855109da040a1ddc305040e2f341ad82e5198e35243428d93035a03546088d3715d507261828134821f043c0d0830504a2046a087c61719ce13240e4810f0792274c0ce807519ce1324182858d07761f0a1e4c10f03922fa418283c906ce0c143a98226821f072467384c90bda159430b85d505da084c106820f1bde274c1828ce70bda0b8c183835b19e21634652841d19ce1324183810e883b13ec6ff83c71012304c15d841c83930c140e4441d98262fdc3248b9e85cf38d40974287850e0b9a1c7c3ad12ca250c47f84b1124906962ca85d7079905c60f0810d0b2a158436e88a9071e02640ff84690c4a05c428e81a5005d0e1e3138b0f079e) (q (ReplayFast.packedGroup 6 0x94c12b808a822b122c1a286a081eb03c409e806d035903c60c4800681172ef46818bb88083001c0208b831aa2196c6954041800e01b44e6813d1a56062420b8cb2800f1b640208bc5027a01b407a808b0db203c45908055158e032c09e806d139a04545e1818f03563814722817b0a1a14445af8611179e0384003418f827a01045e2847d031e0684062418f81160dc436c8b21139a01b409e8041178a03c40218a3d022a2f0c0c88055158e032c0d6817b030a18445af80e1031e2f3c003c427000e0bf45e485771771063e065807700da08645e3842505fa2ee413d80111bbe2f445e482791a662ffa08ac27d06ce0d5a07ac2ff008628f2078c2f501e20bfc079cccd147903c609e806d06ce38144e6827d0a2237b430840d788060eb2045c041178a04f40368043147a072c0208bc5044e14f4002813d154d010656380cb027a01b4205804107aa0f8c5e38a3d043a36ac1118b8100322ef4123808f05b6190c5e8868704da36d2020cac7081600ec02080d7011603c40428bc906f20e74002846b0046004c09e811c81e328f4205803b027a03246d486c70c62140c31e82eb02f6364a045c041147a2b1c34b808a81af010451e8bbd158e0a94205863f0d521ac43288ca304862f445dc857b1b6e2f2205eccc9079d010656380d7003201045c0840b0076032c09e8223177a023c31f86450d2a1ad46518bd105b62f1c21280bd1c7e11445e6846b0a06132206bc13d00da36aa064c429084e2f4413f8bce818b001408d408b8c723512036c06d01e62f3c6728b5f031e032404581bf016a02dc3478ac700ee036451e803301ba2ef45e580f3179e109c12d8d45062218c4135826d04ce18f45e18bd117720cb411e857b047e38a45e4408b816a02dc3478ac700ee036451e803301ba2ef45e580f3179e109c12d8b811a8a0c44123863104da099c31e8bd1177238a42bd8bc880db03cc06485d109a6139c14e80c900da05ec07a817506662ee403d832f178609c40798bcf032a09745e580f3179e109c12d80331b7101b65e580f3179e032412d80c501aa2b1c03b80d901ba28f45de8053006601b42828bcd01ae03c459081c71a7e2d7c08a81b501162f0c1f6863a838f0a9433141b58192061419740f181e22eba06bc0f3179e03240c78193032a2d7c5908bc305de2e22036c0d901aa2b1c0798bcf01ae02b40368293178e06d45e440d7818a2f2c12d80f3179e109c06a8ac701b228f406e8bbd0456071c5e280c909ea07cc590875f178609ac06b422b854a1af20f9c0f3179e02dc2438262838f102c55982ea81e703242e785cb139a036451e81f3178a071c09e80f305fe143423e84c8838f07cc5e280b1016e02d46ca8bbd0d1e2b1c06c8a3d0192172c2e8825b17962734035862f1a9608ac2038bc906fe03ac026802f150a071c5c08ba1177108ae12d806b0c6218f401980c90b96174406280b501622734629808f011a08fc1218b8102f62ee40df804f038208f449a83a50582047a0f9c0b1016e02d46ca8bbd0d1e2b1c06c8a3d0192172c2e8825b179603144e6840b03e6314c11f8247170203ac0258a8503820dd4296839e83e702d405b868f158e036451e80b11b2a2ef406485cf0b9617444e6813d01e60bfc2868cd301d608ac11f824704862e045dc81bf150a30740f9823c84572f2c205826e822b03242e785cb0ba202d44e6823f048638bc5dc40d7947a00cc03b825b018a21ea064c29d01b228f406b81cb022a2f1406480b1016e02d46ca8bbd01b228f406b8bcd04b62f2c0358c530c5e18e412186a50d6a2ee42298bd10af6381c5e44115819202c405b80b51b2a2ef406c8a3d04b608ac08a8c52845b108c5e440c9816202dc05a8d95177a036451e825b179603245e8842904da16ac115806b0c5e1aec2cd422b81b228f406b81cb827a35bc17f40c9880603245e584071792102c5e2837f03862d7c05880b7016a36545de80d9147a15ec2b88bb904ce090c115822d1a96072a115c9cd06420c8c5e18cd919ed035e06480b71ad5032605b89cd01ae03245e38dcb07a2246c66440c9816a02dc5e58bcf0d1e2b1c06c8a3d006603745de825b04562f24151844d01922f4413687371796102c5e28bbd022b08fc123824317022ee40278114854708ac5e480b5016e2f2c3478ac701b228f406e8bbd084e0a8c1218bb90af62f4413685ab0d460c7c35942a3816a02dc3478ac701b228f4137c25b05a21942115cbcb016a02dc3478ac701b228f4213837b1796101c12d83ef054a1aa206bcbcf01ae2f1c06a8ac701b206d41498bc8836b036451e803304de2f2c213825b0d8e032606e8bbd01b228f403b80591796109c12d80c5081615ec5e28bb904ce032433d8d3b1ae2351c6b486df00d6063c590813d1a2a2d7a064c24304ce01641158ba1036a2e0400182a50192063c0c98b5f01de2c82137cbd104de0ac214ac4d30dd909be03b80591796109c12d80c504da115c35886ad1a8e1afc32b80d903262d7c51e8b2100d604f468a41158a7a04520fcca3d057a2e0206bcbcf05460a545e4826f158e035c5de826d04ce07e45e8426f979e0a8c12e829517920ac412d826f0d620a966a38d44852b2f2c21382950d5e1a9c31e82a5056303745de42a5979609ac1338bc31772035456382a51c4e2f12152c36105d6134c26a817b1c82) (ReplayFast.packedGroup 6 0x39b400a409b8be60c2c2b4809a81e30c2c00280a2812b073404a40ed870206f2075c59703c503265f583f4818f168c6e740bd806a33f2038c52300e102b648880a58ad20292054c1a31231029648c85610299007600e87f081171cec23a8395120501b628f853e80d71694654405f89c603da02cc3c30509010604c825e807704f42554011818e1daa003c0591796004451e800700d62f1c0208bc5139a0474214822f17a1004600380a9008203b423f8104800f01045e280a9179a001c1f08bca800f01045e280a90076022c03689cd000e2f3c2878bcb014a017c51e80c9023a2b1c214878509b62f4472a82590022369419481d680bf00fc0aa8005022d001e02f8b5f01522f3401d808b0a06001c24188c90cba332c3488635097611ac0788041178a001c1548bca80bf01045e280a90076017c5e78ce5043e2c8c0468155147a2f2c213811c80bf0104054803b00be111c0908721179211fc269808d00822f14045850302aa2f2c0878a3c811b046c08c804b17bd01ae05480f480832f2c05e8bc701522f3401d800700da0f6c020808d0d62351c0758bc9015a2b1c03580f181e628f2056c41509b5023605e8bc701522f341ed808b0a06001c0568a3d011a2b1c03586350d260a2407884bc815b02f40564105807603ce0aa80c481d702a45e683db0d3a03c41e24041815200ec036804106fe07745e4868d158e101c06480ad147901062358bc701522f341ed80ad147a033c07580cf01522f341ed84250116140c0468451158e100c02040ad978e02a45e683db015a240a05ec04d01522f34036837d017a28f46d58145164204145e580f3120502f65e580bd158e0df4064840719862f22064c00701522f341f3806b0c721ad4063808b0a061144214842317a22f24042824901922ef205ec0a9179a001c5e58ccd147a033c1f382df011b00ec5e5806d09b602a45e6808b0a06033c1f3808c815304ac05e80a9178a013423e837d148630642c98c7a81532f2c095806d1be228f408e8423015102f6036803b09b61e1409580bd08fa1c7205ec06d0076136c3c2812b0e3a00ec09580bd022904ae036808b1be228f42818bc717961ee421280cf023a2f1423e812b08061144075c0eb0d6104ae08e8bc5019e00ec0458503000e01b43468c19158e0dfc0358bc90c72101c6dd411d8076022c2818007014a0aa46bf86c2807700ec08e408d880610541168450807700ec0bd808b030a06845af8059147a031c0298077179604ac0468425084602a45e3412b979628f406380070c7618bc5ff806b17922e0c3dc408d8316001c6908db10d7e32f40b4826506820b941908351178500ee01d8bc5011601b40cd80428077022c01d80c7147a00fc0cd8dac807701b401d8bcd1be205ec0038a3d04aa2f2a01dc059025612142418bc7179e061421e803b02f62d7c0c580e10286100c046863b1b6206ec0b5414396be022c0d0803b02f6001c0a1808d0c7e18ec6948db1197a05a40cd835f0f55050e20480a8825700ec0bd800702561a7c3208143011a2f1c2018409179232d4269818516be062c323412b800e332c095818516bd050e3868bca823b062456340eb947a001c5b040a580da100c20584db158d022e04580eb011602943838bcc814b2f340528bc5023a2f2c1f08903028602b45e385650c4d050e27d84d3000e28f4154862f0d4a0d843ca8bc8823b2f3c5e680a5178a333436c8a3d16420f942418902814b04740458bcd095602945e38bcb07b6240c24281431641047604580eb82b21322052c04d0116273452180a5022a2bcc28d8b2d0bd61c1c6ae40bd81da03ac1be89cd017904560028d7a814b022c026837d075e290c24680a501160134521853706fa27345968555079d0296045804d14860df40ed83af023a056466681d91b822e045e6837d080628f401a856103f62c3c5e78bcb085a14140f3408b800e11ac5e5808b179a04545e3818f164203cc6668a3d014a0df40ca87b5020e1fac08284bb0d6e1a4c6908635025601ac0be4105890604120cac115178e02941be8bcb01162f34282810583f62f3a052cccd147a2f2c0458bcd022a2f1c5e28b23014a001c15486390d6a041405440f387ce03ca0c7c08b179a2f2c036818f07ce18b451e418f81162f345e58115178e06545e78505000e1ed40838b83031d065610c8b2319a1063e5e48bcf055a24143748cdc822b022c07acbcd17960f6c0788902815b121405681451641010602080f1890a016636c8b208083001c03586350d2618bc690804109762f242828bcf0db2070c02c8b20815b12146b78b20814b14146688bce81170294201808a814b2f2c23e8bc5014a11ac00380f102b602b2078cbcb08fa2f14052846b000e01b403a80ad947a00dc15486310cd638fc1ce8bc706f202a65c18bc8814b01b41f18df11479022e23e8bc5179611ac003806d01162f1c6f88b83147a2f241f18037055210141bc80a4811711f45e28bcb07aa056404540a58e6a18c2045c00700da1ebc267820508162b1c0228701014901061ef804080b304ac5af40418d3201aa003cbcb000e354409e806d01e203d40d58059015202b430e835b139a001c08a8041178e08fc659825904ae2ef469781f880b3001c6a889cd00da04f400380f101ea045451e80cf0c3a0d6c0208bc7084a016412c8cb31702)))) (q (q (ReplayFast.packedGroup 6 0x52207ac05d01e9027602e809c8397017414541c780ba37ba071c05d01c5070e02e8bf8838301741b441bf80ba0e4a0dec05d1a4906de02e8d30836b017460a41ad80ba2b6a0d2c05d1659068e02e8a5a832b01741e6418f80ba2ea20c5c05d0825061e02e8258828f01740a3418180ba18420bec05d0ba5059e0b380a482ef0f1c0524093812619e20b7c4b50149058e1cb80a482b3112c05241538732029207ec58901f9045602e8cae80ef14ac014823b028237540bb405d822a27b4052805d07b60f844f4807713cd017602e822502b20174112816113dd0456112805c821b0f8405240ad87b60292037c187023d0176056805d014a01bc1ef83e713ed01be02e80a500de0434305860f0b6a26c41ed83e1135a37044d5405d82c60174056c06f021a182c3078dcb0b69017602e89f90bb21754263850d0159017605280ad07ba27f428685d9014a0f7402e89fc815b0454037810d0c16183c2da85d50bb202946e5816f015a054c6c4416f822a058e2ea85d9136626a40a9c1630999045630584910a26358a037c0a500de05bc2eb85d50bb205f44d889a5022a26ac1d6840302a6268c2b681b70a823604748866f133e1a9c4668d5f135a26bc212837b07dd054e0be8d7c822b05f46be817d13620f544d685d70baa15b42a889b7085215041f089b300de03440b789a5021a176411389a302a604544d08193136a1434660417d80de05bc08685d70baa17642ed8d79030227542b6854113da086c4e48d831d2234644de862f1aee04f40be418180de05bc2eb85d907c60f740c089cf13a20eb44668cbf1b82100c4dc89c113ae09b42d58d2283030f741f181810436279c2ec8cbf13d1060603783e30bae17542ec856d0302062c4e2837d187106062a083dd07ce0f8c0868d790baa17646c18d190c5e35dc09e8181099a27d20c0c13d0baa176403b84cd13f101de2ec85d7075a183c0c0406f82de04342eb85d50bb2278c4d389cb1af201bc3178d19014a0f8c1ee89dd13be32fc6e0856d1386279468e406f821a175c2ec85db1b5227740c784451a8a01bc4e189bb027a276c03b87130236027c1da418f821a36a44ee85d70bb2183c1ee83ad13be06064668c7a82fb062408d416f82de05f42ab82110301062e4e389c8830302b4052417d842226a20a9c5d50bb2054c266416f8bae39420b5c3d901490436086816b0c1e2e0c0b78c7b119a10620b7c5d70bb20eb411089e7014a08841f189ec82d708844f48221014a0f744f641598baa309a086c221044626a2056c9ed07ba27a2054c005021902960ac891302d602a446080ad02de0b1c14680a5191e24420b7c0051096335445640ad9106001455b884a815302a430b80ad0baa18420b5c0a5122205ac002884a815b001442580ad0b1a0494407416b8f12203a0acc5650151024e0498099067e0b1c7378aaf1bb205bc1e1414d97060edc29185c482870c2c05140838106021432c4141859a38ca07bc0f716ad01e6377807904822b5a09bc30d026101b61d2806c817b118c33f401f803e02f2095c01f19f9047600f8ab0822b007c3ac40f1803e192a03ec4bf020901ee484807d01e225fc03d8895184a25dc08e897d022a1b9a08ec0f10ad625fa03dc07b12fe03c608a85fa80f703c44a5807b0ad225e2078c77f023a12fc095856901e104ae25f89770fb204ac4b1411d800a258c3ec877f023a25dc04d812b893e225208ec56515f2258c4bd83bf0fb2045444a81270239045608a87d90946258a08ac11500fa225208ac20112fe30944bb849b12c501f60028ab710b901ee03d800510b901ee48483990d9901e637786e3048a2e3203bcdf505c21cca023c005008d01965a385631335007e00f85f70bc21de200fc1810dea1e6c0958065003e1d1438c807700f615ac1258798803f007c0a0807c803f04dc03c807700f6007c11b8ab4803f045409b801f06620db456c81431c09007e00f816f022a107c0268dc2828b162c20d414380ee01ec1868ace828307dc08ac701028101f63be807900fa01ec26e832b0e7902fe0388dd680d7024c04c809f03da05bc11b80bf00d60454038839a826f04dc309809f02831e343b086cb0f3104de2ea8e4680cb00140f8806482571e6c00281f10dfd047625f811c8243020c04280b90176276208ac02d0b1a14ac11a81148233186c64441158afe383c2c14109888e0422082c31b0ad6001408a8ce7107e045409087a50ad2041408a861710b6212c08c86090b8e17241508863034e2184227849b0d82214c1818a0709f6326a090c115020a0a84673885b109604f409383bf0946047609b813916a104660028869022b2adc08a40f381e6349a08bcc8b193a15145f241158ad2339c08a8391020a123c44f41158c2e18242e48ce7156e224c08a889f11061bec08b4115956e185c6738893020a18242e482a111060efc08a8495022f11fc44841158f3e312a01cc3cf07a200b401c4105820a0a842b5897113122664489810f89361b9a082c10505a6185c30485c90342043c0d3811515ba06940fe41158c2e18242e4810f08fe04141508ce70ad22bcc666811712d6226c3f081151221045e09288270ffa1e8c4058115824e150c0a0410f854225c44ac873b034e1f92082c00505422192046c0e9043e061404640f7964a15145a740f5809e0702079c0290046) (q (ReplayFast.packedGroup 6 0x314267829704ba03ec645405d8ace098c1308517013a04641244019813a14a400c805d017a029c2be80b503461f4a05ac59f0ad9029e04e80190a52017405e801c80bb1e7c1e88289003b161c2b64019804e001400c80a90be201740108de280330dfc00c827b1b8a15b200cc37f013a118c0838319016a0fdc14981a904962c3c00c8261014e007205ace3b018900766268aed055a007204ec0b5050a027411982bd04621d5c28540bf8eae02e60a9846c816b027412180a50167010412640a580b6086204ec09d0481027e150858b05b60a942e68132813b08c404e8005013e2c1c12a409f8d9a0276118856702a6098a048c2ad014901de23c818504de07ca038c1db059604ba02fc26f009f04bc1688c4d16da135462340038a7a000c02780050c1a165c54881d08007083409b804f00e2017c29e820d026e0b2400185ed0ba20b5c07a405f8a7a17b40ee817c80b339dc4b84045808a29941688c3a808b0b4c1658a668083011402c80411862167c25b815f053e024433c4045808a19e46f48215008a19e411b82710ede37a42c6812100be03740bc820b1905017e0228de904e20b1c557804101de077c02f404584e20104022405f858e2abc11b876f0b1a04841e180bf1ba2017c0c74045858e2abc11b876f0b1a048407480b3008a00bc1e180771ba217bc05a4091846e0cd416783390f02024469e8293126901ee59c8c55027e01b66668a6a80d72a5c26a8a9c80cb019450482b715f9019605682cd141900fe01f8b7b056e289a01fc0ad007d013661f8a6b02d63122010c09f0b12008201fc2cd14550086035819500420194118803f02ca0132035c06b00f6090c02d824080d7159c04f4065813e01940e6806d00d637f429f83ab1c920084080809c80cb001405c8195007e0594010824b05b2218403282548173027c2b3807b0402090c120816d02460b1c05c409f800a027a05cc29102e1027e173807a813b00bc11d85810b0610ec2004095851a144a03dc041043101361258c00804305cc010403f80f601ac0c0803f0e960d6c04a8141004205ec190836b0332051c1b78337055e173c2be85a3088208241258b3d182630dc5ba8bfb01c209ac6b6403f87f610dc1b581990556013401f8111039501ee04a838d00d7074c09040218042021405880b90176006c177819509f900860c0802100d601ec2e8833706760a0c514407b8a1e01ea035c195035a0104146807b0ba20cdc19e821904820d74121402183020254035829d05de0a942208020812b08e419d83390b9e3632035c38d0c3e0e340358197012a050404e802f09fe07e204ec04d007e103c0e5409585160a4c152406b981a05cc0fb82a502820444149872680cb059422f8172808301040d0824316ee1b6c02082c104020ad403281a101c61d0c2c6801b00d637a2032c041034238c2020c04104fa016436d8c31056a167c2d0809504fd010604e823f0466095c12082f1046e01942c685ad0f22166414780411cbd027611b858d013e070c04e836d0c3e07040c142f184821134119426f84de3142177c173054d027608a861300b2027216bc59708350a2605b80bb07d50a160d380c5850a031416b817f05110b5e14280c504790a16062828484e300141448200849b0014138423d99aa08f207cc0f905ad08a6114824c818b068403e80c485d7054c66d42e784c60b86092820084df315c26a8b70849708cc2788234849300141378249024a092a16fc16308210b760fb81f285b70a8415340a587d2029216ac3b901490b4e1ea80a485a30f7405242cd87be0292165c3e301490afe1f280a4857b113c05242b987ae029215bc3e701490ac625180a4855b0efc05242a98936029203dc4e700f50a9e274807a854b13ac03d42a389da01ea150c3f900f50a761fe807a85270ffc03d428d89ee01ea0b9c17300f50a2e233807a81fb364407e41dd8702077205ec3a5017904de2f68136830712dc0c142298a5a08a2144cab702450a16002820084fb016463e4051814a22cc06f88b100a21ea2116c6c1014903e615c82b70459024e22480a480cb0b3c16e4059854e164413d806501c601641aa8d4300822caa02cc0e304f601945c98355160602e459580f900b10196071827b00ca09f40d8406581260a0c6858567039a0194131427f85aa0802049c0e304f6024c0d9827d81aa19e2049ca0104f6065c049824e84f7186c2c8818084e308f466a820084df17e405242678d3601ea131c289132d0076144801c84c30a244cd40fb851203ea12fc28910cd0976144832484b70a243c5425985121dda12bc2890f390956144885884970a2440c424985122142122c2891061090e14488dc84830a244ce423f851224f211ec289117908d6144897484670a244c742318512257a117c289117508b6144886e84570a243fc4225851220a2032c28900c9043e08780a4843f1b9c0524219851220ea100c28910d507ee1988d4283f32fb403d41f788c201ea0dfc2c702f902d60be8dd91bae0e2c6eb8237037d020e2918083016a08c417841cb8996075a0c7c18f0395078e1308233083e0e840f141f389ca01ea0f8c45500f507b61ca80a483cf125405241e387521c9a0eec47b1871076e6218c3d09aa2daa0eccafd183e091c5d841d78ef602920a4c3ad009e00542cb83a281432adc050405d80ba) (ReplayFast.packedGroup 6 0x3c67540bb898a006203fc605003101ee30a801880ef180400c40738bfa0062036c5ed0031015e007835480a7003c1a9404d801e06aa024c6070031010e3048018807b180c00c40398986006201bc4bf003100d618e8018805f003c0d9400d98522ed45f28b5509ae00340c48b088057003c1a9824f01cd004600c8005008600ac2618011007a00bc2b5807b009a180c2b481c91b3e34140c38002805f004470d80190092303c01a802f000e09a400880430056130c03b8565197e0f443138c3f0842315c01b812b0056010c0c98038807b004410e8019009200f400880430056130c00286030aca15a41e881770392367c08a8d048093085c008403d801e1084607803d049e30ca01ec035005e001c13480570056010c03b803d01e2002401c403d8056010c0c88039829e2ce201ac02b0086058415d402f841a004600c856b0032003c01781ef00f6089c2b2801107a202ec06080b70071004600c800f005e07bc03d802b173629ac01a822700861314261817701ba00440d84039856616340a6402f800e084c00c8b9b008600ac261807714d6014c2ff820f0aca15a460782bb1aaa18bc31886a50c7a00e46248177002a0eb46cf8403011e2ba403f8049150200bc628837508560fba01ccc07170600e40e38c5918a2080c0e282ed04da10bc59c8191186500ae00c856518aa01b401580c914d500ae007806d0426001c10e8b9b007a0b941e883cf049e00ac09d830e807b0064036856b019a01cc62c8277077a088c607803d001a2ba2039c43f0b4d00f603f804300e62c3c1e785c501ca05342c282530079033606083d080db312462a82cd00d901ee0aa8043803201ec62a8083019a312416682b914d630fc37b804304462ba42b58213043a0c4c60780071736019c62c40cd8106038c0668a6a81c7020c03d8c5501930afc5798c3e802300645898a6b02f601dc3018569075a100c063801115d1031e20b818080f70064002808d187e01ec03b85690aca189c5878c57018e12fc14040c7845202862c5841880f7001403b87a5011a05dc37b821d04462ba41098b9b181e02840034077800a04f406386d900f601dc5c1804d011b06e455380190bfe14dc0d2407780321b6403d813d00ee12fc286808d04de0a9a03bc00f0db201ec09e84c9035e222423c8077030a0f0415240c781b204f403a4099857a24ea02dc0190ad60014430801d130a16fc064805b072200744c2898d10c2038c06380ff0e5e20cc0e680e9013216bc1478dbe81d3016c1c8801d130a218406480e3018e1cbc41989bf1a4e0ec456a838301d2375c45a40e981c6032400e8107001e00643ef896911a61e3c17481431131031e1c8878f0a6a07340e7883303c6335445a405b801e263446980c700b620ca063c019131a00744c280c901c6041c063841f01fe24ac0b187c881c700744a7898502a600642b2848f1311032643080c9017e1b3c0f389688193218406480e1801e06ba068caf316b5032600c8565131215a400c8969055a17943c784c3130a123c28b878907221524419847f0b32118c4368e0c818f031c3eb82a90fbd031e158816f12d102be0078019097e02bc70581ab02122c7406c81bb03ae07dc15285690ee503161b98018817f251c05a894f017b0064087856b12b902d605a8019000a215c448856912aa15944ac874d104a02f41168922817b006430a8114816b006400280b5184a046a05ac019129e15ac4a3810f12b902ce1858018801f006400782850166253c0828491043e003c023895d0167006408282850922007405a8cdb02a602cc4c240b5850a25a405f896e816700745a9896e81572e5451882cb1735029e0a9848e801f0064082847d001d01f60498159105d00762b48018801f006408284c3001e007403e8752801f00642b281050c0e007400784c3015605da035c06b145501c61e88176803b006408284c3033a01d400c8105014e181c2b280a9003a05dc5c1818500e201da054c62702ed007600c807d0039029e00c847d020902961e78176813b05cc19b408994c630d416682bf185e2bcc61640838aca006202ecc8d19360b3454e40478ad60062020cd17003300140208019008e159c05980a680830804020823c803300641214047814a0902010c26b01a204d200cc285003100760fb8185033a07c41528ce91bbd00660238019000a03e410040198082007400c809d004208cc11a824105520af4063850704960172010c0b504c6008400e823f04320bc4115808905bd011e0bf80470b1a006400e856104c60014041886904be35341174083800a00642b08263060a020c05480c504aa02f443040c5818a02f40928224818b22d45c78244817b027415e80bd09de092c58d81f0817b0aa42834083813a096436a825b14960af462b4047803a011c12e8019013a020c05e82dd0d0613fa05ec09d00320c1404185ef010a02a41038131017a1e540f840bd833205d2041c305010502d62b080188107092c0d48c56808f00642b08b87008e027400c8b87040e0c1405385ef0262031c041810b01d60752053c26304320014170401d8ac6006600c85890039006604e89ff0031017627f805c8033027400c8285014e133c064856c814f006404e80fd0ad9017615082dc803300641e7805d014e069c02e825d00320f3c053831904c208d41568c48814f))) (q (ReplayFast.packedGroup 6 0x4f4036817716660f446e581c70c4e108462282c71886044c0c98c95185a083413c801f01550086001814f0025003e0018013007200840d48ce90c4e009421c802314ce02a4534801d075a100c39f86ab0c8a053c0018017003a00e41d68403007a01b400780c7041a083c5028a31011e294a011c0210026000c00b806d02a2008c01480c88047000c00981510046005a012cd6b000500860018013004a009c537814f0006301c00b8a67086200740238039027a0b945098193090e04b44b886551a520b5435380211b1629a40bb80d707dd008600b804714c63254101820f0b4e294c008843b004229a2013c01700da011c009800302a2084c64185c305ea06fc0898660804b009410e8025002604f45378a71042e294c0178a13004e00b40608070805f053c00140258006004c012820f029e005c0368c830b860bd40df8d12804b000c009802502b629c2012c0030026005c0128a6f044e294c101814f004f005c0368013027a284c016817707a2071c2e2809705120b1c2c68026805b064c02a826d086a005c1728af314ce121c0968d29057603c2015c01700da320c2e182f5037e06da014c2c704260bea013c01700da04440da40258026058400140238426325200cc07d0031004e008802b0a5a005c036800505c6009405180290102004c0118027010a0184379804e8057007400b80050f2e028a014c0030992005c00281f10102028a012c017000a292c05140178006005c0a78139002d006e02f82a2802f007400d8083002e00ac0168025008e016c01488a4805b005c023805b0006124410f89728057000c015896f09221f5c01c80b9128d00ae00b805b000600ac01c804700521f9a015c01700b602f400b8b5300b500a615e8010804b04f41568127166a03941e8401b8036020c001849113261f9401c895905d625c200dc083002e22844b8849f00b5006640982bd102d005e0028003017602346668083000600dc05d80050e260292004c10b0375001e6748b168007020c00180c1000e0334061860d0032005c00d8011004a002415b83a71895005e00180c1000e030c00c8017003a0eb400dc0110036043415b8a64803731041658a6c803301b410980eb001d001e0038003002200641f9801a8033005c00c8007005200740b38932805307b4049894e80370e4405040078032005c00380d500b61d5c4a3400995e6299a003cc410006042c61a80c10106007400b8d9f0412001c13a80150032039409e8af30276312c59d8cb101be064400483210d160d1a00cc017003a0014014801900362c64620401b802e12ba00cc029002e12bc0018017005201ec02185cb0216007461a801b003100a6002801d002e00a46668083033602640eb4029802a2c640cd8d7a802f000c00b80c30051009605682d114d9005e00b80030106042c666808901be00a40628025160100a6072810702010096001810b003a03142e5801b01e6041c01280e2803702dc07f8336802f005c00882b7010603446668a66802f020c0688c4a8007000c041801102aa005c53682cb05a231040f58c4a802f043415b80ad14ca07ac533400f85f60bd416380568007020c1e88003001e007400280e91632075a007c00301060f4400e800500f6030c02185cb002e144c0dd802b013a2c64007401781060f4400180c3005a03ec104801d000a013434780dd01b2089c0eb81491a69000e041801d000a005c07080fb0186013400180dd01b201041048299044d005e00e801700f603f4062819f0376172423f80ff054a062c3b94017800a005c077809a802f005c08c84ff0242020c1e8801d0052000c06e80d90412089c0eb801b009611ec0f980b106b2349c56a4029823213fc0908cff03e201d400dc05300ba00a4082401781060f4400e8005013e006c05780a309fe005c073802e802f099c00d801706b2061419b85d108fe0a54666805e815f03f406180c50376172c0b980e2813f020c023800501c203f405781090376027a04cc005023e0f3a04ac03f059a1354642402d813200b2029c09500a60adc0568a74812b29e463582cd18e5014e53d82d118d900b60eb821d003a084c0fa8053001d009603d8d3d0129005e0168025002e0aaa06ac1e70552253a007c00f01aa31b463982d318c9035606a8c6b0572318a06ac10d015a318204cc01d1b3d01ce04c805a80bb01740398a93015a2a82039c2b705a23242014c4f100b5000e06c802d016e0f2c0eb8017010600741d8804701ba0354189811b0c1a01fc039802903fe0b8c00182268053036406e802913e20b12014c029002e160208dc02d023602dc1e580d903ae005c00e81e50761046e06c80b7005a00746cf83cb03ad03e602381d7002200d407c8103800a2aec041811b062611040dd80ff054903e600880350106040a07acbb5059a2ec2028cc29059a307a00cc0f502a603e2001c0030031003e007805081bf003c06f4113801e044a097c00f03f5048e0f480188243003c604409b8136006208dce09003104660078b928207003c0814111801e0a1a087c2510031030e06180188217003c1274105801e22ca080c00f1ce903fe0078e4481fb382c00c40fb801e37da07cc00f0f5103d600788b081df003c4f540eb801e052a074c00f1a1d006e007801a81cf003c57a40e5801e2222071c00f1499033636880188193) (q (ReplayFast.packedGroup 5 0x22c49740178002011c00985b3000e11d44ae40158026011c00a4013800e0034004800b00260004005801d0d9e2552009c001001e029c009821f129d004e00080130e9a2242003c00b000e2514053801d00221f8a00ac0110fcd001e000801d12aa1e24000801d12aa00340048011002600ec70b80071bca0d8a009c001016a20946f28167091d002e0008011003a1e944318857128a0bda003c0bf0003002c04180d1199a0004003400380fe000a006c21b0005002e024800280030004001807f0a720602000c00300fe00040f0800300fe00040638144801308840014001800600241108000801308440014001808e000c666807f08f6055c00281fd0ee634ac0c0821b00ee0614152817b0ee21b6406681bd0642004c00580fd001206ec0298421001a005c00082d1056e048c6498bb3190e09ac69c87ce8003032c029859d0c9e005400c803f015a063400086c91519006650f8a5f1546064408e401780ca0b0a00ac015015a28d41238a58802b297c1238a3a801b00340ec801514ba291451c8a9f00ce283200ac1d900a203d4166824716110036041817b002a25c400b800d00ca0ac414d40179536034c5474015822e03dc032803f02d2347c320801514ba36bc51c4015827e0a6a005c2a500e6020c005805d00d6016404a81168027000c3b98d2b199a055c07c81031bd215cc10280870031004601a8002801f02cc001400b81ca0f02003c0030092075a001c017000e043c00180bb000a020c00e800f0022004c1d68713079e005400d81531876002c06d88148017000c00b801d021e0eb40418491000a002c0928045109a0244427401b802a00740098932802b000c007849103da11d2009c00700f6070a007c017000e043c0028857001e00460208006801f005c003810f003a020c4aa88250f122562005c00301761bdc111821d042601e46b7802a800f020c00b82e50006004c09e8039008e003c00e802100220b44067802315e60eb459a8403002a313c0038c4d0036109c0c98069025618bc1328d210d4a169c094843b00160fbc62340158006004c007801d0072008401180151b3e2bcc00882d1000a007c0d48025006200cc1d980ed15aa2b9403782a4804b004c007801700060074010802315e6007c0d48011085200e41d6840305a22cd4067813d05ca01a4329862f16da1a940ae83f1188d007e0088429002e000c1688b35019e00e409e82e5189a064c00f801b0ca604ac5b68273025e2fc200dc0151b3e00441688063000600140188033076603b456a8ae500de006a00fc0110852033c168813d002e3254617820d04f2007c5cb40238022033c165801700c6) (ReplayFast.packedGroup 2 0xa0074041800700060002003c0110006264c00387e4800300044ac4007928a02e2001c001003a003c0058003008e004c003889d111a145c0a986d70ea2221c08a87fe800f004c003800d0012011c00e800b002a26543a680b9000202fc6f28820802b000400a8013000e011c00e801712a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22785 : (runProg 6 (evenMask 217) (s22785,get4 s22785 0) p22785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h94 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5220,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z947 84),Z6719,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1919,Z7667,Z1919,Z1919⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5452 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z6856,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z7808 u104 104),Z2194,Z2194⟩,Z3545⟩,⟨⟨(R u74 Z473 74),(R (R Z5678 u100 100) u107 107),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1422 84),(R Z7022 u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z4212⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5840,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z7491 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u117 Z2769 117) u125 125),Z4651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5274,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6761,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1977,Z7714,Z1977,Z1977⟩,Z3317⟩,⟨⟨Z294,(R (R Z5502 u63 63) u127 127),Z294,Z294⟩,⟨(R u84 Z1213 84),Z6878,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2250,Z3649⟩,⟨⟨(R u74 Z492 74),Z5715,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1447,(R Z7217 u28 28),Z1447,Z1447⟩,(R u121 Z2542 121),(R Z4267 u100 100)⟩,⟨⟨(R u80 Z800 80),Z5962,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1743,Z7533,Z1743,Z1743⟩,(R u117 Z2855 117),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5340 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6811,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7744 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3376⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z6953,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2281,Z3818⟩,⟨⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R Z5754 u107 107),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140),(R (R (R (R Z569 u10 10) u16 16) u28 28) u140 140)⟩,⟨Z1564,Z7257,Z1564,Z1564⟩,Z2613,(R Z4434 u107 107)⟩,⟨⟨(R u65 Z847 65),Z6350,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1776,Z7585,Z1776,Z1776⟩,(R u57 Z2947 57),Z4849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5402 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),Z6838,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z7769,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R Z5655 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u74 Z1328 74),(R Z6992 u28 28),(R u74 Z1328 74),(R u74 Z1328 74)⟩,Z2336,Z4012⟩,⟨⟨(R u80 Z590 80),(R Z5794 u107 107),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z7326,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u116 (R u84 Z2696 84) 116),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6510,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,Z7619,Z1829,Z1829⟩,(R u57 Z3021 57),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5251 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z6724,Z969,Z969⟩,⟨Z1931,Z7677,Z1931,Z1931⟩,Z3120⟩,⟨⟨Z267,(R Z5464 u107 107),Z267,Z267⟩,⟨(R u71 Z1174 71),Z6860,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z7820,Z2208,Z2208⟩,Z3608⟩,⟨⟨(R u74 Z480 74),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u84 Z1428 84),(R Z7027 u104 104),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z4220 u107 107)⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R (R Z5846 u63 63) u127 127),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R u65 Z1701 65),Z7506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u117 Z2803 117) 126),Z4666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5283 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z6773,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z7723 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325⟩,⟨⟨(R u7 Z304 7),(R Z5509 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,Z6906,Z1222,Z1222⟩,Z2254,Z3665⟩,⟨⟨Z514,Z5736,Z514,Z514⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7227,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 (R u117 Z2550 117) 121),Z4308⟩,⟨⟨(R u80 Z804 80),(R Z5990 u28 28),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1756,Z7540,Z1756,Z1756⟩,Z2878,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5361 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6815,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2041,(R (R Z7749 u28 28) u104 104),Z2041,Z2041⟩,Z3384⟩,⟨⟨(R u7 Z337 7),(R (R Z5616 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z6965,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2290 u100 100) u107 107),Z3866⟩,⟨⟨(R u74 Z576 74),Z5763,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1580,Z7265,Z1580,Z1580⟩,(R (R Z2634 u52 52) u179 179),(R Z4476 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6382 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z7591 u28 28),Z1791,Z1791⟩,(R u121 Z2956 121),(R Z4859 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5416 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z6842 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7776,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3449⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5660 u100 100),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z6996 u28 28) u104 104),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R Z2345 u110 110) u125 125),Z4042⟩,⟨⟨Z620,(R (R (R Z5801 u63 63) u107 107) u127 127),Z620,Z620⟩,⟨Z1641,(R Z7353 u28 28),Z1641,Z1641⟩,(R u116 (R u84 Z2707 84) 116),Z4567⟩,⟨⟨Z908,(R Z6542 u28 28),Z908,Z908⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z7633 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u57 Z3034 57),(R (R Z4903 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5259 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6748,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7693 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z285,(R (R Z5472 u63 63) u127 127),Z285,Z285⟩,⟨Z1197,Z6865,Z1197,Z1197⟩,⟨Z2242,Z7827,Z2242,Z2242⟩,Z3613⟩,⟨⟨(R u74 Z484 74),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1432,Z7180,Z1432,Z1432⟩,(R u80 Z2499 80),Z4228⟩,⟨⟨(R u7 Z722 7),Z5855,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z7516,Z1712,Z1712⟩,(R u126 Z2813 126),Z4683⟩⟩,⟨⟨⟨Z35,Z5296,Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z6796 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),(R Z7735 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),(R (R Z5550 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1226 84),(R Z6912 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2258,Z3691⟩,⟨⟨Z522,Z5741,Z522,Z522⟩,⟨Z1487,Z7242,Z1487,Z1487⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4336 u107 107)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z6010 u104 104),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1761 u100 100),(R Z7547 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2908,(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z88,Z5371,Z88,Z88⟩,⟨Z1108,Z6823,Z1108,Z1108⟩,⟨Z2052,(R (R Z7754 u28 28) u104 104),Z2052,Z2052⟩,Z3390⟩,⟨⟨(R u7 Z344 7),Z5636,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,Z6973,Z1282,Z1282⟩,(R Z2294 u100 100),Z3976⟩,⟨⟨Z581,Z5776,Z581,Z581⟩,⟨(R Z1600 u79 79),Z7274,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u116 Z2645 116),(R Z4488 u100 100)⟩,⟨⟨(R Z885 u20 20),Z6422,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7596 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2963 121),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5431 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1143 7),(R Z6847 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),(R Z7782 u104 104),(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R Z5665 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z7004 u104 104),Z1381,Z1381⟩,Z2402,Z4064⟩,⟨⟨Z632,(R (R (R Z5810 u63 63) u107 107) u127 127),Z632,Z632⟩,⟨(R u80 Z1652 80),(R (R Z7357 u28 28) u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u117 Z2748 117),(R Z4594 u107 107)⟩,⟨⟨Z932,Z6578,Z932,Z932⟩,⟨(R Z1895 u53 53),(R Z7645 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R Z3069 u107 107) u127 127),(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),Z6757,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7707 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 Z3304 126)⟩,⟨⟨Z290,(R (R Z5493 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1207 u20 20),Z6873,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2246,(R Z7836 u104 104),Z2246,Z2246⟩,Z3642⟩,⟨⟨(R u74 Z488 74),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1437 84),Z7203,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z2515 57),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u80 Z796 80),(R (R Z5867 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1726,(R Z7525 u28 28),Z1726,Z1726⟩,Z2825,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5310,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R Z6801 u104 104),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R Z7740 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3359⟩,⟨⟨(R u71 Z325 71),(R (R Z5580 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z6922 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2262,Z3729⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5750,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7252 u28 28) u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u116 Z2598 116),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6050,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z7568 u28 28),Z1768,Z1768⟩,(R u57 Z2940 57),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5388 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z6832,Z1121,Z1121⟩,⟨Z2083,(R (R Z7762 u28 28) u104 104),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5645,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z6983,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3992⟩,⟨⟨(R u80 (R u74 Z585 74) 80),(R (R Z5782 u63 63) u127 127),(R u80 (R u74 Z585 74) 80),(R u80 (R u74 Z585 74) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z7308,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2651,Z4516⟩,⟨⟨(R u84 Z894 84),Z6470,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z7607 u104 104),Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5446 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6851 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2166 74),Z7795,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3519⟩,⟨⟨(R u74 Z467 74),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1390,Z7012,Z1390,Z1390⟩,(R (R Z2449 u79 79) u107 107),Z4192⟩,⟨⟨(R Z649 u79 79),(R (R Z5827 u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1666 1),Z7367,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2758 117),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z942 u20 20),Z6638,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),Z7654,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5056 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5247 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),Z6720,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,(R Z7673 u104 104),Z1924,Z1924⟩,(R u116 Z3114 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z6857,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z7809 u104 104),Z2196,Z2196⟩,Z3546⟩,⟨⟨(R u74 Z476 74),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1424,Z7023,Z1424,Z1424⟩,Z2454,Z4215⟩,⟨⟨(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),Z5841,(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z7495,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u117 Z2770 117) u125 125),Z4654⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5275,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6769 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),(R Z7718 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨Z295,Z5506,Z295,Z295⟩,⟨(R u84 Z1219 84),Z6880,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2251,Z3651⟩,⟨⟨Z493,(R (R Z5716 u63 63) u127 127),Z493,Z493⟩,⟨Z1461,Z7221,Z1461,Z1461⟩,(R u121 (R u117 Z2544 117) 121),Z4271⟩,⟨⟨(R u80 Z801 80),Z5974,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1744,(R Z7534 u104 104),Z1744,Z1744⟩,(R u117 Z2863 117),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5353 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z6812,Z1079,Z1079⟩,⟨Z2031,(R Z7745 u28 28),Z2031,Z2031⟩,Z3378⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5598,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1270 121),Z6955,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2284,Z3823⟩,⟨⟨(R u80 (R u74 Z573 74) 80),(R Z5755 u107 107),(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1574,Z7258,Z1574,Z1574⟩,Z2629,Z4447⟩,⟨⟨(R u65 Z849 65),Z6358,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,(R Z7588 u28 28),Z1777,Z1777⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4852⟩⟩,⟨⟨⟨Z141,(R (R Z5407 u63 63) u127 127),Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z6839 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z7771 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445⟩,⟨⟨(R u1 Z401 1),(R Z5656 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1336 u94 94),(R Z6993 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2339,(R Z4014 u107 107)⟩,⟨⟨(R u80 Z591 80),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1637,Z7329,Z1637,Z1637⟩,(R u116 (R u84 Z2699 84) 116),(R Z4556 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z6514 u104 104),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z7620,Z1831,Z1831⟩,(R u57 Z3022 57),(R (R Z4893 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5253 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),Z6725,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,(R Z7678 u104 104),Z1937,Z1937⟩,(R u126 Z3200 126)⟩,⟨⟨Z268,Z5466,Z268,Z268⟩,⟨(R u71 Z1175 71),Z6862,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z7823 u104 104),Z2209,Z2209⟩,Z3609⟩,⟨⟨(R u74 Z481 74),(R Z5691 u100 100),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u84 Z1429 84),Z7033,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z4223⟩,⟨⟨(R u7 Z716 7),Z5850,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z7508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u117 Z2806 117) 126),Z4668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u53 53),(R Z6774 u104 104),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),Z7729,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u7 Z305 7),(R Z5530 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R Z6907 u28 28),Z1223,Z1223⟩,Z2255,Z3670⟩,⟨⟨Z515,(R (R Z5737 u63 63) u127 127),Z515,Z515⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7228 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 (R u117 Z2551 117) 121),Z4316⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5998,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1758,(R Z7541 u104 104),Z1758,Z1758⟩,Z2888,Z4827⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6818,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2042,(R Z7750 u28 28),Z2042,Z2042⟩,Z3385⟩,⟨⟨(R u7 Z338 7),(R Z5623 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6967,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2291 u107 107),Z3868⟩,⟨⟨(R u80 Z577 80),(R (R Z5767 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1581,(R Z7267 u104 104),Z1581,Z1581⟩,(R u116 Z2640 116),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z859,Z6406,Z859,Z859⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7592 u28 28) u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2957 121),Z4861⟩⟩,⟨⟨⟨Z163,(R (R Z5417 u63 63) u127 127),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z7777 u104 104),Z2136,Z2136⟩,Z3489⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5661 u100 100),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1373,(R Z6997 u28 28),Z1373,Z1373⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z621,(R Z5802 u107 107),Z621,Z621⟩,⟨(R u80 Z1642 80),(R Z7354 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u116 (R u84 Z2710 84) 116),Z4568⟩,⟨⟨Z910,(R Z6546 u28 28),Z910,Z910⟩,⟨Z1871,Z7634,Z1871,Z1871⟩,(R u121 Z3046 121),(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5261,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1956,(R Z7694 u28 28),Z1956,Z1956⟩,(R u126 Z3301 126)⟩,⟨⟨Z287,(R (R (R Z5480 u63 63) u107 107) u127 127),Z287,Z287⟩,⟨(R Z1203 u20 20),Z6866,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2243,Z7829,Z2243,Z2243⟩,Z3633⟩,⟨⟨(R u74 Z485 74),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1433,Z7182,Z1433,Z1433⟩,(R (R Z2501 u104 104) u110 110),Z4231⟩,⟨⟨(R u7 Z723 7),(R (R Z5856 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z7518,Z1718,Z1718⟩,(R u126 Z2815 126),Z4688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5297 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z6798,Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R (R Z7736 u28 28) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,Z6918,Z1232,Z1232⟩,Z2259,Z3694⟩,⟨⟨(R Z540 u79 79),(R (R Z5742 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1490,(R Z7249 u28 28),Z1490,Z1490⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4340⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z6014,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R Z1762 u100 100),Z7548,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2913,(R (R Z4840 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5372 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z6829 u28 28),Z1112,Z1112⟩,⟨Z2053,(R Z7755 u28 28),Z2053,Z2053⟩,Z3422⟩,⟨⟨(R u71 Z361 71),(R (R Z5637 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z6976,Z1288,Z1288⟩,Z2295,Z3982⟩,⟨⟨Z582,Z5777,Z582,Z582⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z7278 u104 104),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u116 Z2646 116),(R Z4491 u100 100)⟩,⟨⟨(R Z887 u20 20),Z6426,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),Z7599,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u121 Z2964 121) u125 125),(R Z4869 u107 107)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5441,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1145 7),Z6848,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z7787 u104 104),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R Z5667 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z7009,Z1384,Z1384⟩,Z2412,Z4084⟩,⟨⟨Z635,(R (R (R Z5815 u63 63) u107 107) u127 127),Z635,Z635⟩,⟨(R Z1654 u94 94),(R Z7358 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u117 Z2749 117),(R Z4610 u107 107)⟩,⟨⟨(R Z938 u20 20),Z6602,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1900 117),(R Z7646 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3071,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5268 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6758,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7708,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3305 126)⟩,⟨⟨Z291,Z5494,Z291,Z291⟩,⟨(R u84 Z1209 84),(R Z6874 u104 104),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2247,(R Z7843 u104 104),Z2247,Z2247⟩,Z3644⟩,⟨⟨(R u74 Z489 74),(R Z5708 u107 107),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1438 84),Z7204,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2535 121),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u80 Z797 80),(R (R Z5868 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1729,(R (R Z7526 u28 28) u104 104),Z1729,Z1729⟩,(R (R Z2849 u53 53) u63 63),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5312 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),Z6802,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z7741 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3372⟩,⟨⟨(R u71 Z326 71),Z5584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z6926,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2264,Z3732⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5751 u63 63) u127 127),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7253 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u116 Z2599 116),Z4416⟩,⟨⟨(R u1 Z823 1),Z6058,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z7572,Z1770,Z1770⟩,(R u57 Z2941 57),(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),Z6833,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z7763 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428⟩,⟨⟨(R u71 Z366 71),(R (R Z5646 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z6986,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3996⟩,⟨⟨(R u74 Z587 74),Z5786,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1606,Z7309,Z1606,Z1606⟩,Z2656,(R Z4520 u107 107)⟩,⟨⟨Z899,(R Z6494 u28 28),Z899,Z899⟩,⟨Z1823,(R Z7613 u104 104),Z1823,Z1823⟩,(R u126 (R u121 Z2998 121) 126),Z4886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5447 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6852,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u74 Z2171 74),(R Z7798 u104 104),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3521⟩,⟨⟨(R u74 Z469 74),(R (R Z5672 u100 100) u107 107),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1391,Z7016,Z1391,Z1391⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z4196⟩,⟨⟨Z652,(R (R Z5831 u63 63) u127 127),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z7378 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2761 117),(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨Z943,(R Z6654 u104 104),Z943,Z943⟩,⟨(R u117 Z1909 117),Z7659,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5210 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5248 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R Z6721 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z7674,Z1925,Z1925⟩,(R u116 Z3115 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5454,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6858 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z7818 u104 104),Z2198,Z2198⟩,Z3547⟩,⟨⟨(R u74 Z478 74),(R Z5680 u100 100),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u84 Z1425 84),Z7024,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2459,Z4216⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z5842 u63 63) u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R u65 Z1698 65),(R Z7502 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u117 Z2771 117) u125 125),Z4656⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5276 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6771,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1984 7),Z7719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨Z296,(R (R Z5507 u63 63) u127 127),Z296,Z296⟩,⟨(R u84 Z1220 84),Z6903,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2252,Z3661⟩,⟨⟨Z500,(R Z5719 u107 107),Z500,Z500⟩,⟨Z1464,(R Z7222 u104 104),Z1464,Z1464⟩,(R u121 Z2547 121),Z4288⟩,⟨⟨(R u80 Z802 80),Z5978,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1746,Z7536,Z1746,Z1746⟩,(R u117 Z2864 117),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5354 u100 100) u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1082,(R Z6813 u104 104),Z1082,Z1082⟩,⟨Z2033,(R Z7747 u28 28),Z2033,Z2033⟩,Z3380⟩,⟨⟨Z334,Z5606,Z334,Z334⟩,⟨(R u121 Z1271 121),Z6959,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2287,Z3824⟩,⟨⟨(R u74 Z574 74),(R Z5759 u107 107),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1578 u63 63),Z7259,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2632,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6370,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z7589 u28 28),Z1787,Z1787⟩,(R u121 Z2951 121),Z4853⟩⟩,⟨⟨⟨Z156,(R (R Z5411 u63 63) u127 127),Z156,Z156⟩,⟨Z1129,(R Z6840 u28 28),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446⟩,⟨⟨(R u1 Z402 1),(R Z5657 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z6994 u28 28),Z1341,Z1341⟩,(R (R Z2342 u110 110) u125 125),Z4022⟩,⟨⟨Z599,(R Z5796 u107 107),Z599,Z599⟩,⟨(R u80 Z1638 80),Z7337,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 (R u84 Z2701 84) 116),Z4562⟩,⟨⟨(R u84 Z905 84),Z6530,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z7623 u104 104),Z1833,Z1833⟩,(R u57 Z3032 57),(R (R Z4897 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5256 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6726 u104 104),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7691 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126)⟩,⟨⟨Z269,Z5470,Z269,Z269⟩,⟨Z1177,Z6863,Z1177,Z1177⟩,⟨(R Z2210 u171 171),(R Z7824 u104 104),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3610⟩,⟨⟨(R u74 Z482 74),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1430,(R Z7178 u28 28),Z1430,Z1430⟩,(R u80 Z2487 80),Z4224⟩,⟨⟨(R u7 Z719 7),(R (R Z5851 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z7512 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5293,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1047 u53 53),Z6794,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1992 7),(R Z7733 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,Z6909,Z1224,Z1224⟩,Z2256,Z3689⟩,⟨⟨Z518,Z5738,Z518,Z518⟩,⟨Z1484,Z7232,Z1484,Z1484⟩,Z2560,Z4328⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z6002,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1759 u100 100),Z7542,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5364 u107 107),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6821,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z7751 u28 28),Z2044,Z2044⟩,Z3386⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z6968,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2292 u100 100) u107 107),(R Z3939 u107 107)⟩,⟨⟨(R u80 Z578 80),Z5772,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1584,Z7268,Z1584,Z1584⟩,(R u116 Z2642 116),(R (R Z4479 u100 100) u107 107)⟩,⟨⟨Z864,(R Z6410 u28 28),Z864,Z864⟩,⟨(R Z1814 u100 100),(R Z7593 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2961 121),Z4862⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5423,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z6844 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7778,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1378,(R Z6998 u28 28),Z1378,Z1378⟩,(R Z2347 u125 125),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z625,(R Z5805 u107 107),Z625,Z625⟩,⟨(R u80 Z1649 80),(R Z7355 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 (R Z2713 u100 100) 116),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z915,(R (R Z6550 u28 28) u104 104),Z915,Z915⟩,⟨Z1893,Z7637,Z1893,Z1893⟩,(R u121 Z3048 121),(R Z5000 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z6755,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,Z7699,Z1957,Z1957⟩,(R u126 Z3302 126)⟩,⟨⟨Z288,(R (R Z5487 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1205 u20 20),Z6868,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2244,(R Z7833 u104 104),Z2244,Z2244⟩,Z3635⟩,⟨⟨(R u74 Z486 74),(R Z5705 u100 100),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1434 84),(R Z7183 u104 104),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2507,Z4243⟩,⟨⟨(R u7 Z725 7),(R (R Z5861 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z7523 u28 28),Z1723,Z1723⟩,(R u126 Z2816 126),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5301,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),Z6799,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z7737 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u71 Z321 71),(R (R Z5571 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z6920,Z1235,Z1235⟩,Z2260,Z3696⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z5745,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7250 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4344⟩,⟨⟨Z811,Z6018,Z811,Z811⟩,⟨Z1763,(R Z7557 u104 104),Z1763,Z1763⟩,(R Z2928 u104 104),(R Z4842 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5373 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z6830,Z1114,Z1114⟩,⟨Z2054,(R (R Z7759 u28 28) u104 104),Z2054,Z2054⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5641,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6978,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2310,Z3984⟩,⟨⟨(R u80 (R u74 Z583 74) 80),(R (R Z5778 u63 63) u127 127),(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z7283 u104 104),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R u116 Z2647 116),(R Z4507 u100 100)⟩,⟨⟨(R u84 Z891 84),(R Z6430 u104 104),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,Z7602,Z1819,Z1819⟩,(R u126 (R u121 Z2992 121) 126),(R Z4874 u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5444 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1146 7),Z6849,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z7788 u104 104),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R Z5669 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z7010,Z1388,Z1388⟩,Z2423,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1659,(R Z7359 u28 28),Z1659,Z1659⟩,(R u117 Z2751 117),(R Z4614 u107 107)⟩,⟨⟨(R Z940 u20 20),Z6614,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R Z7648 u28 28),Z1902,Z1902⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6759 u104 104),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1975 u110 110),Z7712,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3306 126)⟩,⟨⟨Z292,Z5496,Z292,Z292⟩,⟨Z1210,(R Z6875 u104 104),Z1210,Z1210⟩,⟨Z2248,(R Z7845 u104 104),Z2248,Z2248⟩,Z3645⟩,⟨⟨(R u74 Z490 74),Z5712,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u84 Z1440 84),(R Z7205 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 (R u117 Z2538 117) 121),Z4256⟩,⟨⟨(R u80 Z798 80),(R (R Z5872 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1734,(R Z7527 u28 28),Z1734,Z1734⟩,(R u117 Z2852 117),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R Z6808 u28 28),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z7742 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R (R Z5586 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z6949 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2267,Z3753⟩,⟨⟨Z546,(R (R Z5752 u63 63) u127 127),Z546,Z546⟩,⟨Z1553,(R Z7254 u28 28),Z1553,Z1553⟩,(R u116 Z2602 116),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6082 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z7578 u28 28),Z1771,Z1771⟩,(R u57 Z2945 57),(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5396 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R Z6834 u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R Z7765 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5652 u63 63) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u74 Z1317 74),(R Z6987 u104 104),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4002 u100 100)⟩,⟨⟨(R u74 Z588 74),(R (R Z5787 u63 63) u127 127),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7314,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2665,Z4524⟩,⟨⟨(R u84 Z901 84),Z6502,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z7614,Z1825,Z1825⟩,Z3018,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5448 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z6853,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u74 Z2177 74),Z7799,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3522⟩,⟨⟨(R u74 Z470 74),(R (R Z5673 u100 100) u107 107),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1392,(R Z7017 u104 104),Z1392,Z1392⟩,(R (R Z2451 u79 79) u127 127),Z4203⟩,⟨⟨(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),(R (R Z5836 u63 63) u127 127),(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142)⟩,⟨(R u65 Z1689 65),(R Z7383 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z6674 u104 104),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1911 117),Z7660,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u116 Z3102 116),Z5217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5249 u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z6723,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,Z7675,Z1928,Z1928⟩,(R u116 Z3117 116)⟩,⟨⟨Z247,Z5461,Z247,Z247⟩,⟨(R u71 Z1172 71),Z6859,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7819,Z2207,Z2207⟩,Z3550⟩,⟨⟨(R u74 Z479 74),(R Z5681 u100 100),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1427,Z7026,Z1427,Z1427⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4218 u107 107)⟩,⟨⟨(R u74 Z683 74),Z5845,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1700 65),Z7503,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u117 Z2800 117) 126),Z4662⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5280 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),Z6772,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z7720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨Z298,(R (R Z5508 u63 63) u127 127),Z298,Z298⟩,⟨(R u84 Z1221 84),Z6905,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2253,Z3663⟩,⟨⟨Z503,(R Z5723 u107 107),Z503,Z503⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7224,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),Z4303⟩,⟨⟨(R u80 Z803 80),Z5986,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1755,Z7539,Z1755,Z1755⟩,(R Z2876 u127 127),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5358 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6814,Z1088,Z1088⟩,⟨Z2036,(R Z7748 u28 28),Z2036,Z2036⟩,Z3382⟩,⟨⟨(R u7 Z335 7),Z5615,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z6961 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2289 u100 100) u107 107),Z3854⟩,⟨⟨(R u74 Z575 74),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1579 u63 63),Z7262,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2633,(R Z4472 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6374,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z7590 u28 28),Z1788,Z1788⟩,(R u121 Z2955 121),Z4856⟩⟩,⟨⟨⟨Z159,Z5415,Z159,Z159⟩,⟨(R u7 Z1132 7),(R Z6841 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5658 u100 100),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1358,(R Z6995 u28 28),Z1358,Z1358⟩,(R (R Z2344 u110 110) u125 125),Z4024⟩,⟨⟨Z609,(R Z5800 u107 107),Z609,Z609⟩,⟨(R u80 Z1640 80),Z7347,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 (R u84 Z2705 84) 116),Z4564⟩,⟨⟨(R u84 Z906 84),(R Z6538 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,Z7631,Z1836,Z1836⟩,(R u57 Z3033 57),(R (R Z4902 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6727,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7692 u28 28) u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126)⟩,⟨⟨Z270,Z5471,Z270,Z270⟩,⟨Z1182,(R Z6864 u104 104),Z1182,Z1182⟩,⟨(R Z2212 u171 171),(R Z7826 u104 104),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3611⟩,⟨⟨(R u74 Z483 74),(R Z5696 u100 100),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1431 84),Z7179,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u80 Z2490 80),Z4227⟩,⟨⟨(R u7 Z720 7),(R (R Z5852 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z7513,Z1706,Z1706⟩,(R u126 Z2812 126),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5295,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),Z6795,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R Z7734 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨(R u7 Z317 7),Z5532,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1225 84),Z6911,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2257,Z3690⟩,⟨⟨Z519,Z5740,Z519,Z519⟩,⟨Z1485,Z7235,Z1485,Z1485⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4332⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z6006,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1760 u100 100),Z7546,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6822,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2047,(R Z7753 u28 28),Z2047,Z2047⟩,Z3388⟩,⟨⟨(R u7 Z341 7),Z5632,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z6972 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2293 u100 100) u107 107),Z3967⟩,⟨⟨(R u80 Z579 80),(R (R Z5773 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1590,(R Z7273 u104 104),Z1590,Z1590⟩,(R u116 Z2644 116),(R Z4486 u100 100)⟩,⟨⟨Z882,Z6418,Z882,Z882⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7594 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2962 121),Z4866⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5429,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R Z6845 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z7779,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R Z5663 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z7003,Z1379,Z1379⟩,Z2401,Z4056⟩,⟨⟨Z631,(R (R (R Z5806 u63 63) u107 107) u127 127),Z631,Z631⟩,⟨(R u80 Z1651 80),(R Z7356 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u117 Z2746 117),(R Z4592 u107 107)⟩,⟨⟨Z917,(R Z6554 u28 28),Z917,Z917⟩,⟨(R Z1894 u53 53),Z7639,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z3059 121),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5265,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6756,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1969,Z7705,Z1969,Z1969⟩,(R u126 Z3303 126)⟩,⟨⟨Z289,Z5492,Z289,Z289⟩,⟨Z1206,(R Z6869 u104 104),Z1206,Z1206⟩,⟨Z2245,(R Z7834 u104 104),Z2245,Z2245⟩,Z3641⟩,⟨⟨(R u74 Z487 74),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1435 84),Z7185,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2509 57),Z4244⟩,⟨⟨(R u80 Z795 80),(R (R Z5862 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1724,(R Z7524 u28 28),Z1724,Z1724⟩,(R u126 Z2818 126),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5306 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1058 117),Z6800,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),(R Z7738 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3357⟩,⟨⟨(R u71 Z322 71),(R (R Z5576 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z6921,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2261,Z3725⟩,⟨⟨(R Z543 u107 107),(R (R Z5746 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7251 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u116 Z2589 116),Z4364⟩,⟨⟨(R u1 Z814 1),Z6026,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),Z7567,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2939 57),(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5381 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z6831,Z1118,Z1118⟩,⟨Z2055,(R (R Z7760 u28 28) u104 104),Z2055,Z2055⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R (R Z5642 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z6982 u28 28),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3988⟩,⟨⟨(R u80 (R u74 Z584 74) 80),Z5781,(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z7286 u104 104),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u116 Z2649 116),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6446,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,Z7605,Z1820,Z1820⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4875 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5445 u100 100) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6850,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z7791,Z2164,Z2164⟩,Z3517⟩,⟨⟨(R u65 Z431 65),(R Z5670 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z7011 u104 104),Z1389,Z1389⟩,Z2429,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z647 u79 79),(R (R Z5822 u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1663 1),Z7364,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2755 117),(R Z4616 u107 107)⟩,⟨⟨(R Z941 u20 20),(R Z6634 u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1903 117),(R Z7649 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),Z6760,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7713 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3315 u127 127)⟩,⟨⟨Z293,(R (R Z5498 u63 63) u127 127),Z293,Z293⟩,⟨Z1212,(R Z6877 u104 104),Z1212,Z1212⟩,Z2249,Z3647⟩,⟨⟨(R u74 Z491 74),Z5714,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1443,Z7209,Z1443,Z1443⟩,(R u121 Z2541 121),Z4260⟩,⟨⟨(R u80 Z799 80),Z5954,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1735,(R Z7528 u28 28),Z1735,Z1735⟩,(R u117 Z2854 117),(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5326 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1076,Z6810,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z7743 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R Z5596 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),Z6950,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2280,Z3756⟩,⟨⟨Z555,(R Z5753 u107 107),Z555,Z555⟩,⟨Z1554,(R Z7256 u28 28),Z1554,Z1554⟩,Z2611,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z7582,Z1773,Z1773⟩,(R u57 Z2946 57),(R (R (R Z4848 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5398,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z6835,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R Z7767 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨Z387,(R Z5653 u100 100),Z387,Z387⟩,⟨(R u74 Z1322 74),Z6988,(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2334,Z4008⟩,⟨⟨(R u80 Z589 80),(R (R Z5788 u63 63) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7322 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2694 116),Z4528⟩,⟨⟨(R u84 Z902 84),Z6506,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z7618 u104 104),Z1827,Z1827⟩,(R u57 Z3020 57),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5449 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z6855,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u110 110),Z7800,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3524⟩,⟨⟨(R u74 Z472 74),(R (R Z5674 u100 100) u107 107),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1421,Z7018,Z1421,Z1421⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z4211⟩,⟨⟨(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R Z5837 u63 63) u127 127),(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z7489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u84 Z945 84),Z6717,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1914 117),Z7661,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u116 Z3105 116),Z5219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22785 ok22785)
