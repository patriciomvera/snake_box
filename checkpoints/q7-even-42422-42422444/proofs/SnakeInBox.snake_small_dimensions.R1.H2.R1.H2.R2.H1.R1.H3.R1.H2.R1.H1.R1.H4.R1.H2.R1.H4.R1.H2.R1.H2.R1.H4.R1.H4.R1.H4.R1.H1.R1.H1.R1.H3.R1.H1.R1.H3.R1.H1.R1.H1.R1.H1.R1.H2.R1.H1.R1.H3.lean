import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24515 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043591149838238384156) (lf 90117) (lf 90117)) (node (lf 1351813) (lf 6272631650169745866760) (lf 1351813) (lf 1351813)) (lf 130306155323589) (lf 17181909208)) (node (node (lf 112711552835717) (lf 1053941275965177908) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 7305604284502109274124) (lf 3288719399) (lf 3288719399)) (lf 48384216432660) (lf 3227943)) (node (node (lf 83418980732527781374738436) (lf 128649974775862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 7674566193072293806102) (lf 16711688377) (lf 16711688377)) (lf 53332622901328) (lf 98959670804491)) (node (node (lf 6375612447) (lf 1117009263874277460) (lf 6375612447) (lf 6375612447)) (node (lf 14295802051) (lf 7674737340853250474026) (lf 14295802051) (lf 14295802051)) (lf 16175177901) (lf 6862963498122637312024))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 7305766411889671651336) (lf 12416508041) (lf 12416508041)) (lf 7449731143) (lf 2105585)) (node (node (lf 1187975) (lf 8855355988668131672116) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 891789699013197836) (lf 12819226791) (lf 12819226791)) (lf 122060287819926) (lf 3350935)) (node (node (lf 48930482233365) (lf 8855419042361449857082) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816283967642) (lf 7674755344256643710998) (lf 102816283967642) (lf 102816283967642)) (lf 15235326117) (lf 136347495350283)) (node (node (lf 14966841503) (lf 630578715964833800) (lf 14966841503) (lf 14966841503)) (node (lf 5973352519) (lf 999913478834339920) (lf 5973352519) (lf 5973352519)) (lf 16175194343) (lf 9150395792063801491480))) (node (node (node (lf 11074084997) (lf 7527082324569524437036) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 7969930263337716285448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7583965261) (lf 3178765)) (node (node (lf 2214731785) (lf 8634112153373526245428) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 87967909806100) (lf 16174686381) (lf 16174686381)) (lf 136354006204568) (lf 3260783)) (node (node (lf 50031738724379) (lf 8855392024062220468288) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362584112) (lf 7305649331493499338784) (lf 4362584112) (lf 4362584112)) (lf 130857387704518) (lf 116557293027412)) (node (node (lf 106113677861009) (lf 101164196724744) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663051) (lf 936856481612562500) (lf 1663051) (lf 1663051)) (lf 62129789796432) (lf 8043645190834743672856))) (node (node (node (lf 9731907717) (lf 9150449846254446313516) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 891789696731086860) (lf 26941055082509) (lf 26941055082509)) (lf 5704933395) (lf 3227927)) (node (node (lf 7674638256168252833928) (lf 981896874993221686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 891820483057057812) (lf 12550824083) (lf 12550824083)) (lf 120410617757850) (lf 981868290710913048)) (node (node (lf 15944730714125) (lf 9150539935839179931724) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 891800694129475616) (lf 5033730115) (lf 5033730115)) (lf 131407546245323) (lf 1117019159478976523)) (node (node (lf 12013854883) (lf 5903651732698609958920) (lf 12013854883) (lf 12013854883)) (lf 1053962173263995074) (lf 811059) (lf 981868288093667352)))) (node (node (node (node (lf 286731) (lf 9150395794262824747036) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 7305658325498614562824) (lf 56628540203047) (lf 56628540203047)) (lf 1062963875027697804) (lf 140754200232120)) (node (node (lf 918828891648401540) (lf 9150422829054728552500) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243499) (lf 7305631306099873546252) (lf 4228243499) (lf 4228243499)) (lf 14295908548) (lf 3162411)) (node (node (lf 10256632915856673923078) (lf 1080990361923141686) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 7305658333195195957270) (lf 1531963) (lf 1531963)) (lf 53332220182560) (lf 1053941277911760948)) (node (node (lf 4228112407) (lf 1053962166686449754) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 7674728336952530599984) (lf 14295801989) (lf 14295801989)) (lf 1957999) (lf 774702705234247704))) (node (node (node (lf 873787397950718084) (lf 8855392004271011168284) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589961) (lf 7674728314962298044424) (lf 12416589961) (lf 12416589961)) (lf 14966989007) (lf 17248952513)) (node (node (lf 1302663) (lf 8486457135990288580660) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 101165136265236) (lf 62126769446957) (lf 62126769446957)) (lf 66526963769429) (lf 3293511)) (node (node (lf 101715631349911) (lf 1080966172667281466) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211759) (lf 828750302701420570) (lf 35738356211759) (lf 35738356211759)) (lf 15168209060) (lf 1116994970222805003)) (node (node (lf 53328528777241) (lf 6051162634893771505672) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973270537) (lf 7969885257028256448574) (lf 5973270537) (lf 5973270537)) (lf 16040943847) (lf 83569326604312))) (node (node (node (lf 13221798021) (lf 8633886968994110799916) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 999873891047030792) (lf 129205167038635) (lf 129205167038635)) (lf 7583965201) (lf 3162383)) (node (node (lf 5436088337) (lf 9150639001836842729524) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 90166933094420) (lf 16174817457) (lf 16174817457)) (lf 50033349713947) (lf 3252619)) (node (node (lf 120407194837147) (lf 8634058116775067467840) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 747685506053357600) (lf 106115691389105) (lf 106115691389105)) (lf 1071983720075411622) (lf 1117009263874179083)) (node (node (lf 864779649745649808) (lf 909801896485748744) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 7674755370644922777670) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 141303419363537) (lf 7822338305145354944536))) (node (node (node (lf 352267) (lf 981879283209945132) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 999876089398591500) (lf 26391299260428) (lf 26391299260428)) (lf 14295916739) (lf 3195163)) (node (node (lf 1812127763) (lf 1117004865827602486) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 909835981346619412) (lf 3557179412) (lf 3557179412)) (lf 12913153249393756454942) (lf 1080947482513244184)) (node (node (lf 15944663597068) (lf 1035940071327137868) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161584323) (lf 7674728330355460833316) (lf 14161584323) (lf 14161584323)) (lf 129207851638955) (lf 6641530511643681980440)) (node (node (lf 1351717) (lf 693629116385280008) (lf 1351717) (lf 1351717)) (lf 44535388921869) (lf 1859763) (lf 9150566928849641881624)))) (node (node (node (node (lf 548899) (lf 1080949679992520732) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8781397851398063046664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436465227) (lf 17248805055)) (node (node (lf 647185) (lf 864790090944610356) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 7305703363693911605260) (lf 7449600047) (lf 7449600047)) (lf 14967054535) (lf 3178801)) (node (node (lf 1253401) (lf 1117024657037197366) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 936849887629803542) (lf 32438948806682) (lf 32438948806682)) (lf 1925347) (lf 102258474139659)) (node (node (lf 10805829783) (lf 9150639022727563657306) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 891809490222497840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856897103) (lf 7084360455804573614104))) (node (node (node (lf 2483101701) (lf 8855419025868775440412) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 7453376393276635529224) (lf 101166211170440) (lf 101166211170440)) (lf 16040714443) (lf 3252619)) (node (node (lf 1695903) (lf 981883681256456244) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 999881586956746772) (lf 11879702701) (lf 11879702701)) (lf 66526426865689) (lf 3342667)) (node (node (lf 119309428007063) (lf 9150666026733141884986) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575611) (lf 7674638252865355120666) (lf 12953575611) (lf 12953575611)) (lf 61029942616135) (lf 1035933476472012864)) (node (node (lf 87045020344130017658339344) (lf 7231754255613330292744) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436383241) (lf 7969885260326791331908) (lf 5436383241) (lf 5436383241)) (lf 16040943791) (lf 7822257240352062128152))) (node (node (node (lf 319495) (lf 954857684640120876) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 720652908340871180) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912791199888) (lf 3293455)) (node (node (lf 11879456909) (lf 1116994970222805046) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 792726996127137812) (lf 1466419) (lf 1466419)) (lf 50033282596890) (lf 112159246352395)) (node (node (lf 120409073868947) (lf 1116998268757999680) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744801) (lf 792721502327144480) (lf 141300197744801) (lf 141300197744801)) (lf 8121098345) (lf 126450683084811)) (node (node (lf 2617548835) (lf 5903633718300100444168) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 936857581124190278) (lf 129206509478091) (lf 129206509478091)) (lf 1153054011731837136) (lf 8855355973274968883224))) (node (node (node (lf 80999653353768227677749252) (lf 9150620983040286703660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 6272568601973985820684) (lf 130303739076749) (lf 130303739076749)) (lf 1728659) (lf 3178785)) (node (node (lf 12013756563) (lf 1053958868151468086) (lf 12013756563) (lf 12013756563)) (node (lf 12349513892) (lf 111057654333460) (lf 12349513892) (lf 12349513892)) (lf 1827035) (lf 1116978477548142599)) (node (node (lf 10738704538) (lf 9150666036628746534988) (lf 10738704538) (lf 10738704538)) (node (lf 14161633475) (lf 7674728331454972461094) (lf 14161633475) (lf 14161633475)) (lf 1062978719843958954) (lf 7526974227183351070744)) (node (node (lf 1315079680977813508) (lf 828750301493461000) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 43985633099788) (lf 8121147447) (lf 1116976278525444120)))) (node (node (node (node (lf 1335429) (lf 7822284264148849655836) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 792708308187611144) (lf 11879637157) (lf 11879637157)) (lf 5302214727) (lf 17181687998)) (node (node (lf 385055) (lf 7822338320538517733428) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 7674728317161321299980) (lf 16040468655) (lf 16040468655)) (lf 14966907031) (lf 3309873)) (node (node (lf 18143619768329) (lf 918836585008037946) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 882787997316579350) (lf 102816351084699) (lf 102816351084699)) (lf 15504007363) (lf 9060483126)) (node (node (lf 12819095707) (lf 1117024657037197408) (lf 12819095707) (lf 12819095707)) (node (lf 5436399685) (lf 936857586492899398) (lf 5436399685) (lf 5436399685)) (lf 13503521126143398363182) (lf 810731502253277208))) (node (node (node (lf 2483200005) (lf 1116978477548699676) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 891787499989942280) (lf 58827831877675) (lf 58827831877675)) (lf 1712209) (lf 3211529)) (node (node (lf 1140957193) (lf 1035926877187604532) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 101165807435796) (lf 16174686383) (lf 16174686383)) (lf 8120901657) (lf 3318163)) (node (node (lf 119309428007049) (lf 8043735284817523802176) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 882790196339834906) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 1053954470104891403)) (node (node (lf 106113677910173) (lf 630578721601978376) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047159889) (lf 7674755369545411149892) (lf 7047159889) (lf 7047159889)) (lf 1974385) (lf 8855274908481676066840))) (node (node (node (lf 1368199) (lf 1116987273641377836) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 792710503452540940) (lf 1417261) (lf 1417261)) (lf 131955422757008) (lf 3227925)) (node (node (lf 14026940553) (lf 105559559241782) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 936845484885409812) (lf 12550840499) (lf 12550840499)) (lf 122610245001371) (lf 810731504870522904)) (node (node (lf 981886983952621714) (lf 8043735291414593568844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231119008) (lf 855771897110446112) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 60480320979018) (lf 136347495694347)) (node (node (lf 11476967587) (lf 7305586267904576503816) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 936859780147445834) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011597390000) (lf 8486457120597125791768))) (node (node (node (lf 112710479126669) (lf 954862082686631988) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 7453160222693544607756) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48933972254741) (lf 3195173)) (node (node (lf 46731190542357) (lf 1035947767908483126) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 1071971067906097172) (lf 12953526453) (lf 12953526453)) (lf 1826975) (lf 954857688062918700)) (node (node (lf 1302559) (lf 9150566961834990714964) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 891803992664358950) (lf 5704884293) (lf 5704884293)) (lf 15906726093) (lf 8486204919017992585240)) (node (node (lf 12148121765) (lf 7453205256490795139080) (lf 12148121765) (lf 12148121765)) (lf 130306155323595) (lf 8121139304) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 155653) (lf 810733701276532764) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 6493992579054663139336) (lf 11611185285) (lf 11611185285)) (lf 114912724033677) (lf 17181909176)) (node (node (lf 112711552966797) (lf 1080962874132054068) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 7674539165976971395084) (lf 4228259887) (lf 4228259887)) (lf 119311307530437) (lf 3260711)) (node (node (lf 30238650343447) (lf 131948912312374) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184537) (lf 720658410730946582) (lf 136902151184537) (lf 136902151184537)) (lf 53332622901280) (lf 837768490630152203)) (node (node (lf 2080595991) (lf 9150621005030519259220) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 891806191687614506) (lf 14295867589) (lf 14295867589)) (lf 1941709) (lf 7527046284777389129752))) (node (node (node (lf 1335443) (lf 9150503880653881835548) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 7674701293364533772296) (lf 12416589989) (lf 12416589989)) (lf 7449862223) (lf 2105537)) (node (node (lf 1302673) (lf 9150503893848021368884) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8781541968785162420236) (lf 16040452263) (lf 16040452263)) (lf 122059885166742) (lf 3211591)) (node (node (lf 48929945329673) (lf 9150566947541339553850) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 936831192845123606) (lf 1564735) (lf 1564735)) (lf 15906414757) (lf 918836583665713163)) (node (node (lf 1318945) (lf 5534653800828964536328) (lf 1318945) (lf 1318945)) (node (lf 7047094343) (lf 114361558171728) (lf 7047094343) (lf 7047094343)) (lf 132507192058031) (lf 837753097467379736))) (node (node (node (lf 13221568645) (lf 7822230229749414133804) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 8191291192222633558024) (lf 102816082665643) (lf 102816082665643)) (lf 62128917192781) (lf 3195149)) (node (node (lf 3288473609) (lf 8855473082258443518004) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 765702099425329172) (lf 106114751766673) (lf 106114751766673)) (lf 1794139) (lf 3285391)) (node (node (lf 85231410240267290920763402) (lf 9150539929242110165056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362584096) (lf 738678306798600224) (lf 4362584096) (lf 4362584096)) (lf 130857387704486) (lf 1080980467862077524)) (node (node (lf 7084274890716363292816) (lf 855758700151996424) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 58829174317131) (lf 972885278631592004) (lf 58829174317131) (lf 58829174317131)) (lf 62129789796400) (lf 864774697781821464))) (node (node (node (lf 684626317392527492) (lf 9150503889449974857772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26391299309604) (lf 909804095509004300) (lf 26391299309604) (lf 26391299309604)) (lf 6107586579) (lf 3277079)) (node (node (lf 1204243) (lf 112156629106742) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 909834881834975252) (lf 837768498751226002) (lf 837768498751226002)) (lf 999919527894007962) (lf 83571944194072)) (node (node (lf 18143888187405) (lf 981896875395989580) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 936836690403262496) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 1080992560946429963)) (node (node (lf 15235080355) (lf 7231817306008113594376) (lf 15235080355) (lf 15235080355)) (lf 1053962173398212802) (lf 679987) (lf 8486484142194890063896)))) (node (node (node (node (lf 548875) (lf 954848888547098652) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 7453232278088559411208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1062962225558880396) (lf 2105581)) (node (node (lf 918828892453707908) (lf 7527136372163099492404) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 7674566187574735667212) (lf 7449468971) (lf 7449468971)) (lf 14497259716) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 1117019159478976566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 747680008495218710) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 1080962874132037643)) (node (node (lf 6375596055) (lf 1080983764853325914) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 882802290967740464) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929895) (lf 9150359763266782461976))) (node (node (node (lf 1089541) (lf 9150539909450900865052) (lf 1089541) (lf 1089541)) (node (lf 828759099600830600) (lf 7969876220142187741192) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040730831) (lf 3162371)) (node (node (lf 1433735) (lf 8634031088580233429044) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 891795194289242132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287332377) (lf 3342663)) (node (node (lf 119307817394327) (lf 1116994970223116346) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356211743) (lf 7305631313796454940698) (lf 35738356211743) (lf 35738356211743)) (lf 129757540286628) (lf 918839882200645643)) (node (node (lf 53330676293661) (lf 6124949611188743929864) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047012361) (lf 891817186803892286) (lf 7047012361) (lf 7047012361)) (lf 131407411994831) (lf 1116976278525100056))) (node (node (node (lf 1105927) (lf 8855247897879028072492) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 1071931485487693832) (lf 129205167055019) (lf 129205167055019)) (lf 132505178595533) (lf 3211535)) (node (node (lf 5436219409) (lf 9150666023434607001652) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 891803990382395412) (lf 16174686353) (lf 16174686353)) (lf 51683154083914) (lf 3187075)) (node (node (lf 102814874558611) (lf 8855419045659984740416) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 7305676353091263610912) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642343) (lf 1117012562409111559)) (node (node (lf 864779649745617040) (lf 936823494652624904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99740291179273090748661770) (lf 909835983359918150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507191877809) (lf 8043699234030272217112))) (node (node (node (lf 614411) (lf 9150566939844758159404) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 76972793430028) (lf 97318390292645) (lf 97318390292645)) (lf 14295916691) (lf 3244315)) (node (node (lf 10403111059) (lf 981901273039798326) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 936857579513495572) (lf 29140413874196) (lf 29140413874196)) (lf 1576312652513787934) (lf 1116976279532273688)) (node (node (lf 17594132365324) (lf 1117004865827766348) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235326147) (lf 7674737337554715590692) (lf 15235326147) (lf 15235326147)) (lf 1071986469458690250) (lf 702645108377616408)) (node (node (lf 29140078338083) (lf 6125039683181291503624) (lf 29140078338083) (lf 29140078338083)) (lf 42336231399437) (lf 1728691) (lf 1035911484024815640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548355612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 6494019600652427411464) (lf 15503515811) (lf 15503515811)) (lf 5436465223) (lf 16040845503)) (node (node (lf 385035) (lf 8486367063997741006900) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 891813890684928012) (lf 11879702699) (lf 11879702699)) (lf 14967054487) (lf 3211569)) (node (node (lf 18143619768341) (lf 7822284280641524072506) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 7305793441184017317910) (lf 105015911276715) (lf 105015911276715)) (lf 1859779) (lf 105562176487478)) (node (node (lf 12819112095) (lf 9150666044325327929434) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 891820490707484740) (lf 15503777987) (lf 15503777987)) (lf 13503521126143666995246) (lf 7527082313574408159256))) (node (node (node (lf 4630585349) (lf 9150566931048665137180) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275464) (lf 7674737322161552801800) (lf 101166882275464) (lf 101166882275464)) (lf 14966972615) (lf 3260675)) (node (node (lf 1695919) (lf 8486484157588052852788) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 82470351585300) (lf 106114751783085) (lf 106114751783085)) (lf 8120967257) (lf 3211615)) (node (node (lf 101715631349897) (lf 7822338327135587500096) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575599) (lf 936849887898239002) (lf 12953575599) (lf 12953575599)) (lf 61029942616103) (lf 1116998268757737483)) (node (node (lf 87046200935750735069642768) (lf 7305541231908302716936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047159877) (lf 8191246189211708604484) (lf 7047159877) (lf 7047159877)) (lf 16040911055) (lf 8043618169236979400728))) (node (node (node (lf 581639) (lf 94564442882092) (lf 581639) (lf 581639)) (node (lf 1053944579064430763) (lf 738667307118788620) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1080978823360118928) (lf 3326223)) (node (node (lf 14026940557) (lf 918839882200645686) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 936842186350477332) (lf 3691421747) (lf 3691421747)) (lf 423388398255423514) (lf 9060483083)) (node (node (lf 837756402579759250) (lf 9150620994035402981440) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288670369) (lf 891813892027105312) (lf 106115288670369) (lf 106115288670369)) (lf 1621361844068098150) (lf 128649974775819)) (node (node (lf 2885984291) (lf 6124994647185017716744) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 972886378143219782) (lf 120410282221763) (lf 120410282221763)) (lf 1153054011731837104) (lf 9150503878454858579992))) (node (node (node (lf 81000833945388945089052676) (lf 9150638997438796218412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 6493929530858903093260) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698569923) (lf 3211553)) (node (node (lf 14161240211) (lf 1080980466318344246) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 972891874627551252) (lf 34638307680295) (lf 34638307680295)) (lf 14967070879) (lf 1116978477548142603)) (node (node (lf 87971467575436) (lf 981901273442500692) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 882796793409601574) (lf 15235375299) (lf 15235375299)) (lf 1071985919098699946) (lf 7822122132363240767512)) (node (node (lf 11611185315) (lf 7010483398720960593928) (lf 11611185315) (lf 11611185315)) (lf 42336164282380) (lf 7986798647) (lf 8855473066865280729112)))) (node (node (node (node (lf 1597573) (lf 8043645193033766928412) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 891813890416492552) (lf 12416508069) (lf 12416508069)) (lf 6375989323) (lf 140753462083774)) (node (node (lf 647199) (lf 8043699249423435006004) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 7453376395475658784780) (lf 11745452199) (lf 11745452199)) (lf 122060287918278) (lf 3162431)) (node (node (lf 48930482233367) (lf 9150503897146556252218) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454634) (lf 7674737329858134196246) (lf 104466155454634) (lf 104466155454634)) (lf 15504007331) (lf 126452897726518)) (node (node (lf 14966579355) (lf 9150639029324633423974) (lf 14966579355) (lf 14966579355)) (node (lf 5973270597) (lf 108864000032838) (lf 5973270597) (lf 5973270597)) (lf 13503516619794991923246) (lf 8486313005409049673752))) (node (node (node (lf 4630683653) (lf 9150620974244193681436) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 8781541966586139164680) (lf 58827831894059) (lf 58827831894059)) (lf 6510223439) (lf 3227913)) (node (node (lf 2214731789) (lf 1053941275965521972) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 882793492458504212) (lf 132504104607919) (lf 132504104607919)) (lf 16711885013) (lf 3342687)) (node (node (lf 972865490711134344) (lf 954868680561950784) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 864796144299262110) (lf 7674737332057157451802) (lf 864796144299262110) (lf 864796144299262110)) (lf 131407143526567) (lf 1080976068271767563)) (node (node (lf 88521223381137) (lf 675614712372822024) (lf 88521223381137) (lf 88521223381137)) (node (lf 5973352457) (lf 909834883848290372) (lf 5973352457) (lf 5973352457)) (lf 62129856913457) (lf 9150422813661565763608))) (node (node (node (lf 1630343) (lf 837764095133827116) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 101164465160204) (lf 26941055131685) (lf 26941055131685)) (lf 1728595) (lf 3277077)) (node (node (lf 11879587985) (lf 1080969471201902646) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 96764002959380) (lf 12148170915) (lf 12148170915)) (lf 122060489244874) (lf 83571943850008)) (node (node (lf 1286173) (lf 954875277631717452) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 7305793446681575456800) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 60480320978986) (lf 1080990363466727526)) (node (node (lf 12013838499) (lf 7674521149379438624776) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300482) (lf 972891875701358672) (lf 981897982156300482) (lf 981897982156300482)) (lf 974931) (lf 8634031073187070640152))) (node (node (node (lf 112711552868493) (lf 981883680853508148) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 7674521151578461880332) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 48384216547396) (lf 3227941)) (node (node (lf 46732801155093) (lf 1080983764853276726) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 130849266532372) (lf 12416622745) (lf 12416622745)) (lf 53332690018385) (lf 94564442800139)) (node (node (lf 2214846491) (lf 1035944469373648980) (lf 2214846491) (lf 2214846491)) (node (lf 5167947781) (lf 7674755353052736733222) (lf 5167947781) (lf 5167947781)) (lf 15906726061) (lf 8855139800492854706200)) (node (node (lf 11611185285) (lf 7674566185375712411656) (lf 11611185285) (lf 11611185285)) (lf 114912724082829) (lf 8121139288) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 8486313007608072929308) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7305649318299359805448) (lf 1368103) (lf 1368103)) (lf 130305886822541) (lf 140754200232120)) (node (node (lf 774704907479523460) (lf 1116991671687888948) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449485359) (lf 6493974566855176880140) (lf 7449485359) (lf 7449485359)) (lf 118761551708356) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 136347495694390) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 6272631657866327261206) (lf 16711622809) (lf 16711622809)) (lf 53332622835744) (lf 864790093561856052)) (node (node (lf 4228112411) (lf 9150639019429028773972) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 7674755355251759988778) (lf 117111747289221) (lf 117111747289221)) (lf 1941677) (lf 7822194189957278826520))) (node (node (node (lf 1597587) (lf 954848889352650780) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 7305793433487435923464) (lf 11879620745) (lf 11879620745)) (lf 14027448523) (lf 17249018097)) (node (node (lf 1433745) (lf 8043735278220454035508) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 936825695286984716) (lf 16040583343) (lf 16040583343)) (lf 1777753) (lf 3227975)) (node (node (lf 48930482233353) (lf 1035930175722487866) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 972859989864153110) (lf 35738356244535) (lf 35738356244535)) (lf 15839543492) (lf 1080966172666970123)) (node (node (lf 18143888220177) (lf 5682227753418909384712) (lf 18143888220177) (lf 18143888220177)) (node (lf 5436399625) (lf 7453376422963449479230) (lf 5436399625) (lf 5436399625)) (lf 16175194319) (lf 954846689523843096))) (node (node (node (lf 11074117765) (lf 8043591158634331406380) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 936823496263729160) (lf 102815948431523) (lf 102815948431523)) (lf 7584096337) (lf 3244301)) (node (node (lf 5435957257) (lf 9150620987438333214772) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 792723697592205332) (lf 132503030833297) (lf 132503030833297)) (lf 52232909905947) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 981890278326222912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738289045536) (lf 7305658338692754096160) (lf 35738289045536) (lf 35738289045536)) (lf 127008761233574) (lf 1117009263874179079)) (node (node (lf 725166411895472272) (lf 882780298318872584) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 58829979623499) (lf 999906876395864132) (lf 58829979623499) (lf 58829979623499)) (lf 62129789599792) (lf 8855301930079440338968))) (node (node (node (lf 106507) (lf 954857685445673004) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 936825693675880460) (lf 26391299309580) (lf 26391299309580)) (lf 1745107) (lf 3293463)) (node (node (lf 1543675923) (lf 1035940071326974006) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 936856480001851412) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 1035911486239457304)) (node (node (lf 17594132414484) (lf 8634058123372137234508) (lf 17594132414484) (lf 17594132414484)) (node (lf 13356277955) (lf 999887085186564128) (lf 13356277955) (lf 13356277955)) (lf 131407411962027) (lf 1117024658043895920)) (node (node (lf 12013887651) (lf 7305604282303086018568) (lf 12013887651) (lf 12013887651)) (lf 1679437) (lf 64877763379250) (lf 8634058094784834912280)))) (node (node (node (node (lf 286739) (lf 981870486713974812) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 7674593206973476683784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1062963875027648652) (lf 2097388)) (node (node (lf 253969) (lf 7822284277342989189172) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 720652913172807692) (lf 4228243495) (lf 4228243495)) (lf 14967054547) (lf 3244331)) (node (node (lf 10268893331) (lf 1080992560946430006) (lf 10268893331) (lf 10268893331)) (node (lf 34088820293674) (lf 6494019608349008805910) (lf 34088820293674) (lf 34088820293674)) (lf 7181492323) (lf 1116991671687872519)) (node (node (lf 6375858207) (lf 1117012562409160794) (lf 6375858207) (lf 6375858207)) (node (lf 6912794691) (lf 7674737344151785357360) (lf 6912794691) (lf 6912794691)) (lf 62129856929871) (lf 810731499434704920))) (node (node (node (lf 872488965) (lf 981870487116922908) (lf 872488965) (lf 872488965)) (node (lf 101166882275492) (lf 8191237149027105013768) (lf 101166882275492) (lf 101166882275492)) (lf 13893198023) (lf 3195139)) (node (node (lf 1695879) (lf 8855392017465150701620) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 936831191234035732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8120901717) (lf 3162443)) (node (node (lf 101715094462601) (lf 9150620990736868098106) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732412989545260630046) (lf 7674566195271317061658) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15839297700) (lf 954868683179196480)) (node (node (lf 53330676293657) (lf 6272523563778688778248) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973352517) (lf 7453376426261984362564) (lf 5973352517) (lf 5973352517)) (lf 131407411994799) (lf 7084387477402337886232))) (node (node (node (lf 73735) (lf 9150395803058917769260) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 675616911396077580) (lf 129205167022243) (lf 129205167022243)) (lf 132505178579089) (lf 3244303)) (node (node (lf 9731940489) (lf 102261024309302) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 936839987327189012) (lf 132504104607889) (lf 132504104607889)) (lf 51683154083866) (lf 3219847)) (node (node (lf 120407060603027) (lf 9150566950839874437184) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 765699904562872352) (lf 106115691323553) (lf 106115691323553)) (lf 7584161895) (lf 1117012562409111563)) (node (node (lf 864779649611399312) (lf 999873890375335944) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 99740291233317385788735498) (lf 7969930297422576746566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507057660081) (lf 918817893310365720))) (node (node (node (lf 1155085) (lf 1035922479141093420) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1071933684510261260) (lf 97318390292621) (lf 97318390292621)) (lf 1794259) (lf 3277083)) (node (node (lf 12013723795) (lf 116554675683382) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 108858631045140) (lf 3557064724) (lf 3557064724)) (lf 1576312102422429726) (lf 85770967449628)) (node (node (lf 88521223397517) (lf 9150621000632472748108) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 891802893152731172) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690218) (lf 6862891440528599253016)) (node (node (lf 10773132750418740527108) (lf 6272613635771236352008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535388872717) (lf 15168323762) (lf 1053925882802733080)))) (node (node (node (node (lf 1106053) (lf 837755299040804892) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 7305676339897124077576) (lf 15503581351) (lf 15503581351)) (lf 6376005711) (lf 17181819102)) (node (node (lf 647179) (lf 8633941016587685855284) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 936849886958714892) (lf 11879702695) (lf 11879702695)) (lf 14564253847) (lf 3244337)) (node (node (lf 13745439023113) (lf 864793389479493690) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 7453367393773962166294) (lf 105015911276699) (lf 105015911276699)) (lf 1859747) (lf 105557411676171)) (node (node (lf 14966595743) (lf 1117019159478976608) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 936856486981271620) (lf 15503843527) (lf 15503843527)) (lf 110620845065368920025317422) (lf 7822230218754297856024))) (node (node (node (lf 1409392645) (lf 1035913683048071196) (lf 1409392645) (lf 1409392645)) (node (lf 101166882259080) (lf 7969885227341442498568) (lf 101166882259080) (lf 101166882259080)) (lf 16040714439) (lf 3318163)) (node (node (lf 927837191354318982) (lf 8855419039062914973748) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 101165404733460) (lf 132503030849709) (lf 132503030849709)) (lf 6510288921) (lf 3244383)) (node (node (lf 119307817394313) (lf 8043699256020504772672) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575583) (lf 7674701303260138422298) (lf 12953575583) (lf 12953575583)) (lf 57731273252903) (lf 954875280248963148)) (node (node (lf 87046201075363972919787536) (lf 7453115184498247565320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973254153) (lf 891820485338775620) (lf 5973254153) (lf 5973254153)) (lf 16040911023) (lf 837753100017549336))) (node (node (node (lf 1122439) (lf 1035922479140749356) (lf 1122439) (lf 1122439)) (node (lf 1053944578930204834) (lf 747674506507747340) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1080978823360118928) (lf 3178773)) (node (node (lf 10805715081) (lf 954868679756480566) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 93465468026900) (lf 3959857203) (lf 3959857203)) (lf 122610245066955) (lf 131950455947275)) (node (node (lf 981871590655615122) (lf 9150639008433912496192) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695649) (lf 936849888300892192) (lf 141300197695649) (lf 141300197695649)) (lf 1925227) (lf 131950455947360)) (node (node (lf 2886000675) (lf 828744803935240200) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 999907975907491910) (lf 129206375243971) (lf 129206375243971)) (lf 1085498367919390896) (lf 8043735262827291246616))) (node (node (node (lf 81000834017446539126980612) (lf 9150666019036560490540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 7231799293808627335180) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14698569875) (lf 3244321)) (node (node (lf 945853788618670227) (lf 1117009263874179126) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638307581975) (lf 999913472794427412) (lf 34638307581975) (lf 34638307581975)) (lf 14967070927) (lf 94561624227851)) (node (node (lf 10537353356) (lf 8634058127770183745620) (lf 10537353356) (lf 10537353356)) (node (lf 1613893) (lf 7674737338654227218470) (lf 1613893) (lf 1613893)) (lf 16175177963) (lf 8043483061248158040088)) (node (node (lf 1351843) (lf 7231844327605877866504) (lf 1351843) (lf 1351843)) (lf 43985633050636) (lf 2039929) (lf 9150620972045170425880)))) (node (node (node (node (lf 1204359) (lf 8486367050803601473564) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 936849886690279432) (lf 11208532105) (lf 11208532105)) (lf 7449731147) (lf 15973728446)) (node (node (lf 647215) (lf 918833286473154612) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7674737324360576057356) (lf 12819226795) (lf 12819226795)) (lf 122060287918230) (lf 3244351)) (node (node (lf 48929945346057) (lf 954865382027067450) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454618) (lf 7969885235038023893014) (lf 104466155454618) (lf 104466155454618)) (lf 15772442819) (lf 126450682740747)) (node (node (lf 12819095703) (lf 9150666050922397696102) (lf 12819095703) (lf 12819095703)) (node (lf 7047012421) (lf 936859785516154954) (lf 7047012421) (lf 7047012421)) (lf 132507192090855) (lf 8633886957998994522136))) (node (node (node (lf 4630814725) (lf 9150638988642703196188) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7674755336560062316552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7583965263) (lf 3260681)) (node (node (lf 3288473613) (lf 1080962874132398132) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 891800691847462932) (lf 12953460909) (lf 12953460909)) (lf 14564368537) (lf 3342697)) (node (node (lf 7969822190145161576584) (lf 8486457142587358347328) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 891797395594592282) (lf 1581121) (lf 1581121)) (lf 127008828350631) (lf 1117004865827602439)) (node (node (lf 106113677893785) (lf 693629111150739464) (lf 106113677893785) (lf 106113677893785)) (node (lf 7047094281) (lf 7969930296323065118788) (lf 7047094281) (lf 7047094281)) (lf 62129856716849) (lf 7527136356769936703512))) (node (node (node (lf 1122313) (lf 9150422824656682041388) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 855760899175251980) (lf 26941055131661) (lf 26941055131661)) (lf 6107603027) (lf 3162391)) (node (node (lf 14027071633) (lf 1116998268757737526) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 114361557975060) (lf 12148170899) (lf 12148170899)) (lf 122060489244826) (lf 918817895927611416)) (node (node (lf 18143888236565) (lf 8634031101774372962380) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 882793494874718240) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 60480320782378) (lf 1080990361923141643)) (node (node (lf 15235063971) (lf 7969669054559328321544) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576194228418) (lf 999913473465630800) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 974899) (lf 8855392002071987912728))) (node (node (node (lf 95118293049477) (lf 98962489393204) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 675616916899020812) (lf 1433647) (lf 1433647)) (lf 48384216547348) (lf 3162407)) (node (node (lf 46732801187861) (lf 1117012562409111606) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 828750302432985110) (lf 16711622837) (lf 16711622837)) (lf 53332689952801) (lf 1080958476085461003)) (node (node (lf 2214846487) (lf 1053958868151566420) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7305703380186586021930) (lf 117111747289283) (lf 117111747289283)) (lf 1974509) (lf 9150287705672744402968)) (node (node (lf 1417381) (lf 8191075019440519381000) (lf 1417381) (lf 1417381)) (lf 130305886871749) (lf 8121024600) (lf 810733698457960476))))) (node (node (node (node (node (lf 155659) (lf 8855247889082935050268) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 738665112659066888) (lf 30239724199971) (lf 30239724199971)) (lf 1062963875027697860) (lf 16711876792)) (node (node (lf 918820095555379332) (lf 837768493180338228) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154468903) (lf 828750301761896460) (lf 3154468903) (lf 3154468903)) (lf 14497259730) (lf 3326247)) (node (node (lf 10256524826167014998022) (lf 1053968763756265526) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116998273120764056) (lf 6493992586751244533782) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 436900846807679008) (lf 98965106982964)) (node (node (lf 6375596059) (lf 9150666041026793046100) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 7305766433879904206896) (lf 13758931077) (lf 13758931077)) (lf 15906480301) (lf 8043555118842196099096))) (node (node (node (lf 1597603) (lf 8486457122796149047324) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 7453367386077380771848) (lf 12416491657) (lf 12416491657)) (lf 14027448519) (lf 17249018049)) (node (node (lf 1695889) (lf 954862083492184116) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 747680004065902612) (lf 1450033) (lf 1450033)) (lf 6510288981) (lf 3260743)) (node (node (lf 396334361072533512) (lf 1053944574500405306) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 35738356244511) (lf 1071939182069088278) (lf 35738356244511) (lf 35738356244511)) (lf 15839543460) (lf 1116994970222804999)) (node (node (lf 35736342732825) (lf 5903588682303826657288) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047159879) (lf 7674737351848366751806) (lf 7047159879) (lf 7047159879)) (lf 16175194287) (lf 981868287690719256))) (node (node (node (lf 13221601413) (lf 810742497369554988) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 972852293282758664) (lf 129204227498147) (lf 129204227498147)) (lf 6510223377) (lf 3293453)) (node (node (lf 3288604689) (lf 8855491096656953032756) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 936838887815544852) (lf 12953460881) (lf 12953460881)) (lf 52232909840411) (lf 3342703)) (node (node (lf 102815008792731) (lf 8486484164185122619456) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362469408) (lf 7674593220167616217120) (lf 4362469408) (lf 4362469408)) (lf 130857387475110) (lf 1117009264881107028)) (node (node (lf 864779649745649816) (lf 891787497707831304) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 58829979607107) (lf 1071964470836527172) (lf 58829979607107) (lf 58829979607107)) (lf 62129386946608) (lf 9150449835259330035736))) (node (node (node (lf 221195) (lf 9150539918246993887276) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 972854491231715340) (lf 24741830492172) (lf 24741830492172)) (lf 14698586323) (lf 3326231)) (node (node (lf 1812111379) (lf 1080976068271767606) (lf 1812111379) (lf 1812111379)) (node (lf 3557179428) (lf 107759119400980) (lf 3557179428) (lf 3557179428)) (lf 12913153249393756454942) (lf 1053925884748972056)) (node (node (lf 17594132414476) (lf 9150566957436944203852) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624713411) (lf 1071944679627227168) (lf 13624713411) (lf 13624713411)) (lf 131407411765419) (lf 1117024657037197323)) (node (node (lf 15235113123) (lf 7674539163777948139528) (lf 15235113123) (lf 15235113123)) (lf 44535388921925) (lf 1859795) (lf 8855419023669752184856)))) (node (node (node (node (lf 548883) (lf 1035913683047727132) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 747672311913824264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1695823) (lf 17248936127)) (node (node (lf 385041) (lf 8043645206227906461748) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 7305658327697637818380) (lf 7449468967) (lf 7449468967)) (lf 14564352199) (lf 3309867)) (node (node (lf 711652314142883974) (lf 1117021358502264886) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34088820293658) (lf 891813891356016662) (lf 34088820293658) (lf 34088820293658)) (lf 1892579) (lf 1116991671687872523)) (node (node (lf 10805829787) (lf 9150621008329054142554) (lf 10805829787) (lf 10805829787)) (node (lf 6912860231) (lf 7969885249331675054128) (lf 6912860231) (lf 6912860231)) (lf 62129856929839) (lf 6862999526919656341528))) (node (node (node (lf 1409359877) (lf 8486484144393913319452) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 882780300735184904) (lf 96768164659336) (lf 96768164659336)) (lf 14966972619) (lf 3227907)) (node (node (lf 1433759) (lf 9150539922645040398388) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 972859988789870612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 5973385241) (lf 3195211)) (node (node (lf 119307280507017) (lf 9150639005135377612858) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691405471) (lf 720660609754202138) (lf 106115691405471) (lf 106115691405471)) (lf 1892455) (lf 105559559241739)) (node (node (lf 53330676293649) (lf 6493884492663606050824) (lf 53330676293649) (lf 53330676293649)) (node (lf 7047094341) (lf 7674737355146901635140) (lf 7047094341) (lf 7047094341)) (lf 16040943823) (lf 7527109335172172431384))) (node (node (node (lf 188423) (lf 918828887084285996) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 693631310173995020) (lf 837765199746654370) (lf 837765199746654370)) (lf 131955422773452) (lf 3260687)) (node (node (lf 10805715085) (lf 1080966172666970166) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 91266444738580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 51683154018330) (lf 83571943604235)) (node (node (lf 120409073885339) (lf 1080969471202164800) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744817) (lf 7305703374689027883040) (lf 141300197744817) (lf 141300197744817)) (lf 8121032807) (lf 126452897726560)) (node (node (lf 1335331) (lf 74773770174472) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 8191291226307494019142) (lf 120410416455883) (lf 120410416455883)) (lf 141303419117745) (lf 8633995044390051610648))) (node (node (node (lf 42334217805837) (lf 1116987273641721900) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 6051207673089068548108) (lf 97318390243469) (lf 97318390243469)) (lf 1728707) (lf 3326235)) (node (node (lf 14161207443) (lf 1035944469373550646) (lf 14161207443) (lf 14161207443)) (node (lf 12148162724) (lf 936859778536783892) (lf 12148162724) (lf 12148162724)) (lf 14967070927) (lf 1035913685262712860)) (node (node (lf 87971467575436) (lf 9150639015030982262860) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 7305793449980110340134) (lf 15235342531) (lf 15235342531)) (lf 1071986469458493610) (lf 7084252369413516525592)) (node (node (lf 1315075282931302404) (lf 6493974564656153624584) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 43985633099844) (lf 8121147495) (lf 1080947480969609240)))) (node (node (node (node (lf 1204357) (lf 9150422815860589019164) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 7305703361494888349704) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7449747535) (lf 17181819070)) (node (node (lf 385031) (lf 9150449850652492824628) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 7305793435686459179020) (lf 12819243183) (lf 12819243183)) (lf 14967005383) (lf 3260721)) (node (node (lf 48929945346069) (lf 9150449853951027707962) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 7674728322658879438870) (lf 105015911211163) (lf 105015911211163)) (lf 15772475619) (lf 119852807667723)) (node (node (lf 10671579287) (lf 1117021358502264928) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 107764488405060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13503521126143666798638) (lf 8043591147639215128600))) (node (node (node (lf 2483134469) (lf 1080949679992864796) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8191246156226359771144) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 3178761)) (node (node (lf 1187857) (lf 9150566944242804670516) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 936833390257324052) (lf 12953460911) (lf 12953460911)) (lf 66526963769369) (lf 3277151)) (node (node (lf 119309428072601) (lf 9150503900445091135552) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325103) (lf 7674728324857902694426) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 1035940071326973963)) (node (node (lf 88521357631641) (lf 7674476113383164837896) (lf 88521357631641) (lf 88521357631641)) (node (lf 7046995977) (lf 8781541999571487998020) (lf 7046995977) (lf 7046995977)) (lf 8855513644349823500462) (lf 8486340027006813945880))) (node (node (node (lf 1237127) (lf 1080958476085542956) (lf 1237127) (lf 1237127)) (node (lf 1053944579064422562) (lf 765688905285664780) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 131955422773392) (lf 3195157)) (node (node (lf 11879456905) (lf 981890277923356726) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 891809487940616212) (lf 3959873587) (lf 3959873587)) (lf 122610245066907) (lf 702645113813434392)) (node (node (lf 981886983952629915) (lf 9150666030031676768320) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1153027620231119024) (lf 7305766425083811184672) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 61030076604459) (lf 136348502524000)) (node (node (lf 11208532131) (lf 7231799291609604079624) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1071965570348154950) (lf 129207314784459) (lf 129207314784459)) (lf 1153054011731607728) (lf 954846690329395224))) (node (node (node (lf 95118293082253) (lf 918833285130797108) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 7305586270103599759372) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1744981) (lf 3277089)) (node (node (lf 29139004497941) (lf 119853210615862) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 114356189265940) (lf 65425170161703) (lf 65425170161703)) (lf 1827023) (lf 918828887084204043)) (node (node (lf 10738704524) (lf 8855419056655101018196) (lf 10738704524) (lf 10738704524)) (node (lf 5167947843) (lf 7969885243834116915238) (lf 5167947843) (lf 5167947843)) (lf 1941739) (lf 702645111196188696)) (node (node (lf 11611185315) (lf 7305631303900850290696) (lf 11611185315) (lf 11611185315)) (lf 114912724082885) (lf 66528373178456) (lf 9150638986443679940632)))) (node (node (node (node (lf 1335431) (lf 8855301932278463594524) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 101164197412872) (lf 12416589991) (lf 12416589991)) (lf 6375989319) (lf 2105593)) (node (node (lf 81605370723245044590002182) (lf 8633995059783214399540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7969885229540465754124) (lf 16040452267) (lf 16040452267)) (lf 118761350283414) (lf 3277119)) (node (node (lf 18143619751945) (lf 9150539925943575281722) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155389082) (lf 891795196571336726) (lf 104466155389082) (lf 104466155389082)) (lf 15772442787) (lf 131948911968267)) (node (node (lf 14966579351) (lf 9150666053121420951658) (lf 14966579351) (lf 14966579351)) (node (lf 4765294601) (lf 972891881070067792) (lf 4765294601) (lf 4765294601)) (lf 16175194347) (lf 8855247886883911794712))) (node (node (node (lf 9463472261) (lf 9150666010240467468316) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 909801898499457032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510223437) (lf 3293449)) (node (node (lf 5435957261) (lf 1116991671688233012) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 936836688792256532) (lf 11879686289) (lf 11879686289)) (lf 16711884953) (lf 3162479)) (node (node (lf 1269787) (lf 8634031095177303195712) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 936833391868379162) (lf 35738356162593) (lf 35738356162593)) (lf 131407143297191) (lf 1117004865827602443)) (node (node (lf 106113677893777) (lf 747672307484491784) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047159817) (lf 8191291225207982391364) (lf 7047159817) (lf 7047159817)) (lf 62129454063665) (lf 7822284261949826400280))) (node (node (node (lf 9739988966106397196292) (lf 7822284272944942678060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 882782497342128140) (lf 24741897609229) (lf 24741897609229)) (lf 5704933443) (lf 3211543)) (node (node (lf 14027202705) (lf 954875276826345526) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 936853181466918932) (lf 12550824099) (lf 12550824099)) (lf 122060489179290) (lf 954846692946640920)) (node (node (lf 18143888236557) (lf 8855392030659290234956) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 7674737335355692335136) (lf 4765294659) (lf 4765294659)) (lf 58830449360938) (lf 1117019160485757030)) (node (node (lf 11476983971) (lf 675614717875765256) (lf 11476983971) (lf 11476983971)) (lf 1053962173398221003) (lf 811091) (lf 9150539907251877609496))) (node (node (node (lf 112710479093893) (lf 1035926877187260468) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 828747003226963980) (lf 3288719403) (lf 3288719403)) (lf 46734747664404) (lf 3211559)) (node (node (lf 46732801122309) (lf 126450683084854) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526425) (lf 7305631311597431685142) (lf 12953526425) (lf 12953526425)) (lf 53332287299617) (lf 1116987273641295883)) (node (node (lf 4228128799) (lf 1080980466318442580) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 7453376411968333201450) (lf 13758931139) (lf 13758931139)) (lf 16175177933) (lf 6641602569237720039448)) (node (node (lf 1482917) (lf 720650714149552136) (lf 1482917) (lf 1482917)) (lf 112713566560397) (lf 141303956054201) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p24515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x342e31b865d0d91342665f805e8c8f01c4323823e9a0f31fc083468980d2096c0e9868886d70dac1b485ec84e301141388405011134160c981ca9a0719740834c85850202f401b82611909340622083ee99ff144c0144cfd88ba33c61bc847a99cb1a0c662cc1902153306340820a997303a40854c6380a2318a344c27f0d1132160328c8498e301946384c6580a2319263dc05118f531e60be8c7898d30a0c6344cb780d632da64ac42309d932261468cc4983b106c64446cd82fa33c2365c05b19c91b260be8cb88d8f05f464a46c580ca3302361c3bb1839017e026805e84170144105407580ca01d211fc069047d0516033814480e3019403843cb80d60f2a1c8c053072108460288210841f0144107410b809e042a083c04f020d04260278108820b013c08243c980d60f22039c06500e51afe22183ee848301a412043cd80d60f32317c6c90c5d19ee364867a8cb31b2432c46498d961922315c6cb0c551af636586be8d5b1b2c35646a18d421b1a35dc6a10d791ae635086ba8d6f1ae436246798d861ada33bc6c30ced18b6366862c8c671b3433c40138c66004a317c62f002518b631680128c5718ac00941b1818201340d84c7581d2013c63a4bf380b22fca10bc059042d0e5e02d8396821f015c0874cfb8086303a5f1c05917c533e61528ca68d131a2411f4cf78b06183267ac057032204a408741b18362017a64dc0c319351a4e14180c7067e0aaa345c6930d1532660c2805105ea3262031c03f00aa03340314cf381ba115a34ecc7f0d3931de2bd82768d631a843584c6398c608e463b4cf181ca044c0824cef83363382676c191016931be63782409803010c6004ceb88661522106c051041933a606a864f80aa018a04fc64f013d339e02882f518f5339606f8ce3884e02d2670c0df19bf10a405a4c7198e201d266ec43501690ade15b80b499b70ae405a4cd981ae02d232dc6c30cb5335e034863099ab19a43514cd389ca128a347c68f036932de1b18cb698f731ec04f4cd181be3332667c6a30d5f1b343574ccd852602d2162c2c50169332e02380869993016414a80b4998b06140338cc4998f0114045468585ea1a12662c0e919870bd43184cc1805a01d265fc63b0d1932f622680b499770a7c12b46538ca6027a65cc04d0232041a65bc55707991926324809e98cb31941064cb3809a32ca65ac63b0d2932ce018805e992b046406082810d09321e0268c5e98d30cfc1574685809a321c35c8685041600340028c68990f013431f8665190d31ee63d820e8d3f1b0c34f46ab8d421aaa638cc95013d192e325809e82870c2c04f8c71028532c614c85d0836332840d84caf8c76191264cc0e9020908f6034823c8d1f31fc33a46478d1e1ae4323426f81a209bc64c4cad83be0a6c12b46518ca2027a611c2d505d11a263448c23055532ae16a831099530b541874ca7885602d2652c057033a043a637c09f18de1a2a651c6cb0d111a063648680994319d431dc6c90c75326e0288c9a993f04640d84631809e18c2330c2d505cd193606e81ca8c63027c32686310cc2042a64ec68b0d260ab264dc02f00bd190e366864298c331841564c99808a021264bc6cd0d1531ee63d8680991701446454c958c921b2c3204c93808e0222648c0bd04c20ab2647c03f02e93236326809e8d4b1b243524c8b83aa0832644c3630721321e02f80030209321603882ab1907190c349c6cd0d25320621280b498fb31f404f46998d32027a63fc6c90cc131f63308c7b8d92193234cc64f1832041231ac6350d311976365865c98db013c6364c79809e00c4060811918bf017c04f8c5f0c6d19b6361866c98ef30941554c758306041233ec6cb0cf919a6366866898e7027c638c66918df1b3432546718ce206ca636c0e918d7027c32686310cc2041a331c6630d861a0a634c10500be197436586368caf1b3432b4c678c6a1a12632c685013e18d43284c6383aa082a630c09f0d22317e365864898bb18842d0861683c707840f185ec98b711142804c5983820b1c1ae4c5780f2103262ac5ef0a9e17da629c14102c9072606e81c898a318943014c4f8c4a1802626c1dd0051312e22e84cc98931194623c4bd090d31160d58342988703cc620c0f10bd930fe18e831f05be094215dc2cd057602d261ec1e7053e094261dc29d049d30e614d825088b3160c1c18406889f113c0538458986f187c3014c35802e00941c54c3383b607641904c31863a0c840ec8c2f853a0942616c499092e03d2604c36d181130ae216836d07c530a66148a41074628d2614cc1d148a0e9c5194c27855a309633e8c238d961a4234dc6cb0d353086311860c983f029c05881c4983b0ee41d08a3898371a9c60cc6c30cc5305e056802883bb076c0ee85ec982b10bc1f14c13886e02d2608c5e7093918263138608981f035402a813500c5073605080a90391071e0e680a3038d303621484569817036c1674c09885a0f6a5ffc36717fd301e2138c0580b60d941cb4c0380aa109c1cb4c0180aa03640314bff87ee10941ed4bfd878a132a5fdc1df049d2fe61e2855c97ef161c3064bf5878a13425f9c53f17c52fc6079817097df03cc0aa4bed8be217ea5f5c46908d600a25f4c5fb0bbb17741734be78552171a5f2c2d7064a0c325f1c1df0536085a5f0c2a904c52f7e220844512d5) (q (ReplayFast.packedGroup 6 0x30dc17e8e330e0a1c6c3898aaf097e016c02c80550a8e12ec73480fb139a26fc309871980ae015473480fb13760bd44e147138e3206b4389471b955e02a425f80a11c66072c056805b00b201544f589ff13f627dc29a89fd0e3639c422b49fd897e02a40508e3303962abc02a89fd00b627dc4ff805913d614d402b89d1094a0bd44f986130a8e141a553c05b00b2015c08c811f154e2aac29a8ab2955f12fc61b82fd097602a40508e330396129402b8e650a0e2d1c7338119023e2acc1d58aae968f02b4050805b00b2015c5a384511c7e2c0c5b08b6516922b0429b811516ce1b6c30982f516b138fe02d805707560edc57f8abd16b6045471f840302ed2d1e02d8059168e2d7c29a8b629ceb03946354e738232047c55645078e9e1b9439881ad0a0d39c602d80590b42151a737c3ab164539b607d89be9cd70cc41ad4e698dbe1d040d6872c9ccf14043714e6580b60164731c50f0a8939861408c649cbf074472ec28f0419396e60b83969cb310d41cb4b47968a0e945a34d598c42356272bc0b1014e04ac0e54e558b56145c2a04e5387fe39461b383da89af135c0ac4e4f898e0512726c18d05220cb265cc1831971392e027818b0ca1392623783730bd9175e14382108bab175430585d69c8f062408543cf879e35d2722ce410bd9390e0d183429c8310c42b1837307b938fe36b86df01fa1b6271ec06f02d538ee2d086149c73176c23e4e3788da136c55884a29c6b064c6e84e338602189a718c50f0a4938be16e82ee9c5b162c286855884ef161c0418276962f139428245e58be614342f24a7b8646185a53acb1714f60f9c53a4b1787d20fac58b4e2b888a1702714c4430a01189e31386029c4f15f43064ab595722ad40af8a5a9c4b03ec1744e2381fa0ba2710c5f10bf1387e1698e1d81ee0ba270dc2d305d1386620e85990d6e194270bc3c50ab138561e2855e9c27117425580fb08f9384625f86058c3e1812707c2390621383611c855a9c170b5c7014e0988da1382703c325068538162548bec9507058c0ae8a828c1312fc30444c98992142c2f24e0384720c320f2c1e503ce17b2700c06904fe1942667c41906c60e4466783cc9bff037c22a4dfd80a207443154dfb883a0d8c29b83909bf30b141f14df780d6106c3244df5851a06346464df3817a031c4d344eb89f613aa6f8c199062e054a6e5c0db1b9537be06d8ded832a02d26f5c29304d637a60ec824e9bcf17bc2fc4ddd80ae37726f2c4b917d9378e251845b08f537861f483e714bd377e1548340823b299c08e8a4c9bbb016c2504ddb886a18526ecc0dd019e29921b7c49106de185429c83969baf12442a04dd58a7e085a6e9c45d17f935266578070839302e401681c908a2056c6a44dd1853a02d26e7c5790ad9196e32d81009b9b03940748a4e9b97064c05a4c6b809e31aa65fccbf0479372612e8dbb83aa08f2345c27f05561a2c11e4ab1885a36ea557caaf156212445554c7d82fa31f40844dc783320c5c14e833a9b8b0c5c61d4dc380de0fd26e0c323046e0c6a6dfc08302ed36f61ba84809b770db41cb4db98afa17626dbc6250c1936d602383ff06ce0e2a6d9c2d305cd181618286049b63119c2434daf88ce12226c8c06500d236426d6c383091136ae25985fa9b5318a416485d29b4f07fc17843698bce149c292804906d20e2a6d2c465090d368e1c1852a9b4309241904d9f8a2215aa6cec3d709b5366e28985249b3314540144cff8c520b241ae47618c5218323a8c1ad0a111cde28a8cfe8e3b1cdc30f87610ea212cc39b861f0ec22fb438e4d97829e0b1623684dc856b0ad41624d958b4e02d26c9c4a50bf5364615482648e6f1cdc3a84d8f854a18626c6c2490ad9362e28885268ebb13c430c47378c1a1cdc2be875c8e6f36242c187369b1301ac0328d8788860fc26c2c06700ca059e0d581669b0711742684d8180a21aa43528c67191a00241064d7f80d610743244d7d819e02d26bdc30b065935e60ca80dd19bd306e0278c1d1836042a6bbc5170ad535d62778d7388da136a6b8c19701d6054a6b7c587081535b626b8bee83630cfc0bf81b09ad7062417a81049a6715dc6994d6982a6055c07984da847f096c0e9823e9acf020c0b94d658a7217b26b1c0af039535862e584569abf06440e5414380d20a240a14c6f80d20a241858c6e99330bd464c8663041535761b5838a9ab7109c1cb4d598b4a18526abc45d0995355609481c29aa715e42b84d518b5e18526a7c5110a4935361a4833a9a9715d42cf856e99db015c6764d4987ca01ca2e6c5cf0b9a18326a3c0b9005a017a6a2c4c30289350e31186169a83068419d4d3f8afe34f6310860c9a770a5c0d08ce09a7315fc3064c138342304a69bc049071533e60ce805719f119ce0d980730c8619ca69ac2810a6616ec2ca4c13854a304a699c5110ae134c632c86449a5f198c1074ca1994206ca323c25d0c8d34b616a830c9a5718dc64d4d2985ae0c3a613c2810a6616ec613820c8ce319243384d039a061952693c65b00253496184833a980b10d46024d1f8326347a691c0410c9d348619d82a50c29347e1a581ca9a3b15ec13a4d1b830603a40834c9d854a337211fc27f193a08fa68ccc19020d345e2bc860c9a2b0c8c1a14d1386120cf419d4d118c76017a687c17b02ba00bc0d84d0d80be) (ReplayFast.packedGroup 6 0x15402d805713b2045c0728183020e197c32b8659136612940ad8101007600e45128a0504e21be609d8da50dbd09c6050827100aa016c01080150c1a0d541118a171b4a1884396838b01061be232cc05500b6015c4ec80e50cb227940c18d03138d196601a805500b6015c4ec80e500b22824054801d02aa05640ad81010caa196432e86451ad6041c510808d062e01c45598a148943129402d80571b62128427285070e8212cc3a349c7806a058408049c597a61832339c1630ce5173e2f384888797016c02a83cb0b9e271c02a89c500aa0e744e74ad79cca130255ec05b00aa2b5455e8a2495ab1bac517839914892af651983af14712ace12e825f142e088c50246eb87461baa4ebc399145d26f64eb839d13bd173e4de83b70b9e2af2554c2f50d8d2a9e08c8ca100bd272631b805e80eb098403a49bf975e0ef45da49bd80b60f2c2e78ae08e9f17fc30646d58afa38c2362c05b1769173e1e5839f07562b9a1e5c0ad0142173c1e586c5074a0eac2288af68d8b015405680a1155211444e543cb8e9e1b542e787651bba26f41d589bd07ca107c05680a100b2015c57b8acf156610041fb840308ae062c5788a6b00d60d8c01680b907960e446fd8afb0b962b6c1408aa718da2b021e5c0b900d6016456780ab0096007c35186a50d5e190c64683cb0d8a0a1c2aa825904a22b524dec05507ca107c05680a901420164025801d139626fc20083f70806115c4e48363139e14d460e86a30d5e0f2426184c7137a055463681768e9f173c02a83a50746273a2e7c05b00aa173c575874f138d2b2e0e8820a955708e45f245cf80b61d946ee86d5015a028402b845107ee2aac574818b0836173c241805b00ae334a2e7c05b015a0284228840314c20194200860d00b6015c5558059159601544e380ad0142115c02585ff0b9e130456b81111d151d9605680a100b201545a3876508ad2d1e02a8e8f168e39c450e4b479d1e0e945a34e8f80aa016c50d8a8195022e62746c5eb0945377636a84e51bb93a2e06182811d13192463586370006017a741c05b00aa322c7414b97972e2ec41df8bb4972f0ed45cb4e8783aa3192645c3a907560e945ed47438a66397a229c2871915100605680a1080215f4229472d8e5a0aa43a14e8583121a12741cc29148e016c02a8c2907422912638c5810c190e3e14081d104c231c403a838f0c8a1a041064e7f947a0fac4db4e7187562e8a5e9c021002a160c1c54b97876e2f4a576caed07760ef45e94aed979a0efc5e8474f877a2bb236ac74f0daa2e5a732c46509112e5e02d8aed0a0e1d5c2a78e648e9f1b5405680a100b239fc1d283ab15ee2b3c22b87071ce21d3c29b8b9715f53a066858cb29cff015402c89bf0daa273c29a8e659cca1d3a36ac4470daa140273ec6a70d4a30646468007020d1b5628386d48dd70e7451446e58dd6315473286e49cf7143c2934e798bce127a73bcd7f0c6d39b614686849cd3115c3838c6d8ec22e4a553c04b154e05f462f4b978b9218325c9c0a9014231b2595cb2b076e0e7c5cd4b2b97260eac5cb47658b9a08ca223c05b00aa1d942238a1b15030ef45cd46e782c61b9a368c6d11656058454446d182c605745404447888e1b441de876500b6015c7348115163d39a63b286d1077a2af602d8aec946f016c02b8aff022a2af2223c6d10eca111c51b83bd0776016c02b8b1f17a62bb409b802f01ca34345b04e6781ca343251bc3bd0776141c51b4dad88ca36b251bc5fd0dd51b4628386d10dab129425984a71b4a1d1a368c445087e1d9402a805b146e1b4421d8447146a399c0888137138e27dc02a805b00ae27640be80e500b22824635828f051a28ec3098a208da31b4469f86d49ccf016c3b2805500b2282402b89d90876111c05480a11cce27dc0e281cb069628840c482f5051a32244f2816d1366271c03280e50c61399e283805b0eca015451a84c100ae276421f8a39075e28944e3811307061b7271fc587010610323b2c44519ca0e8c1d085070bfa1d92698c1d11cc133963108e2698db04dc0e546d9815a008436c4bd5830631b25b3c45d08f526964d289a702c227824d2c16302ba2692373c0731a62040236cc57f0aea0f72283ce330a0e1b6405480a10222072c37386db0dd2044c5544b4780b6015450d83a3143d2aa602d8055139e0e8c4e346e980b6015c02a89df07462762373c05b00ae0ef41d28b1f02322d8236dc05b00aa27fc1d189f68db32d1c18289cd168e17fc2838aa908721ba45578e710ba2167c37386e5097613c436f86e108ba0bf436c86db16cb0b4c2f24b478a0e27343018625097e1ba257ec57d0a492abe37186e9087e15fc36e4aa980b601545548bd5077a28da554c3a5074629224fec5850c19275607d84808dd31b8c22286e8841332cc31b82090c91141e28389cd8c3e18024e1c11313a926ee4dd8119023e2aa24ddcab9022a2bf2398cce504211c6e4ed811313951c66383860c8e2715dc1ee4707815a028422b857f08a1141e25284bf0a0e399a382c14f02e1141e38d8aaf186e38cc17e84bf094a016c02c80550e261c140d687070e6212ec73489c30e3203ec28389cd0c26151a398c05900ae01544e98113137d1c1661b8e330e362abc17e84bf00b2015438289bb0e6212ec7348e6d1387016c02a8e6901f6271c29a89ce9377))) (q (ReplayFast.packedGroup 6 0xd840e48b8f077e2e420e4c361022e0f2c01d81c900b602b405083fb08a22bb20e4c6c501ca045405680a90142016c02c8aed0da2195c1df8b79193618dc31c865d0c8635ac5d5834b0391195e08a80ad0152028402d805916ee195c64d834b0c72190c0e446d39b620e2a368caa1077e2a7a362c05b00ae2c741df8b1e86c30f2c01d81170cb212841b081150d8a0d2c5c946c586c2016c02c86c516f22f445c88bab0502031474246c580b601641de8b75171a2e9c14080c31d090d8602d805706c119d615483468cb302b40508e688caf030c02d805900ae2c745bb8ba905023a12316c9bf07620edc5e846058446149a250c05b09422bb42e6c0ad0142173422b44a186a62e4a1fdcaed08062e5a08bc03b0796016c08b8b5309422d3c1fd860516c2016c05680a1077a11445af460580b618145b043fb80b6015c57f80e500b22d1451b802f0096008400a8a8900ca02e432c83fb0c8a01cc1f28223168232cc0e886390c5a195c1bb810116b611dc1c543fb80b62a2405c8a3707f5196602d8a890172015c57f8059168a28dc017815b0da219645ab81891cd9196600e80a902a60c2402d8df11696196412f82231681196602c805b168a075414380b91a1208f2250c3cb00b6015c08b8aff01ca01645a2803b146e02a400e8c9b050218dc651865d1ad62d5c250815b0cb22a243688df102a62d2c1848dc88cb30f2c01d811700b612840ad805715fe039451b8059168a326c31b865d1ad618fc31a82810186028400a808504b20d0c1554605877a0edc5af840316b5128602d805715fe039451b8059168a326c31c86570c86030c017810108ee12845af860516b60edc5b0460580b6008400a838b07ca100c0398a888943016c1de8b6086c32c6c1de8b1e84df03943024117822e10f401d83bd04de0f2c060802f06c2016c02b8b1e822f045c01d83cb00ae016c58d80e5023e111e060802f1a1909be08b803b0796047c06080a90142016c02c8057003a00540ad816302ba111c5ba8b1b153a2cec0be808502a6096418484a104de09b45b58b81196607441438cbe8943007405481530612015c02d8b1b00b22dd45c6865919361a1431b8ba7194637c46dd8b80888f00ec02d8057077a2c7c01d83bd00b601645bc83cb02b600ec1de84a102c6016c2238aa08c0b342c64d4447815200740aa803b0796028400a8087010a1814137826d077a0ec402d86d30d8a0ffc33a8b6d170601ac22346c5877a0ec436246d380b61054208867507fe13645d9467580b62f2a302c17d003a02a40a983bd023e030402d86590da619d4302841117951b4e32c80a1002a021c054801d02aa0ec402d83ff09b22ecc27e84150da6181233ac06900d62dfc18b86851749196602d801d05020a341438b871be22df2302c17d023e0304017804b18bd12860ae805b1679111e1438c7886c305f455341b3887a1bb208bc11702fa00ec1e5805700b6047c060802f015a028422883e5163e0edc589805f080618e453b86430275045e01d83cb015a0284228870708ae06cc08b836087f700bc688436187ca047c060802f00b6012c30685cd0b920d841db805f0c6e18e4321813b15222a8c54b828107ee35fc54d4361823e00bc5508b91027632bc64d4117815a028422b870708a2100c1fd811f018200bc02d804b0c1a17342e48117051e0d841db8bad1cee017a1b0c28f023e030402d804b17962e446bf8d2a836702b405084510076016c1e5805903662a3c2018b6f076e2de20d9c05700b6016458480e5015a028422883e5005e04ec3228c7f0d91045e5db83b717ad00ee02a805b00ae27641e58a1b022e27dc0be80e50226041c63f86750cca18d432f803b1466032421e81b302b6058c1b089b2887b13f422343618192015402d805713b205f40728113020e199431a8c1900b22824050804b002a021412c8361142a18141368445087a285c3698281013d0d86064805500b6015c4ec817d01ca044c0838c7f0cea197c64b8059141202a400e8069050e0754635823d08760c240d9815302ba279201dc05500b627dc05680a108a21c1c22b85b909420d8401a803b1366100c512436187ca190c02a805b00ae276407280591412012c09d89b3080628941fd8605146228541b084788c0b028400a808504b2016402d8055141209b450b8281018e0ab209dc163027512861f2864300aa016c02b89d913ee039402c8a090156012c00f815b1b7e09c44d9840307f62894518803b06c211e450a8d4f04a111e603481d50c5909c601a813b817601ca08bc05b00aa045c51a805713b203945c9835502761c64519413b9726015402d805713b20d2c510818900b228241a98a1705020bd409d80cb04e218c4644806513ca05b44d9427180aa016c21d8411087a28c43aa86d918d904ee09b80a90142071208bc05500b609c423b84a708f22894250860500aa016c02b89d9022e129409d86e28c0b2f4c39644a184e211dc02d805508f228945e984ad094e12840bb84a50c1a0d5405480a1039618143ab44a1804200541c5805b00aa100c3618a3284e3015402d805713b2045c25280a9003a128432c89b304e227940aa816d0df109c602a805b00ae276408b84a10cb226cc050801504e2021c04286d70b0e1cb6306835503991b5e02a805b00ae276408b84a513ee04ec0ae86d684e3) (q (ReplayFast.packedGroup 6 0x3252368c0531839195e0cd86568d9f0a8c6ea42f985f2369a366c2d906351b162bb8d9e871f066c1c746098c4238ea181c3030c111b0e0cd8d6c8d5b159461e46a38c3e185a33dc29b17f501962bb80648ce7182c30a46678bbe134232cc14f09bd195626e85eb064115760338069195501962ae80650afa1d8a032c55d0afa0192322c42908a118ae14f80b48b9714342af40658b96161437e806b00ca01a413383f30abe07a41ba850b0a51175e01382168abb15742e58d890aee1d4a2aec5cb0aba16146c486fa8b9b375c300455d80d601a42ae806b00ca01a413285bd07e1172e305806b00ca01a42bb85850afa160c39c873b0dee15742af85890bc2185c132832305521cac70183310e451726198861689af17a42a244a18a2215dc2934479823239b20d8c11f005e06c223bc25b0d2510f6218829f0ace16da200c1d50bad0ffe27882c487fb0e9431643c9879230a21fdc32104d630c21e5c3c9148a1b0c52343c999162bb20e4c02d03910e3e07984d6871b198c084436183a20a34105427188ce1372137c5ed06d6081e28d8028839b077c61c41c98172352402f41b381d6329209dc5790a3a0f542b5410183ae085a072c24904e900ee0de862306b100d629b8e5c802b015c01d8015006a03941d483ab1649039602b805513ba0e9c4ef403580ae015400a87650076040401a89d10cb2039201ac3ab00ae00d432c8b028203015c00a803b0796068c08083a5075604ec0bb8b2300ae02b4050805b00b21c1c22b860d0b9229f45858b270a8e058c29b86ee82770e7c1d58057006a072458c41018796005402b80550202268c0b181a3007602b405081770366276c383845700aa015c02c89d300b618342e489df0a8e14d4377410180aa005402b803b01ca015402b81c91379039637489da8097191433d81ee806b015c1d28e6e802b00ec01a839f074a0eac00a8bc109421d9432c8101079600d408a86cf00760eac1cf80150942039405680a100b2115c73284c10a0e2d745b9818b083e03041378c6b17160a3c2e58bc6806b005408084a10eca00ec56b80550bfe1c6456a4015802a0404250876500760f2c05680a100aa00d40258115039a04ec25d820704e227ec1c1845084e3016402a8659141a14d43af85510eb615f46364207822a039402d805900aa14bc2a382710c1a100410389fb147a10641b1805900aa28345c9834b0722288c353818905ea3312138c0ad0142015413889fb0b92115a0e6c055148a19644ff404b8942012c25d84a100960dd408084a500b6015c36f850709ca378a025c1010942129437240358202128425283cb02261b9425087650bfe12ec4e2401582020f2c00a81130d89005601d83a3074a12843b280350db6028402a801504e2012c3068585011226e2025c0550c1a10144dc40358076040425083cb0eca00d41b0838d172609c41a9860d155e02fc1d183a500b201540258523141e28fc50c8a0707d207321c6c3a50db50d8610384a100761d941d2860d0db609c61aa8b92840f02b401083fd0e2507360e8828100ea0e3c3228103198104ee5e9874f0981040601d83cb0eca12841c683fb039a04041d18137094a12fc36d843d0bfa1d5a080c1370222039402c80550096008400a827100ca00d409d8a3d141a27ec20c836302fa058c05d836107ca0e2c23b81011cea195432e862b040e1b3209dc27106ea04dc08886e307ca173401a84a501ca016402a83ff13d6282c05d813b08320d8c37386410d5a2d9c1e443ff806a01b4072805506c227bc4fc8df3050210641b183ff030606244f089f308f21a8c1c8853513fd11e602a804b003a190c23c807313da056c6f843ff80960d8401a806d00ca039402a801d0d321b4417a864308f227cc03989ed02b637c44d24361806a03941b04271826e0444072805900aa09c40e489b5134e26ac03584190b9a1b5c4d74271826e0444072805900aa28f450689fb08320d8c0be81070cce1aac1c88535148907361fd84a1004200540e684bd0715073625083fb04e20e343b2813702220f2c072805507ca0ffc36c867313f605f40e64673879600d41c684a10eca04dc08880bf0db605f421e86728db30e3401d8055136e0e8c4dc46d78502111a32bc4d902a909c61fb86e2839b058c0e68270888f05f432b43fb87f6111a368c65f020d111e55e838d89421d9409b803b073e0eac3688447071a07245ae438d888e00ec1d584a10eca04dc02c8b49088e00ec1e5802f09421d9407286d7075604dc0888a8d071a088c5a146d7888e1b442508765026e00ec1e586d70172030c54246d78dc60f9409b8111015a028436c86d70b72115a371c0ad0142114236cc3ab16a11b5e1d58c9b050218fc31a82ad151a09640728c9b0c6e19746b586390c860eac017801f00e609740b08b2f16b237145a644478796044422346d180760f2c2508765026e044422383a507562d8a1c6c1d100ca02e465986370cba19f46fe8107071a0264106444781ca111a362c43d0dc5195e0638c6a894300ec74183fb815a028422b87071a790d860be813b039b341c32241c9815a02842018450822f062c083403b80b600ec0e48b2b00760f2c02b805b03922c3c08a8117005e02b40508b9b077a2e64200845108ae0f942018a930172017c31c864300e6056c3b081cc8393045c01d805b0942) (ReplayFast.packedGroup 6 0xdee0738c1d19362fb443c437799fa22c2073c02101cd07ae17f803a81cf3074073837706f6199c47e89910e961d344358967094e0de421f847b0902142428083ef08be118407f8181078613b40f586b48ccf2bfc33341eb8c5e07ac6d9466788ba25bc47484a705a62d9c2f2837512da143c5b5437b86f612a41bc8cc086f712a41bd8bed11c10dee2548bed16ce213c1ba8c5511ca1b5447384450aa22f9c2808bfb11a50dde1bb896b194226344cb8b6506f22ff45c984e50c110dde2568d0681cf30745bf885111ea25e44c2874510ce1d244b082d3087e0f141f783f106f60ddc46f84b505d20b9c0f5825f0cce039c69386e891bf25e44b08985078a0fc403688f50a12068c6d9825f0cce04fc0b7485191be21444fc88ea90a312cc5f688f110a20f1421f8c5507de1404477837509ca1b544d588f311aa0aa45b948df93f2237a5bfc95b130223b44b9897d0be20f142fd8b7f0bf1341e5f688e319fa23da5bfc3b316fd30c66578c3116820064013838b0a51340e0b88175019e0222680c45d17e9269e4d382510032009c1c54cdb808608ba662c95b12e625f41e28666926b0de449a4cc18bf6176c23d4cbf995e30c42934c33878a0fba5e9c2010a592c7628a851317a5015e2788d96804300841ff8cb7002a32bc2c185250a4e0dfc6198bd28043053c67b8583196e00841bf8057002a2c745e94b45895e3252055c4b312f5015e2f385e90a2a143c02b80ab0c220c6a010c14f196e160c6728021168a366c5e9475b8b0601fc3ad4cb78b06006c03f838714152d96482899519422d944cb4cb1894e2412657c5e90a2a2d02652c4b3127532864c6845d1301326e64d88bf094e22ba64dc4b3095a229a64cc4ad11d932563f884a70fbd015e0a58b971cb6015c5e94c5785be0c6a055c0ab17a502b606e8c5680430284056802108ae101a645cbed10f531f61ef842f08622d32637c2d903fe0bba636c50d0b16156a634c5510a9a2312055c0ab04a130fe5db831d187b064c0b84c398aa2231a617c551117930a625d89cc983b39941c4838108ca2e5c00a8bd298370b7c18e4bfb89ca26aa5ebc4650bd92f4e16f802902962d025c9cb9313190b7e16f82e1005127be61583df13de128a5e5c33106b12f1e2228be6976f05c40ba80cf03952ed619186189417282c20548d985260942429c90310a6377c46c4bb38c460cc461f831f175b0a7c30b4bab8c16185a356c31b0d5a17b25d4c8f717ea238a5d3c383174b0d9c1ee4b9785be14542f64b93933225ac1e28d0097230f1453b4b8f8aa217f25c6c4b50ea12e2e0df835a970f15f46db4b83863e04fc5fa4b81950a14a257dcafb05cd2dfe1dc83ee96fb04fc2684b7980da05d2303c4bf0c0d2dde1a381a302e12dd62c485c496e715442e34b6f8a9a171a5b6c2a915cd2dae6d981e90a512d6615485c496af2a2430e4b538a1e14a2137c02905be09ba5a8c4430df92d3e13082ec969b187c30a4b2587062d2c2f38b2496970e0c5a4c5830a492d1e25985fc968b14542924b438976313a5a0c321185e0c7259ec57f0ec12cbe21f8500965712942fb4b278bd20c6a592cd9309092c7e28a8b1d83ea149a58dc51503ee149a0b2c0f702c92c6603781669627160469e4b0f809212224e7c57d139d2a6e2be8a9a934f269c1284b0b854e2a9a584c57f1b6d2c0e0de8176934f14544d34aff86f2129c5b34afb85a20c6a578c4a513992bb616585d890ff17bc43f4ae98a5a149c1c38d9895cf06ac1a34ae19962176256ac1e90a4d2af625f860095670b2c05a4aaf80f205d2553c1a3068d2a8e5f6887e95430b2c66d4a9f8356069c3cc4a9d9c3623a243bcbed10ed2a6e31285d080af015c2514a9785a62a12549c2a704e92a462c48614951f386c4824a8d858228821a2c2a706892a261918340950b07a41734a7d939e0f72389c06d04f511fe389847e94ef10fc1f74a37835610fc2844a3186da10b41ee4a238bd60c72510c1fd04e91d3e1b3874e943304fc2674a17833a128a50ac321141b0c6c0cc815493a7029405389d294170f8c212840c940f06a42844a05870a12224fcc4b317d927ce30f861893df02c408749ed827e32aa010c02113d906de0db80b493db02b41f149eb917a381444149e5829605d24f0c37508f5277e311861493bb0c8c30e49db828232aa4ecc0fd1845199e333855e939f0dcc4e749d384ae009c1f149d1832e03ac0aa49cf86ce1492455c8ab0952271e5f6888093570cc44d549c5835605aa4dfc45d08fd1cee15e873a937b2f8c11649b9821e128a4dbc02905c20f2e23885ec87930f241e549b381fa03ec3b7449b894a126a4d5c6230c31269e0ec852a934b03f470d49a381fa11f23bbc3870ecb080c2954763907e03f44c3475f831e02d23adc38708191d5e0278c7c8eab03ec07e87768ea703f4176474f83fa14aa3a3c1fd0a591d060fe85268e7707f413d473981fa1202396c1ab0e5711142844723835a1da238cc47d0e27178c1744707895212ac3d046fd8356142237dc4b70bf9191e05e8646828706140a146f9830a31ba37bc0511be913ae20a84ea8ddf062c60d46ed851235ea375c28d19310ff621c83fc81cb15ec07246e981ce271a03ac03700e91b9e1d586ea8dcb061c72746e3852e372a36fc11f1a1d1b6e0638c688db3106465b46d7831a)))) (q (q (ReplayFast.packedGroup 6 0x3446341863d00be00141064d0f80ce2f52626c04118992d3e5a7834685670b0c15980b49a1b363c30a4d0b83fa39ea2dac5b50c2d31762be85a18b423172684c0dd194d341e2d28d949a030d5c67fc2991bdd33f619a833301693376023816e8a9315b433d854899a701e42044cc5819a022265fc51307021492658c52d0a4e144c1c54caf8afa2f4e1c48bd2994b19a431c4ca189b613846ba819b01692dfe16f8b7e92e72ea44b949ef871227ba5bfcbeb16fe00a260dc0a51ac527c60c78158938700a40a58c1a9383229c5b388b0937726ec4f889c31381326612d834088d30e0423484888b3b16742b64c958cf6150a645c57d0a4d1d3e0a6874e939f273c1ee4c3185260a642b643f381460fca60ec0490a49305e0cb80eb021d2ff60cc815897f708e46554bf586ce00a25dac4b3095a24725b5cb6b10992eb61b883da975312cc64c4b9388660e5a5c5c47101e92e0623a814d1702213c2704b8189b613741ee814d182d05260a484dc96ff269c0a580f502e204ac61f4ab38bb22acc2e94b77923e19844574b7385aa380a5b5c8890472232250dc3a3077a286a5b2c527168b17a417749ef870227ba58ec86f094e219a559c42b08a12a460288e8a92bf257c5db4a19968a325425a898093df38bc17782db0051269e5f5848692e732c447a496592ca250c253895092cb12b46524963814e02c40e541b7837606da4afc19502e11d06288857b0e812576076849e8df3075437c495b8882171a3a7c47509b91956288857b049215b432a874f0af6092404181fd04f119560a786550c260c7a3a7c2490a2215ec2b8856d08621d3c1ed495989721e521fcc3f90c1924060a784e091e30ce40a3831c91c70cdc5d6831a91a714342ad46dd8dba27ba374c1bd11a514662f682078a32081a28dc51b0dd123862728a9091a70bfc67f46099c4223b22d0c6210b4218242e98d3b0ba122ce2728c4a914b13dc30a489b89ca22662c4861c90ef36cc47a4849971602d2422c13f02e1210e25d86009083110c28447d581f60bb23e8c61f0d461f2e21b86188f07016c66e474b98921e7227dc61f096a133e0d6850309ca345430c44c589f60fba073c0fb1c35008602b80e719ee187c637802081cf339407343f381621142073cc1d07e631bc3a584c5117622c444e88a7117a117426783030f3212bc07344cf908e187c44882a90f05131671984c5113e2124463889508862d642c489cd169a12943a244c58f962294456889908860f14446884305521afc3e885c70766133c26285008f97187c3e5889b108a22d4447844316b216242c58b4d1166173628785cc8f971f2c57f888b10820aa461b8305068e06b43c947d196b22ff42c484e516991f2e57f88a08f7b0a7c6a1478397fa13945da83408e6b16245ac46e188de17b236ec42f07bd0fce172874b1c66015c3a5861f19ee0fcc60e8c37139a1b7437087348e930c8c4f94735894a1f2c3de843f0a1214040d684e513e60c8c1a083050fce0aa43c346e18c3e33dc370861f19ee30dc4e68749027e133c39a84a50faa1174625847d09ca03ec4f9832306820c143c182a90fa11d266578c3105a21d22429cd030fdb011c0ba47d592be11145c683050f911b864e684a5186e1fb447884a50dc22d9c1bc87ec8dc3257421f8b8d060a1f6a36ec8e30e9630741f9861f19ee21dc0a3814b0dba273425286e10f9724e449a848101f612fc3e046e18afa0da461b87bd0afa27342528c37060a043c3e5837908f612042f180fb05ce1b840f4843f10a614b473d8501180e334a3e5c7d5087e2e323dec95911c20b4c17480fb060a1f2a36ec877027e273430f8cf7099e1b7439ac8d3126612fc1698e250f79133e1e28bf5099e177c27285590b122d3236ec877028e15f44e684a5186e187c67b83050e6a11745b3847d06ea03ec5e985250dba2c7239acc37060a1cd43e4885308722e32471c74b07e6187c67b89cd094a30dc471894912ca10fc28481ad060a1f92471c74b183a0fcc30f8cf7139a21dc0a387ed139a129447188f199fa24fa471cc37002a2734252830510a610e428481ad19fa1f6a429c57d0c3e2a6c2ec8ae10b4a2aca3f6c4a512ba117425f847d01f61f3a2a2ce7b0c060124287838b06ca086c2a2474d8552170a1f9c74b1c661d2c1f9874d00ae187c67b89cd094a30dc60e87ed05a60ba417381e910a603ec4718b6516ce34041ba813f195e14a2471c3050f99214e432895b127625fc4b982a9078a0d0419189f309ca28645bb47ed91da238c47b885308ba0c8c5fe84e513e51d363a58c37183a25f448082d305d203ec18287ec87e71d2c4e684a5186e187c67b8c1d0afa1d3443b813f134e23c44b182d305d20b9c0f4852d06ea0fcc07d8b6716cb0c143f043f390ca25cc66283c504be0fca4b1c8ed1752117447b48f192b6238c4788962934f25f4480898911e336cc5b381e906ea14b246fc13702e123666d9890290ef32bc2be8cbf0a4e0b44542485195aa2f823a6c14f0afa365c3a685eb09c2273c427c42f07b91d36190831d053a269a3a5c05700411d266818175008e2e023a2c4e50a011ba610985448dab076446c46b58afa39ea333c4e50c290dee2be852c86ef06b41a340e786ee2272010c02101ce307464d837b114622bc67e88b686f7039c0108c1d19360dec6458cfd10ed) (q (ReplayFast.packedGroup 6 0x46476ec10f1499344e13f825b0556344c11e4edb94c235361d58a6a871f016c1c749d39a9a296a208ca5b0436294a1c7c317071e10cc0d08dd10822298c26c89d302b215a46204411886606846e884111daf124453344ff8aaa095a208c0b7009e1044035809f0cee046c27f81b5067a371a769c28f01b23b4c530842703da3b5c76cc53314d507b602a867f0d06325c3198c190212041c17a800301d2373452d8a5d044e06646e88a53016a295c14b81ed14b13b5e72f8ed59d62294a769c0d9051e14dc3548dfb06be298c52f842507ee1142354c6a70d52306463381071da300341064cd980aa3362094c12914b53346140828714b2334452b4eb982fa3ae2767c49314cd3b360978a669d9714d45354ec98732376266fc41f19be29a2099c13314b53b1e52c8ec58452296a761c53504193b061d18a6a87330e941d083991342299c67d8a5e9d7f096c1564ebd873a297a743c0691d0d3aee52b8dc7149d3ae62498a4c9d670e947594ba587ee2e9275bc05501b2304a66fc41319be29922cac5bb0a660a045a0806900ce002452b8a4f184e083418b829d04b21a1c12986a10aaa16525a0c28100a231943288c61039e075435b825914ae16546e28c3b0aaa0c4c5a04eb5885a016c2dd85330502374452b81d508a6309c343825b0d42294c2ca855514620fdc52f83b71d672684758c22714b53abe5268ead893229a2342ca4d023a1a12755cc3f14b53aa635b85989d4f086c52d4ea589263a8e5338ea1874e29aa74fc3a914cd30fe0bc8e9f14a233d409480ed01d6293c0c28a5d0696347c052833b187e071a74fc17b0302293c5348c17025a04c424c89a114ce0ea45304d01806a2982360c291082e0e5c24c84950a5e29a4533818d0b3213ac33c86c086bf14dc1af8421072107b60e9825b03da32a411e4c9f80ee05da583cb0714560e945de4b0787320e7c5204a19943212b425c84b30fad175e29f82a3086a175c1cb4ab588ca34020b1c163156929ce24785ec94df030464f425d84ba097c12d8a7284bb29bc12e8b069c2f250c41080fd112d37863108d0a95df378457243eb9c2e2bbc1f58a649c2f0fb41f38a62904f066407a48058642066418d47798ef2209c07d8804953717b4189857082a703c40a949d7874a275a283c59f15362d34272850699ab143470b4ac58d6a085c1174a3b950a39ea39dc5850e75280e12f825d158926be0f482728c5b0eac31649ad8a6a28ea4d4c9ad140626a412d89ae9407097412f8a029427096c52c4a018da2335437249ad935a28041308a128f9b145c3e64ae98b062ba274ec027004a0b8a74dc5811b6d349e1c185cf1a4d3a66288802504920b8469e8d33064210c40a883da8ecb16141c4876481cb0924072808784f2034404341f78a2a07dc6934e9789e2185274ac7f108861f4a749c0d51a453a463c687a501fa1daa424c2b31091332e0e882810419100e2018cca9d1f036c13d4e8b83b22fd2742c4f71ab13a0e41c80fd130139f615c85d29cef20ac07d88089ceb169c2e94d019cb2128a54dc5750b3e2a6a594c57d1537187c54d8b290ba51f460ca89aa8d470cc43e889f30d46188c6808bca9ce3145c2d4856c95270c945f28341046e2a4a737c61f0c19396e19283409c9f07941284a7b8b1229ea4adc24506411f362d485408f8700542d047898f12160c73d81e903fe1e646d987a88f13005462e87ef0f9a143c2208e3b0f12256c2a887f10b9a38cc2c48b590f85256e72787cd002a31744ad87ee9c9f396c00a8c5d0fde143c72787c31c6615443f84e6996a639761ba83f49cb7143c00a8c5d0fde393c3e18e330fe238843d44e4f85521e2471dc1fd1c5f161429345cd8c3e17345a64e198706121267fc43719fd38162d48b4c8cb30f5c32c4d0b89f21862662c5a90a85324e30684050b0a324a00fc027003e006462b42ab855632ca594cb4d1a761a8a01fc03f198929fe2c28d0a8caf15ec124831f063617a407886570ae1167628b859c82c7058c5948a7e9bfb160c296416382c629fa6fac28d041d37ce2b382508f971f2c2db4a878c4633f430c4a7f950e057453f4b2982c22ca2025c03704c2012c03a4def83ca093a6b4c199062e35a26f1c4c302a932d60f28c3a855732d41554ba5884a2e92347c06f0f151a2e0e9825b0d151a2652c8a530d12295a082c17d0d1e04126eec11314b5375e2c28524903b20d43bc81ad103937565db819102e1372e06a81ca9b93002c6ddc01118c9213e1b3884e9b5315f46d44d8f8aee363a270c3d709c1368e10a80b486e7179c26e84e106e6213a6cfc42f07b534b611b8d2c9b37010c3274d09863e0d6c0c78d089b3318a41ad4bf580922fd26b9c4f11ae51d264e684a50a0613943a483428497092c12180209b2f063c06e8c8099bf036402a81a119bd079e129824f03ce15aa6cac3510c19364e0c5810a8c8b03643224d8f8a2215b26c6c59f0ba535fe22185049af7167c2b64d758a2e34f2511c14f144535be2b383dc98e331c40104d6d873e2f026b5c46d09e2128a6b1c23704e9352669e8249164d34f62bd8d8c8ddb06143764bcb8c462f2a2cec5750b3934ae0418d6e8eef161c3bb47478b0a1d1a693c5831b4501d605e80749a1b187c6864b1b8b0a2c6a104c0510411318e0358e188d33013c34c423b8476318a68ac04f1cf9) (ReplayFast.packedGroup 6 0x373414682f500ce04e434c843b020904e60648a69033e293410c89a10266294409c8a6102363b5a064c2191342001453280a3019204443278043032f297c1d78a6a819300145328219134204cc52884fd082a03140578a5500a205e40648a4d033a065c52e8a4f051a019c04f867703da06d2064c00514ca105410c89a102662944062813914c202bc52a82910332297414682f5019214bc5588a6300d61d5a148c219134202bc52a829105023b1a148ca4f000a299420a80c51a1d08660028a6503e30ef45354105820a07b619f8ec6819302bc52a800514ca03140648179051a339a064c00514ca03140578a5500ce024c5278197033229341088a5c818b03140648218832304cc5284139800a00f67608a64800b00f452c80051d8a268201ec0b1014600f422b412585ea0d82054c1ed149900f600289a11d6216e41538a6b000a2684057822d007a300409c86b514ce301c1d38a60807b02bc52a8a5303a20a9c1168005134204cc52880c7050229ac0518a5f007a0e741d98a6114ce04e4327801b180614bc106867f0d0e1a0431986bb0d2a07c42a982af05ca17d419e830680bb3064364400594d602bc52a80a9018229440c8818f032629345278a5d05ea017435386eb0cca30640028c670c7a31d42978df480bb02a40618a590162028c02e8d6114d902a675980af14aa0a44534863b02f20fcc531806b015204944e48a5d0dee1a046748495149933a614682f50416003431849c9832606745288119149902a61f98a6300d602bc52a829114d218ec0bc80a9139229b41df8a6719d20edc659805f14be294c015800506ca301c247852f0a7217b46328e6105be0a1c52c8deb14ad33a60578a5500a205e405880a30c6e37dc1408d6114b11a4e1db8a5e8d23079412b463b81220a44534841b14c60fce1db8a5f07ee0fca148c0af14aa05e40cf81a1032a29341488a5c88f3095c1f183091a890a4623c8a50815f02bc1488a510266268402e8a6d14d60ef453283b70756297c530853f180d0a4614880af023204945268ce914d502be77380af0507031c061821994a204cc4d040af9a4605e40578a5b0442086c4d08a6b14a6013410c86910c7e29a431a8d3514ba0a0c6fb8a630c7629340c88a51067e11dc3498ced14ae096453681df1be518ee52d82211a6a29ac3488a691a46197431d8a51031e373408b4d359a4619740bc819d033229346e681069a4718dc10c829099db0a1469a421994d63b9c05780c319660efc1d58a5314ce2984080853f14da125410c8a4c98eb017c06283b70756299452f8c0714c11a9e0c8818f149a31d452746918342065431d8a50841f19e4353412594ce0474092819114a10176107805d14d5083e2118ebf14d2067c08e405d80ba295414785330d22293408c8a51031e06540c98dcd14d2297417a820f0d0630646c94691832229440928ce914cd0176026805d02f208646768d23149a29740cb8191149e294403380c10c92296c3488e5e9d7f10842118a611d6b12445344ce98756125453042198432064c5288eb502320a4650989a08433284c4d0821900ce293c0c78a5102323afa10cc9a114ba0a4410c811914b6294410f819514b229ac53480c30b76108c72586b707560edc1de859914c2297c532852f180d08664d08a5d05223afc528818f032a293c53484231dd200c4529821919d2030c52c4ee9832a29a42118291009e05e462f80c31dcf3aa452c4ebf8c7629aa75aca13034229a42118199149e26840608ced1a1d18ee754863b14da2964155c9a114ba0cfc14180c11d4e294c155825b14ae2fcc759c3ab14c118ee4d080c114ba3aa452c85bb0db61a54753863b1966294a754c21f14b5397e10f8a59067e34d62dd82ae99d3019c0bc8c8799d2321a691c193033a06645288a4d149e030408c8d0e99db02c405180a91342023c1458291050a295c52e8a591c6a06740cc8a51149a373408c82191d02294a4e4c04d051e14cc6328649000a272264ec05b016a374413e82a1052e295c52a8a5903aa327410680c30d0e1a841de8d3514ca155c75a8a6299d300c42084acb81b633b2099c1331427088452d413381aa2954674813314ce04d472f8a611596303c6918a57003600ac52981d51425397e0998a6719f6297c1ce8a6a826729ac09983b314bd284e72c852f08a619fc3198a5b03de08a45094ce99cbe04ce099804319d1397e5358a5f1cbe3a4e1d98a669cbf29b47548a6b14aa14cc09a8e9314a6397c34386bb0aa617d456b4e93826a3a4a754ca6b0b763b1a697cd2f021132e61db839706ca297a565c43501aa015471a829f14ba02d4676828d031e293452782f5197219946338acb1da9327629a853314c2327453646c186160512065ca6d0b7a105c065852f04fa02cc3608a4d009e06241088a550536295c7548e008423062402782f50e6232343188681001a0842398c00700121cc2612c5bd019609f4150829d14aa295c7598a5308a6309475f46c187261b02772c06903aa3982771c27d052a0a5c52a8a5d03aa3b8617a82110cc632e22ceca6d0166029420b8421084610745328a6114d2298c770859d08ad3b862788c2a80a701a429f8a6100a629ac05b80a70146029477089a101b2035466c8a6514a2296420985bf04fe096c630818114d23ae41d08a669dc314fc76d4edf8222))) (q (ReplayFast.packedGroup 6 0x65c04f40c78ac60e9a04ec08f14aa031c04e8a5703aa103c0758a4f00ce014c0958a61086610d45348a6d030e3b64632412b807a031c04e8a57081e029c0c28a5d011e29540758a4f00a6109c67c842914c229b45348537030e3a1a063c18514ba023c07580ef000a03141478a65084e10a42128a6109c6031c4d080c301822964528834d02563a7a063ca4f018a29942128a63085229a4263842714da04cc0b78547026629440638a5914aa0314532842714c214dc41781a5044a1f8c0058a52813b3aac00b809d085a10945308a65014e0e941d089a11d9a193a04ec0eb149e019c029840f011e2954028809f0cda194c358809d01c6008c53186c504ae0c243728a6908663a94530409d881e038c0118435086e10c45308a6914c6131c3728363013906160478a5500a203ac527806701da014c071802306460614107828f055e19b40ce840f086a10dc218865314c229a453186b1098e1b941b1830b05220f320cec2af0cda083c14780eb149e0c8c0478a5501de03b401182190a5e3594530819d030a014c071802503aa0c2c7438453028a106433f84c314c6325c1f185550481086600e8005016a0abc336820f051e03ac52781850646023c52a80ef01da038c012802305960fcc1798a63071e086460a8a5709861b02179c025041e0a3c0758a4f030a023c52a80ed01de007400280b505960abc34f866d0646038c011838d0432295c18586ed0bda051417b82f309910e3602885550bda15941c643f3841e0a3c0758a4f011e295401280ed01de007400280b505960abc336832301c6008c53483f314c61b94185819d94ae067410c43f3949e0e3c1d3c4dd07c50e3e02885550ace0e3637c8a5685970b2c534841b14c604be09785ec85971264530841314ca0b2c20c8a6285970e342268e44855f083c14780eb149e06140478a5500a2019c07780ed00a6009404f82cb14d20abc20982c389322982157c02501da03bc10780eb149e06140338053011e2954028828f013e0074002840f016a0b2c53486970d060c8c0118a651bb233845288a59067e0abc2dc82c314c21064531838d0a5e114c52b856704310e362db83618ac617b2165c41f14c20b0e6b28e58851f007400280b7018a02d42158a64841f03ac527808f14aa00740028a6d051e02dc06280b514ca109c214842514c229a453184c7041d0a462aa821914ad083e6fd820f0dad0a3e53680eb149e06140478a5500a2019c029828f050e027c64686790d4a0a445308537056b36ec1c8429181d6293c0c28025093212545348a6709d6356c532428f8a5e29b40758a4f030a0c8c0478a5501de03b402980230bda145c10c8a571d0e0a1e07680eb084610845348c2d14c1086618e8256811f03bc0768023042e023c53081ed8a7a17b204ec3cd012f0c2427f408f942635344d0405384fa00740028053012e29b4011808f042e16ac05a8a6b013a29841d18a6501b206461d589a0813b023c04e809714d9027601186ce812f025c0474099803a03646714053811e014c5368097850a3b9a029c08f04fa008c10b85b3011e09f400e8023000a02d404b825714ae09fc52c809900a6104204cc2cb0b6d025e13e801d011e009400b802305be11c410b80938a7617b2047c08f04fa038c0128017003a008c0028a55051e0a34140828714da297452c8a57036a299404986e319b229444d0809706120b7c18b8a4f013209441fd82b514a6184c2db8a69013a03bc23a8a4d07c604645318cb3194a1b9204ecd65022d026652a828714ae025c012801d002e0a3c53680230aca26da04bca5505022964002827d01260a3452e801d016a0a1c52b802318760b0c19d409394aa0a3c536843114c610d45308363086e29a400e81b514ca0a1c52b828114b20a3452e809d0132025c049827d01c6008c2d7825104ae09ac184831714a6293c0e884c70dca19ac337862f0d7200c427489a109fa06420dac28f14da00142158cd0833b15942f641978cf213b2097c4310ac637e208bc3a514c102a60998a51086a003c297839706ca065a007c281018e05f40e8820d0d06319c33c849114d2105472584fd1d0e01ac52b8a630ace30ac26184e6801729540e88a61006a1a0c3438c6718321aac210828f0a6e0444028813314a20e44005800f022e29a40548a65018a0e843288eb914cd045e0888117149a04bc75141798532329a095c12b0c9904e652b806904b63182054cec714d602bc53080a914da14c421080550852036400280b504fa04e453386450266294475c80c7073a297c1fb849314c629341b18d15072102a602a842901b2001405a827d0272299c0998a511d7202bc53082a3053e295452b853508a6124c0544139815e3a8453040af94d602bc1b28a5f09223a4a057c43300aa00145c9849114ce02bc52a8a6b0772299406c8da2815f04e40578a65086604cc528800502f209f41408cd914b105e65c9852f093229340be810514ba03147438d0f14ae0e3c5274139815e29940998a51093229340be8b930a5e105c53681050213184c52e410585ea0e346fa40af826629442198499149a05f45c9852f00aa001406c80af14da3adc52e82f5016a042414f866514ae03266338400815f04cc5288a4d02fa3b4a002c179015e29540028a65018a08644d0813314a20324534819f0342066c5268a5d149e) (q (ReplayFast.packedGroup 6 0x10a42128a5d14b629a453183491a4a2802008c09914c2108404f8a550a6e00d4526818300ce013c02986510ca6319c3558010825702645308421006a29340c1805300ce027c52a853718f5046e04c8a61006a2934071801d000a02dc06280b514ca10a42128a690dde298a083c0991d82298204fc09f14d503ae01a8a4d00ce060c07180530c61027e04c8a6114b608840c84099806a29340278053025614bc04f809914aa14fc5368a6b01d6293c0338183020e194435b8ea914b216ec2cc41078256026452a8215003a001405b80c5016a109c53240eb81e203cc0f640998132268401a8a4d01d6062c5348491030903ae012801d002e00d452680eb05ea2974029812b0a5e027c057800514b6041c52c834906760b7c3658a65018a3a1c52b8dc71715041e01a8a4d01d6296c17a8a5d01322684095852f00a6038c14181070696294408c8d191a21041e095811b0a72014c04f852f006a293407582f514ba02bc0128017003a008c002810682370a0c04f8035149a03ac17a8a5d14da165453540af852e0a7452c8a5705063a1a04cc0eb006a29340ce8197000a04ac04f8035149a04cc528817d015e026453280c50a5e296c114822714b2294c5358d310b2a019c5368a4f0a72310a057c52f052e085414e8a5914aa295c1418ee4813f027c4d080eb006a293408d80af033b297417a819794262952057c09f1342103c095801d000a02bc05a8dd1054a1672057c0d9015e299420a8a688237027c4d0813314a204ac2978035149a005c088811b1bba193c53382290442089c06c8ebf14b229545298a65001e29b204fc12b01d600d45268025002e00740118005013e047408c8ebf14b6294453686cf0a72295417a8a5d054a0d2c083c9b70675027e048809b025614bc01a8a4d00a6038c0838c191a22295429f8a6d14d63afc04f4187806a293400e8005030d04ae012812b072d061e69d80df14ba332417a8a54825703ac01a8a4d00a6038c00b80230166029c2078433085a109c10b8a6914c6299452a818b00d6031417a8a5d14b631ac088864f1a3e268408c8a5081d700d4526805301c603ac2078433085a109c5348a6314ca062c03580c50c6103ae01a8a4d00a6009400b8005072e14bc0958a6501d62684099809901b22944327817d042a04446978a5481d703ac52c812b14ca00942388397006a29340718005030a1244534818b021630640c381110232296c5288dd90c9a115c22883551a71061e141852f006a29340298d1114aa07b429f80f114da293c2118d0e830b299c1df8a6a825700d4526812b14d212445338185077626820c2c133015e046c528417b94d2050e248812f8776299a095c0c5004a0e5c2978471006a293402980e30316105431880670e62293c52a80f103d903ae01a8a4d01c600940758295052e0a4c52a8a5d14ae0e5c2978e4701df198c20040eb800a1b2c66c8a6503e2268204ecea914a9025e335868103aa023e17a820a806b014c071802501d603b40778a4f00ce023c04e803514da0a64152829f0546296452e8a5714aa0a0c1858051012e298424c8a69025e298c372841b18e5025e047803514da0a8c52a829f14ae075402980971d96083204bc08f006a29b41518a5500a203ac52782a514ba0a7c52b830b03aa0a6452c8283013a02cc033805301c6009433f8681192e19a46468241028a10642aa8096806b04ac33f808f006a296414a8a550526295c0ea8d01011e00d452c80eb052e03b42c48c2d0c3904ae0758a4f011e00d452c829714ba0a4c52b830b052a29540ea809d0166014c0718025192e19a412081450aaa155c04bc4c307c6298a01ac09714c200d452a808f0166009410a8396812f00d452a8097134201340758a4f011e0a8452e829b14ae0a0c04e80a500ce014c0718005084219440a1863502b604ac19e833f14a2355452d412b850633b4535409781d6293c047803514aa0a8452e829b14ae0c2c52e813314a20cfc141868b043a294a01ac283013a03ac5278067012e29a4211803513423b641418d311da900d604e805101d6293c0338053191a1a943288c67018e298429b8011802200d2063ca6b092a027e1df8a66812f0a1c0288283013a023c0758a4f00ce014c328863518ce027c52e8097134204cc52886db0b7629aa04fc29d14ae075401a82c2813b03ac527818702f629a452881331342025e24c8a6107523b3a047c0eb149e04ac530808f030e3ab2047c01d000a027405a809714a237640638a6d159629642de8417016e061452e808f14aa03ac5278067032e2d0204bc0c714da0a1c0758a4f02f6065c04b8a63018e29b400e8005013a02d405b808f14aa0144033805301c60094011809f0ca219b435b8e870b36295c2aa8478832f031c536808f1db22952095c0c714da0074002809d016a02dc0478a5501d6293c03380530a6e10847648a5102f6360415a401180220e4204bc0c714da0074002809d016a02dc0478a5500a203ac527806700a6038c011841d0256298429b8ec914a205ec04f86511d4a3a1c33686b714d2295c37280970b3504ae0638a6d083a0074002809d016a02dc0478a5500a203ac527806701da014c6168a69030e04aa063c01d000a027405a80b7030a29740478a5500a203ac527806701de03b402980250c2617b45348187018e298c20d812b898e) (ReplayFast.packedGroup 6 0x25602a800b1342001466483951d65015600589a100a23acc0058cb91341014600589a1000a02cc1d58a610d960ef453240358016268400280350532299405a8435022d003e1b283af14bd002e7638eb100a229b402a800f14ca0364002800b084e02d4529819714d616ec13e82830266294429981d1041a309c340825b0d2a295c36d829d14b9014602a800f14ca0364002800b084e02d414182a70266294400882a3053e0a9452a8a5714ba0cfc7588a53045a1a24345823b05ea2934096810e8017003c53280d90266294402a800514c201440058a6d085602d4151829f054a295452b8a5d08a61a0434a84771da9002e530800f14ca29ac7588a531d7a3004509800a80a303645358055000a14d42988a5514da0a8c653400f832e29ac0078a4d0746298424a8094801f29ac00783a314c1003e0998a5102fa0a040288a6b0b7e0a0c007809714ce026432886350db6297452d8595044e29b40548a528133105475a4097877229aa007ca6b001e02561dc8a66801f01ac531836d00ce293c0348a57012a04cc52882810506015400884911562123c2978c4d0422294c52e800f01d502462488a60811b29340c4868480a71444295404f9be2293a01ec9a10182294401e812900220014087403d818229441418a59018a29940028a4d14b60d4c01e81110c9900f61418a59052a295414b8a5d053229b4299808d020900d606f8178803b29444d08119003a0424048809b00b239b452a401d800a007414c8ce0803b29444d08a59003a295430989a102320aac535401d95520422008c025013229840088a4f01e203cc00e840f0842107c20c8a6d14d2298c26c836107c500760088a4f006a293402980e3003a001404f8a69019200f45368097086e02d40278a651bb233bc06c8a5114b2268408c8446809f032404f8a6901de013c52a809914c200d45268053020e29440be80ae820f02641cc8a60807b0264530804f14aa14dc04f8a69019203bc01a8a4d00a6007401e817d14a204cc6bc89a1074a2992064c04f14aa02645308035149a014c08380c9023629b429b821114ba0a5c14e8a5914ae30942298a650d0e1aac6fd835f14c62ffc52f40c98166013c52a809f14d202645308035149a038c04680c50506299452c818705320a4c0858a6d14ae199429b80c88237013c52a8035149a014c07182a5053e297452b818905ea335a083c04f14aa027c5348011149e00d4526805301c61364531806b020e046c53682a514ba0624661411b820e0044527809f14d2136453184c3009e295404c8a61006a293402985370422333c52e8557053a295a083c0b3013e29a401a8a4d01c60234062828314ca29640c382990526042c5368a570cbe1abc095404f820e0a6c52b806900a60a5452c8283006a293402782a114ba06246468c7f01c6046c5288c6b0d92377411089a082570044527809914c2130c26c86d914c5046e083829514b20a0c01a8a4d054229740c4829b14ae01a415180a500a6038c0028c6b0222350c0e54107820e027c53480ef006a293400e800514ca35e42148a51016a05f406c89a10232027c5348011149e02645308035149a014c0718c6b00d60e7c5318a5f09b22ffa077c01d000a02dc06280b508522992075c9df1b8d027e075809f14a903ae0758a510256296404c8a61030a29b429b8035149a014c52d80ef01820512077c18b007903ae0958a59013229840c28a6d0a6e03bc01a8a4d000a0674075811b05ea274c52e40ef806a29340718293052e295c52e82f501de364a0cec18514da04ac52c8011149e00d452680e30612052c0ce829714ba0bd4726869d1b2506760958a5901b60264530818514da14dc01a8a4d031600445278053003a001407580c50236299417a8d9714ba296c53183490da2070c08886a8830b04ac52c8035149a062c0088a4f00a6038c0028299051e025c6358631030a044417a8a5114ba0d3406d833b0296070a04bc011149e0094011806900d6295c04b8a62830b04ac52c8299051e00d4526818b00a6038c63581191bba051611489a082570a0c075c035149a062c04c8a6100a602be765803c812f10c42b3825702a20f8a01ecd811b920e42008c097002229b401a8a4d00ce02645308053003a001414c828f007a02d466c80db01be26845288a650232104c5ea403d802229b404c803d14c1025e0088a6d0132298404b803d885600f204bca59050600d4526818300a6019c02780af0ca61ae404f8a55012e0bd452e801114da184c5348035149a00445368183004a183c27684c3098e298c1f185610c1902be01a8a4d013e295404b82f514ba0044536809914c2107c3098a68812f296404b809f14aa02645308035149a007400280af14ba03ac207841319be02d46ec89a10d8e2942075ca59050603aa057c0970506027c52a8035149a322404c8a61006a293400e8005081e104c05a8a6501b237644d08aa914a1025e141801114da027c52a8035149a060c04c8a6100a6038c01280b3054a0a7c52e8a5705ea0c2c04b80eb028a10642618a630b620f8a008c09f14aa00d45268183013229840298537084200440c28a59050604ac17a80af14b90616008809914c2027c52a8537006a29341498ee314ad004604c8a61013e295429b8035149a038c00e8005002202dc0628283023602d45328a5905ea))))) (q (q (q (ReplayFast.packedGroup 6 0x164a00ec001006a037c5328011801a298400589a1082a05ea006c09b149a00d400584130842107c5328dd9000f29b400e8a688003000452a80070136293401a80a500162684002800d0232296c528821b06960cec01580111d922982015c2d905dd00460158007000229540068011006a026c526800b1342046452880db14b2296c1a5821b14a6376408880b7009a0c1c5a68a6b17e616fc09c402b801a00d404d8a4d0016268408c8a511bb200cc08e40118016268404d8a4d006a04645288dd9022e00d46ec809b00aa2932006c03d0019003e0e98d12801b001c0008a55001a00d405b800b190e2682006c035014a0044002806900ce295c52781df062e37c46e28cad0af6327c6ca833a8003001c04d8a4d006a02dc052800b13420044002800114a6074400786370c7a328c33b8a5b00a2003452c8d1314ae00ac19e834b14a205f45378c7902b6019c027402b80162684002800114a6074401a80b7014a001c00786370cfa082c0288ca3001a29646898a57041a026c526802b1b8e08240c18a4e80a3026c526800114a6074400786370cfa082c52d8007006a02dc00589a1009a046404c8a510c920d2c015400f8002294c00589a10062026c5268035016e017c08c8a5103e23762000c09b149a00d4050800b13420044000811914a237641d88a5f001e319c028806900d6295c7458a6280a3002c4d080350136293408c8a511bb2047405b8e4b14d200ce2488116801f00d404d8a4d00162684000811914a237641d88a5f009200cc06d8a59000e02dc106820b0a5e02640288a6b14c216540078e5914d900ce00589a10762297c01a80a10022073c01483a506ca2982000c0070136293401a80b700162684026805b067a000431b863d011a19dc528817d14de19240338168800300d405b800b1342017c01e8001006502361a58a5a80b7001c015803d006501560c58a690016050c4d0403d806a026c526817d14a237640c58a69001626841cc83bb1dae2982019c00d14b2026c526800b15222682006c00714b60d24006802b80d2019c75d400d8136293401a80db14a205f405b800b134201347444007806a02dc00589a1009a026c5268a5d0312001c646868118fe00ac52a82f5011e0034723402b8136293452e8189001626840268035016e001c32486370012297c019802b0062294c0eb80350142002c4d0801100520d9476d40338136293452e8189001626840268035016e001c008800518be3b7c02a400980162684019803c800f297404d8a4d006a0284008806900d600040048a5714c6001c52981d917ea297c01e86370cfa023c7538a54807b00d405b800b1342004400283b100be376401e40598d0630647234007806a001c02aca5100aa3762003c00b1342001c04d8a4d006a02dc08c8e8080a300d405b80ae806b0254530803500b210cc0288a6880b3016452e8035011a0254530805b00162684002809d149a062c5348c13012229b204ec09d14ca0254530800b134212540974059806a025404f8a60806b0274532800b134200d41d88a5e806b025453083650152295c04e8a65012a298402d8035000a01641cb8dd1016a297414f80ca80b300d402c8a5505020a0c00589a1009a023404a8a61085a298c03586530d421ae404e8a65086a29b42de8c6104b210cc53480b30152295c275859714ce15542478e4e81530274532808d012a298401a805914aa0a0400589a1050601347438e010a5e1adc1d88a5f06ca2ac472c8a6314da155c2de8596813b023404a8a6100b600d402c8a550502002c4d08283000a109c04e8a6b016a0a7c52b80a91d0e14bc1db8c0714bd02a604e809514c2016c2138005016a0a94054409d94d602745318a6d012a2984213808d006a016452a828100162684141804d000a16ec2998c9d18c602a652e809f83120634757409d812a2984558852f00b20254530803514da027452e808d14aa0a0400589a1050608440638a4c813b02545308427011a002c4d0800501233274535408d812a298402d803500b22954140800b13420a0c002840f01360244046811d14ba374452b809d14ca027c0548a6d180e297c019805f0c6e29ac33e853308a5027604e8a69006a016452a82810506002c4d0809b0122023452e809514c2016c20b8c1314d902a6002809514c2016c04f8a6d083a298c640840f006a016452a82810506002c4d0809b0122023452e8dd10b39027e04e8a69006a016452a82810506002c4d0809b0122023452e809514c2016c609409d806a016452a82810506002c4d0809b0122023452e809514c2016c00284150846106c5328a6d14c60a946404091881e0254530805b000a3afc536809114d2105420d8a6514c6320455885a308ad024604a809081370254530800b018e268204cc011000a04440818edc80b3016404bc05514c9016602c829b14ae0a8c53680350506002c4d08a6b0b763a9c529823f0aaa155c5318ba50d25016602c809514c1016602a8a6500b20014671409594d6002c0c8405180a2296a02aca6b00160ef44d04051987e062c526403594b200d4535403d9dbe294201ac09d006a0014299853514da298414c8782806b002c4d0803500b63aca01ac03514da002c0028055012a29542a38051199a02d452b803d052e01a42298a5d0d02002c4d083bf14ce124475f86f714d1) (q (ReplayFast.packedGroup 6 0x35e205ac015016900a600a8028899300545f544c58aea1f0a24cc51d0dc108366d981e900ba2c2c6df41ed83da08320a4c46d09e2052223bc47717f5125e0d5874888f303dc6114477827e0ffa239c58913b9114e1e08d7288a3125c6f7418d96ce0dd40c6429d84ae32ec14e86168877020c695817507822df2217c13f046e32aa213c5170a9110864228ca887e7188c5fb43578b0e020c13c41e7853a079c1ab8cb4836b352c1f981b4883f0f041f7441d802a15d42cf86210ba20ab430a8d3b013d106e16082ac8833110c5ce4357975a0d5c6a8441789ca132a20acbc51776131c59c441384922c9c003441187121222201ca23120110062f5890081a330c406882ce862f100418b84e0880315e41eb86130add0ff66ce86590bce0f5c0028d6909bd077e31081de87f716a46ba43f7866e16c430b43f38a3a367a156c57505590fa62cf8da887b316a430a4149829203121e6c4f10939025e00a8096861b186430a83230b120c342f0855a8753145c2d486730ad90e864f8817681c303844d8439b8aee18321ccc4c307b50e561928c9917c90176041805c8723162c2e0438f8bda0c646f7438d99fa03aa1b1c2ff18b1073e0e78a451ada2f420e7c3fd039e28e20ebc44b197905862d485cc82bf2e5c4db40f38a2a075c293409d81e633f404e415d82ba05840af8abe82bb00040ae8a8a86c301bc000435f8b0639ea1acc9df06750d5e26a842f17590d265f58488860717b423a847300510bde4888957064a24c206fca7501be29e41f68b2082fb110c2e28589139a2d34252817c85e7001c2188d3c85e315ec28f82470ad90b661248c76859710c46b7415383320c540a942c3814602c422b422d845a304215dc0550ef603f43cf42b99406000215ac61719fe1862157c6231cd50ab63108d8c85570f14262429b9846205a148c291096a12bc45342918f32129c3ca428f897600420abc19b02ad0a1e70d88d085070d940ec839684ff01b44d7407580ea320c648427d86ca2e4a12ec5a91aed0956285800d86ea0032120c37503d2003211fc43107b508ee0fe82c106f636e40d2827a845b2e4c73c41fb8b5a35da0f9c1f303f600a20b2c14102c9087662989788433086473b80f901ee22ba10cc7df0efa03f43d0403d807a1fe2108c3251a51083e16a8e24841b11b427883ff1ae21272105c7ef0f8a06ac3bd420997c6085c1518d8e83e307f41bd41ed9c6e124c6b882c483bf167c74b41d989ee376a094c5170251061e68b8186811f0a3404741cf8746275a0cec0230339070e28b8cc4836b15d46bd41b38aee353a0d2c0d30805067600b8b80832f0ccc3de419184fe191a0b4c585151905162b58571086a18aa097c2811d85009e1278027025e02cc2a18396805700ac58383a907420e6c514402b805605141da83ad146505165d783bb144900ae0158bb082730514463857d03220514463813902d223220c8c13911923884440418d8a02132c21c83c1080d051645d8139119222ac2dc8139119230e40a2874a831312cc39541458272232437d88ba8273187c45d8cf7113e10fc30088bb028a04e444a418797ee00820c2c4f107fe27cc0d98e3683070e0c2e78afc82f711142e088e10a0105160a2817a81d7188c075417b938e05ea0bec4430e8905ee71988c8828b22ec25984b5028a23220bcce7b0436398a0b4c7090a9e1684460414586061e720a1c45d108a133209cc4a5097e14240d6879c812f07d404b402b80562f32099c585057a2882097c255049e145c0598396825b32841ec80b5025713cc0a441298b5235dc2b9857b0cf5047607682e28197032c12e8a708237036c0e541198542085a075c0eb0c31045e2c48e9682170cc407589aa80a715dc02941078b1216f4083410989e211b46ce4107962e1872082c2bb1b31024e04981e305c5040e07b80fb103103ce67e8de11a0d03be2d9861481d7188c1ac835719fe185a070ca2907d2289a06fca751629032e036825d160a098458640c985423502063c779018e03e407e879a818f1f6407b88a8818b348430c40af808a05d2054c23918d902861248e990caa285204fc59f013b188430b409b8ae209e42188e52804f009c1278255053e04ea04cc2fb05e1025e39b8528812b15ec12482788123188415c8e74811b2d14294405d8b0e09ea02dc0f901f6200a02ac05501f203ec4034055905203dc456405190ea21bc2218862809f10bc6f6403d907e03dc46540358c160d5a019cb1115ba045450e402b960e0ec451a401d81be3032008c4651c31003e2a685c0801b1614295400b85a6002654284a0800f15ec1248570800b0f5c6a9400387a215e46bb400180022954754800b134229640018eda8003000401a80a1036a025a001c00104fe295c1428a6d05022fcc52a4001806a000400180111bb1000e000800b003a00d4070800714c629440068a61013629344d0800514aa000c31b865d0cfa2ac42978ed10d91001e04d8a4d0016107420d8006800729440028a550136293400589a10232007401a80e10002003453080b700be00240018a5f180e14bc02e8d10800b104404d8a4d0016268408c801d14b200d405b80a5000a32cc31b863f194618d40158a5708ee003c52e402b8c7e18d431b86bd003a2964000800d14c200d405b8be317e614bc5368a6b0b760ab412c81cd0aaa) (ReplayFast.packedGroup 6 0x10c6008aed0c9d1a2660b849304e107ee28b81fb1bd215c2044c3a10112028c0ac4459930a116448f4135807e04d40bb4087810e09d2343c979028220aa342c5511c4114ce0d481a712a114c63f881ab0f8d11be2d788a4889b0f546a9444b885637fa1dcc6dd004a0f821d9c4c7147d0a962ec85d3089a112c1528cf9104e02d21d6c3ad0a620efc1d983b914510fae2ba85d887770f2c2378028876b0fac5778ae2875b14c41dd83b5075a29121ddca2f07762f02298c6850a620ebc1d88a468a6329041db8bda853f14cc50485311421093e14f824e8d0b2f0c5de83bd145514ce29989ac8c5b09ac36a402d805e00b400041cf8c5a073a32fc65f143e2e8c1d28b9a88b308e443343d3887e25c2042c44106f2370a022c445140d005669383830b0611a45058045002a07dc04280a701a60f8c22c429380ba0d5c1498690829b35cc1ff83d3029a00a22c0ce390bed052602b814885470a8c30b453f86ea19e225bc53f0b022ea425b4581989216021e6c46d07991a0e0a783728d03349c1c181f70406005221dc43b16cd19e625e848a8cef0a9c51042db8bd20b7416d852b06fe0e1c0144673870636ba337c50f169119b62878bd68cd7069c32941039366040c3df42bb94fe07f42c289bd04e9015615d80550fb919a642f8941127a02a44894663922608e442f43e789f20f9a2d6ca9f0b59194e40f81ad106d0dbe0ec836e8c93144c32440278cf6009a04dc09b0ad918fe1bc8a76825b11b409640e58af603922fdc0cf19250ac61588b1c88e7139423945ad8e46200a158c4ad0966219212bc27b04f20ac412b4581896e14fc25c84b30f51159e19c8337016914fe04c8e20896f02642fe44b19a8613dc29f443b86ea10ea254c6230b590fc64ae85ec8203040425484b70f490b3e1918b72854317c443f41018f5212c44764035859208d4119810105460a8401a40ab8ace11b43a789b881330b3c1f885510a9e242405580991bca1fca1f8c0ab033b15f40ff8b648307052c29c8175064205c407a807706a2395c27340ab8a9e154405582cf030624242f885fb097231243f9418381560fc4167857d17a6060c0ce84a5163e13f20cecbd3197e153c58f8029033a00541ba8bed11fe241c4728b9111f10fc611d854f01560b3c1f885f10b0218fc1d983b9096620d44368dc312d118fe05582cf17da0fc22c0cb2501550fc62a7880f11fe241c42a8dad11ca10fc0378dc307e20dd41e28daf11f108b62c2863e821b0434116423b8c42160411d463f80ba09ec03e8cb081570b3c2a780ab0a9e0b3c551854f0aa20b3c5f688ef12122fa466081e906ea0dea0aac19b02a918ee2878b4a859f29fc32985490aa20b3c25c84b318921fba167c5490aa20b3c5f68902859f152416786530a1e2d2c2a8863b004219aa31dc6530c7613ae0ff84eb0c7d18ee2a885490ca6143c5a586630cd2182c65f852517a62c7c31d88530992310204cc1ff013119ae5f688db11ce28dc40842cf859e19960108623066226ac5d98617033613c40aa42cf8a92154433582cf097212cc3f742cf85f2194c2878b4b0a92154433286230cd230bc46c81e916a6143c23285a10bda2e9c6b9885301e20b3a334c6530aa215242878b4b17da243442b88e70cd2233a332c6530a1e2d2c2a485510cc919ae62486528cc72fb43314669965e08e4272830c8ccb2fb44818663921a215c441881111ce233c5fd8b2f027e0504272827111f518b631686e7144a0ebc519465f943628741d58b98870b12f41c246538a92194c2a888f313f225fa329c4ad0ca503ae19180ea8cb30dd45a946538a9215442878cc106ea0de45a48bed11cd194611c847b0bbe156a324c37f1691191e6c78d330b5e0f6a322c4f11c6d13a62c184e88c7f07fc046463d840207d4014463b9cf62c7c10080288c6b30ac248874e8bab20740d381ab0fd502ae25680aa834b06942ea46318c52389a274c52d06fe13a2315c4bd002108b6289822c885310a42e8461388ca128a2b3c46d025500d631480350ba50e1624384c9070a122a024c04919b5146621b856688df11bc28c45cf8886370a2dfc51717ad16f62d58e55085a35da0dac6210b3e15d40da809e82d72d3c0b541e7859e214a0dac1e7036916ce3e586168b5b0d8c1c641ed89e207b215fc2b1057e02d22d1c5a90c390fb60a382b287cf13dc05a434d857a0aba15ac623069a0ad2070c0e11cfe0f9c1f689b48b4313dc07743a1874205d2167cbfd1a16056214bc2cf052e0a6614c861c8b3b16dc30e459b982e37522ccc199187916561808594813b3a1404e434985fe042a15bc2c7056d0556361815505c21ab200ac0150691165e00a875e83af00540eb438d802a0e32181c0150605057e00a815e856b005415a41f3802a07ca0a2c0150289165600a86a2825b005409640eb802a03aa085c0150215164e00a8aa0809f00540274207802a081a28cc0150a31041600a8104813b005404e4573802a2fd22b3c0151091158e00a87368ac300544db42b7802a0ada2a9c015150d152600a8c5c8a8f00545944543802a315a159c015056514fe00a8cfc8a7b0054683453b802a342229cc015138506de00a81b689ff00545bf44fd802a269a275c01513dd0b7e00a82de84df005413744e9802a2ba2273c0151c69138600a86e289b300546be44d5802a))) (q (ReplayFast.packedGroup 6 0x24b44a9865510e20aa42418d8f0b1214644b684430b8914662418d8f0b120d3c496865510e233944ce803512a633dc1f6860f16b2150c21c875a890708dc1a7892d006a254c672899d0caa21c415485110aee1aea219c1e91b66242a08cc021023200d44a9820d12150aae1558b66869f00d44a9808d118a0d3c48583fd864a07ae0f58342869f00d44a9890b064a20ec622899485930c8c30c861709ca1624282833f0b890ae630580771d1e327a112ce431b7d07ae0d1842083c7195c4d54035806a077e31189fc837b15ec6104035837a00d459e896c806b04640ef883b07ca06f4314890b0afa387c3fa82ff059236e455980d9006906f648581df132a078c4ce81eb12da110c04688c510e220ec4b6806f07ea0dd470f81bc83d7078c0ef883b121602344628e1f0c561fd20f1c11903be078628c8e1b1215077e438890b011a231416981df130607844cd8021125a380c073832303d61fd20f0c1df13060234462890b01ce17543fa41df83be0234462800b1215077e438808d118a1ac44b68995133600844968239195604fc672846b02e2267425281a3108106f633c87f482330234462410d902603f447a40f583d221da04bc5e70bd203d2011c21b021a273430f811903c6006401181e1012e120c2748d5c821b023410d810d18d2232c3108c8b0a2a04620cfc193038e008419d413d91261e6c0d688b8826b16b43a4410d843616d41fe40cb81960ae40ef401d803a0af43608135003a08942c18527021a13a209ac01d057a04d42c182ff00760d3c306401d827a0bfc164801d0cbd04f60de82ff08660adc0cf849102791b0601f8b02820b041435bc1bf01691ac63118cf68bbb07f401045b7870e014c65b409b8bba17e2002c5850a2219541248053013600142db4179892205e229dc4ab099d02462be83310c460b246d48db9163e024415682510a75076e0f484a082031adc08088f50956241208ec1db0239174e6f585d28cd717b40ee80f10ae5194e32981a90cd6253a235cdb1090e122c235808884a7008412942d98d620e741db89f681cb188c19882d901c9155e2ab85c48d7b27b4704415f88ca0e041c4815e85e70bcc28882490eee0fb416f8da1100a2fbc2f646bb95aa098a35cc78b04721eea35bc1010f55064e0c9819513e51ac65ad83ab13e9046e0bb811b02e91abe4b18cf28d572afc4fd81151601063e0bb8175031e372a354c43719d5185674a87f883cf079c5a6415d82ba2cb40ae8a83156d080e58d8029040613a22b7c5e70eca132208dc18f023510b61ba81e900a5063622e818c828b10b40a24539878215c228cc98301fa20ea27ac86701fa1fea096c57902590ae600082b904c22b421f5c7fb01ee1e2a1e9c86f0f1606a43fd41d797be0f4c4cc401f848a007a0d0c6210b3e0fac04f86150342075a1eac3d500510eee31183ba8963052c0b843d78c460cc447888e31356146430b43bb857a0d42077c4f501dd0d7631184b10c290b661dd82d8827704ec6e7824d00510d4617f835c812b0d440b8408187ae14e203dc57904920254040807b07da0b7c2a188050ace0bbc1e8856e8827326c2fe43d7849a150a179c3d7000e104c2f382f28bab188c2ea46a78c420faa350c41d0131175623783da87fb02341fe44a9895a2562226cdc310950ff615085f8812f006404b43ed8a3a1132049c08d01250f6e17f84a8862f0cf42ea410d8a1e0432179c31707f9039632b86188037092407285b7002e006c6d782f30bd228346d042f3800e0bcc1ed43bb8492104c18f8d4908620fb215fce9d1c910a5627b82be846308c414a8c0a86bb06f41ae4393877600a42f5839309451a7615e82ba83070b7c27e84c9030600a234ac14b10a5035e06b827a8cf70cc404f458181fa1602339c4b31179181627889aa88e30cc431185770a222f2c302835a8137092404d43f188e20fc22dbc0e5008e0252025c1d1009516d6250809889d7091c04d43038ac60c0a1d0c5a91b1d0bf63f483c50fa50bee5588e590add0bde49b8955078a2532177c5b10b5e02d2055cd7309e202aa14ec2391c0629ec2ad41e583ca0a7216dc623066616d200ac6730029070e0d98098832f065c6f440898742022442940c98192070a0ffc46d0bd9023604681ff0b060b6c17742dd854e1c4a021c043045d07e625a804483cf34342db408d811a369a0cec5710ad616c46f440ab946202aa046c08d03f20bbc04685e91c750236637819d05f207fc04682ef0bd20b74293860b0292079a0cec19d0cf60bf40ff84a105f20bec35084eb0d3a1a5441f82f7188a266234ec821128603e434e42a39ce61c6a08cc21702320a8a2d9c33b0b651a863dd878b0f561f1c55587f68d3b1a7443046958d42377c34a83428d431a9c35086a48d4f0d0c33a885d064a216234ec821126e1a7471e46a58f760c943d546958d2a1e2a33dc1ff0753128425b41df85722b0a064c5170b5219ec1d4856d01922eaa044c047011106d6310859f03be06d430a46a3883a12da070c5a901c11a860d681a710711a7e5f287aa825b0f5c669812c8a6714cc34e81ad10711a763e3853310411a6611b8c6c8d2f15343a64695834e1fea349c06f04c9038628b8c951b9d037e1da80e1022a037a348cab1180a15aa109c213045d032e065811513511a2e3fc8ddf0f8d14c6298877c8087) (q (ReplayFast.packedGroup 6 0x12041db8ac088eb0d845a188be86c30d8423a88b90bde17e423a88b90a96107445e436181320d8223ac549185e0d86710887c827b16a4274813c83f7227416e847506c2160c2878e7b03f638c21abcab502533a7424c404f809e04a435440898a4e02241ab892b176a02345f48886850718841cb82830a262bf21abc08d110e022429380911c221f543da40898a4e07a4260853f12520d5c2a8854d094224ac4928e7b16a629fc3058583157a30d405580888a7f07a429386b5124a14fc4958bb518a914fe0f4808d110e0dec1ba8527012218943008abd094a27543da4357811a221c0f4892906ae24942938091075239ec495860b157a233407387b486af13040f4852706ae24ac5da85fc86af1284493858b1c662454636874d0b8208dc42d844106ae2462260c4c103d2205429f892b0a4e02442a284af1c221ed22a2c5270122205407e81e90a4e02442a2837506f237f448c45458a4e1204048453f8a4e02445da808d0b6a16044434527985224ac2938bed1199149e293892b094a210c3058b1f17a613f2293c4b918921ed2260c08d110d11ae08187fe88172d845ae839f13fd0e1e45b88331c3e23f2148c0f710710a3e046813484ff36cc09a418d804211aa09ac12d04fe004609a8011031909fe71987a084ab0a440968e33081504b609a818d025a00443d0412d826a0a3c4e68135031a04b40c38254826b0e1c13f879f0a921e6c09a8de70f410e1e09a87a104fe1a843cf413584fe1e7c3108507108604d213fc4c10f42187c421838709821e843c981611c661e4413f8527025a015c63e45278f2a1e6457f8d730f2d0e1e26087a1186e0c043c887930f3615341c341358c4a1e647198791025a31c409a42558f321da412a8790870f11045f383870efd09fe09a879882cf09fc0b343878a4a0e1c3d045258c3e27f2260c799095312cc5c74011971e129400884a888a314b429285130c790bf617e87f6889b3074293443b8a2614aa213c7d30d1e1df220fc32f06b510062ba85d31b1d0e86200832081f303e407b8878858b018c0bb413d8c4616a416d813d07b100160fe80048387070c4f588ac854b0b7c0ff41fb87fe19ac6b941c3875207f40fd8807054a2284425806f0752331c0e188bd087e113c55241c3854a07ec1d48807117a22840e18375087e07f422641fb854a228445e83a9058a02640e1857706ea0e042a7843f03fa18f44618695083e07ea162c6730bf90a9645e84b30706070c2fe418d8f3e2c243d085490f36153c5a38798825b1e44096878e827b15dc1d08451084d04b63ca87990a8a04f43cc812d0e9104f6148818d0f261e7c3cc87950e5616b429f81e1058a1dfc09e8796831b1e643ca8291087504b63ca87990a8a04b4627413d8f321e542d68545027a1e7c2bf8291054a063209ec5ad055204f4134806d098104f63cc833d03d22f1c2a6835f02791516383840a8983068c0bb440b8f422fb43c6412d835a1e542d684a50346130421d87930a7e04b428084e5058a1e5c205877f169a0a942c48b590f3d0b160d185ad035a10ec3c9812d0a021394162813f04221e32096c439075e11145b3879f0f2e18942bf8ae1025a36fc2e881390efe1624328453f88761e4c0f085830efe2f1c6db879e854b1894301858309ca14fc3cb8b6706ea37f40d98b490c3232dc2f385e904460a942b1453f8e9e0b7221dc37919e218fc5978b6708b60f0427284db0f2d102e22e843a87d3020c2058356834f151471840918a7e187c04889fd10c90246048897f034e0fa42a88980834f23b404688a70b2a069c48e85190b9116567108980834f069c2ca893a8b930fa44c080990c110fa60d38e33127502460d3893b07d2069c49d82590b92024448e45c992fa08e40d3893b0a9236a44bd858911a5069e47681a7123a0c9429f8ddf12fe141c555897c834f069c29fc08d114e260425b800b11d9069e04688a7034e25fc47682590a0e384401087d71c3e20920d3c2a911da096404688a7068e36cc0f48e1109421f5c01081a7104914660ed866089d3188c2e4448386ce1b4c604447f886e02d2219c4c31ca110be3eb81ab0ee5061e30f8186881710bc0ba43cf864a08921c3c1fd07510d8608483cf09e2079a1a7c07f070e102a16ec6490c7a13a2105c6530415080e3b188ca83c31d040f080830b0a07f458d820313ca095a0f0c37f0a26375a08cc4b712aa243c192892e811706ac1a382dd138900d604688c5006a04640f04035806a254c08c883b011626744ca82551b49022e589808a862f04dc0e34255894a1cb2045c119011602340f088c482d711fc2168752811700d44a98871011a231408c883b04aa022c315831702d5022e438808d118a00d44a9834f055226746578255023220ec4b6808b06c1095608c883b01ee36b43fa896d132a10fc12a434f806a254c08c883b15ce265212ac53f1b85090611b832315f504664ca8ce5133a04644b6844308660d3c49684830042090411b899b04aa015c4c74255878a30cc12a855e82330d3c4968483023110ce1a7892d09061772120c34f125a120c010808d118a09042198356848300d428c89531512090228cc34f125a120c01085850ced09064b68ce5069e24b42418021133a266c4ca86cd06360c7c46285e9029e242c4c78db3078a090435f448399ca267401a8995069e) (ReplayFast.packedGroup 6 0x23409a81630fee07743c585850d4a095a0f2c323108238a419f84e5113217120eec08d08ee04d20b1c08d0a3204d20a6c08d026a008410687aa827b0bcc03540d794fe00d2037c33d08ea19d2035c1c708ea11fa034c8a3101201bc4264067880a05da032c06501ae1a1406b806900d6019c0028d910de9035e06b871f00d604f4191809e827b035c38f806b00ce0d0415382ac81af01942f885f901ae153c38e40d780ca035c046811b822e070a06bc4c500d501a6034806b01ae1c9402dc6210b3e016a06bc06500ce01a438885f10bf201ac19e854b0e3a29fc064406980d2019c5f2808d0aba1c02035c4b700c9019e0328169011a019c08d870b1b661c7a033c06500ce15442fc406780ca17c4033808d0e01019e03285f10bb604f406b806700d6157438b871113561394269413d827a181406b413d811a019c034813d0e021c0c16b8310827b046c03280d70c4627f40a685f1027a1574392413d81ae01942fc80990a9604f438e414d80ce01a46558710823718c406bc72f00ca12cc0328bed0e2901960328e6f01ae1bcc0b187331b0a1d6206bc0d70e42035c0a680d70eb2046c37f80d703c21cfc6c48ce50ecd046e06b806700d2046c12c81c5801600820dec0fb0121035e30f80d682c70194610414d811a1c3a08dccab0e51035e032860c819b170444d850080ff15e4203840d00fe0f52014c21d1055006e67d864f019a05da00cc2a30d55001e0a6857b000e043c00c8c491842006c0148c170236020c13685111ce2191411f4029803205342bd8c21000e3124046802880370064624814d0af63084003808d003600a62cd8bb712be16642d183570c39006e0a68007021e02342888bd701e20b8c0f982471a3900666248019003630a417982ba8033001c0a6808d08ca399400c81ed005214445eb82e3029a15ec5eb869101da0714746402983ba147c0f840199cca006400d814d000e043c614857b0b5239c42df8d770a2e0bc411b826b04da00a41e580f101ae12f41c2848307e1035e17981c701ae26ec0b181850ede2f943b54019829a001c0468019002e0b8c23281298a2217b2087c08d0251006e0de814c800f05342bd8c21029a09241fd857b08ca001c68b810900f60fb40ee8b0f0a860bec1c284ff0c22043c3094007829a19540a683fb003636940f280a108ca07740a685e905c2001c2b98488821f09244e88da1063e0b8419c810e83cb12f43448644829b30a400ac4b708ca005462481e50156015c502829303ba05320f2c0151626312423281df05e607944b186af0476075c1dc84990912121c2cd8cfb006508ee2c38083081238fc1be83e283cb00540f280151892077c1798b1308ca36fc0eb83b9095e12645ce82f7035a265c4c683c512d507965898dbf089d071627c8294802b312400a82bd03ca0abc3e881c5019e1cea0f2c0150c4611940f28132802b005423a81c705e608ec257c44f03ae2d5224fc02905be256a24ccd7305fa2e7211fc56d047e15c206bc06301ae193a205c40b10451216330813488ff086455c44758a6614c2220c21905d9007e00f802086bb008410c8e1a851f0a3c2a9835d0b620f9a1f5c3eb109910fe0ca847e885f2a3c01140f99d2203e440580fb0ff9106e2368bee84fb1194245849f04fa12721e5c0ed0795102e3e988a312ce059448d4401811a055a1d0c5050a02068c252817709160e0e0368e5c8327064c326437b8326372a1b0c42f0f7d0c1e0a783a0851f029c2d7835c830b022414781850f6d0a3e16c828f0b9a15242c48e2b0f7106160c287b305b2187c42187b115fe33dc3d741858a5e061416c428f85b20a3c18387b70a9a2d0c3dc4307860e15243dc430785b20a3c044863b0f5e10fc2878e3b1c661e043d687350b990a3e14787a305b21ec416983070f72189462784a51c66388c3b68db303d20dec1ba8b6702921eca183c2d91c660b4c16c87b11c461db46d981e90c3e27340a484a50f6615345b386590f6d0bce046830685b31eec0468135022e1e8a12bc3410cc20a9c0f48d2d04e9093e25a84af012107ee2888b4a83ef0b6420541578386232a001c5ab000505560aa815683e315ec2754027849e009a0d2cd8f046e2f8208bc5f11b6607a408b416983d20ea208bc5b50bf104562be8b1f03fa07c40b482c104ae32ec0d2405b88021282021c1151645008e01188b914fe016a011c11700b6008c45f854b0132106c45e4023822e30dc30f852f00b6384401180430a9a22f2021c74703fa16141608042822f016c0fb88bd1d36045a0fbc05b03f6227417988bf0bde0d840fb83830ade2cac2424361917e17bc64d85f685e7149402d41fb8882016c3a083910271049e0f082f2822f379c45f405b88ea0d8445f89cd094a07ec45e81271172153402d8361117e12ec04881b306ea0d8445f861f03f622f4448884716ce22c408b874c88eb0d8445f830106c2189c45f41fb80b60d8428388be824f0d8445f816100b7016c45e8361117e049c7198891108e187c4e685cd108612942c4874d16b20ebc22081fb1381049e1b088bf11723844719889100b622f409c858b0a1a211c7068089004216b433a405b80b6152445c405b86c222fc09c850d108e016c04482390ab616242a3405b88ea0d8445f80210afa1d8444880910c4a313c55e84a5026a071c2d6805b024e)))) (q (q (ReplayFast.packedGroup 6 0xfdc23881bf087d045631183310c2e26ac081815507362eca082c619086e185a00ec01d06a1040e31186051d2e35cc35883a9011a0afc21883dd1c820b2c2bb85a903fe0bec08e8d6a81eb054c4478aff1115025614f809481170b040fe8115000e08b2030c4b3094e25e2022c023054236aa004c0451286022c4a08009127a153430f89cd094a05ec0484045811623544a08009127a15342f985f88013022c4a080091286154407a400991aa023444682d3001224fc045894114fe235430f8e11139a12940488061008a1114280818709ca244c082830c81eb388446a408b8d46250c628830511aa141c49f8e9b16120182022c4bf0f7e024440c824f008901862aa84b70122023407a8061011622bc0d6835d1c0e247a030c09100c2187c4e684a5099e1f743e4878508860aa40f2834081eb155404684b70122250c446885f126603d44a084431c36040c6d9817d004207a41308e690cd103d62aa84b71286023462784a5111a1efc04885490a8e16242be80f50aaa0662030c1490a0e15f407a8a7d139a1294312814303f61f3c030837916ce04f20fdc08d01ce04e20a1c08d0286008c27d8254828715f428380f514fa018428389cd094a18942be8db303d214b464583750a16120439c80fb16ce1e1c3ba8143036b00840c241498afa18940d385470b4e2c7c10b80f506d20a0c0da85930292176406c822f03d2023404884fb04fd06d627c8a171a1506664e7806102a624f44998cd51271054e07d8e13126a12020a8c2d30a1a17940a1845d1245052607a8621016a14f473e41058cc624fa030c62108da1d740a48e971c12169c0cc815306762e5c0a88303016a08042c98061020906861c0843a820b322c28a8ac481eb18842d284291ab1028e2598090813b028c04e8943011a22bc12c80f50042247c330839511e9028e415809d128602440d58b6d0686261c19183470c42186415384e50a0a10e46dc409d84b207ec04e80a5059a028c33d81a10369028e0fd8259130a199448f808d115e0b5404e80a3014a3a143118e0317f60c8c3ae81050d0d07ee0468259130e03d433281fb130a188c04688af04b2247c22c82d51c0602a419180351a861d7473d858912f2160c5fc896081eb03d425041fb83d22dda07ac08d01ea22ba0f8c5e91c5d0196032867083db0194223401380ca004a0f1c0650c950776032862e8397019463041a588862d64250858903d206920b5c60b1cf5058e0cc819b13e5053670887e70c3e262c719894b139a14ec25d897682870b5414e413d931225244ba853b0fc904c6221812b8a0a068c2e282a7055d020e198808303c503b60768cf481df12545cc40d78262305a04aca0f147214dc525406f835a024202bc12b08a6015c3e38623012a01bc3fb80d70ff202340958e2d006a03bc3028d73057e0f72095c7f101ae1fe404a86150fa601bc3fb808b00ae1f1c17e86231b0e38b401a82db002a168421383df0042094c35c844f1709035e2be80570ec21f1a04ac0570d621f1a045c08d01161df43ef87f1026a388c2f184a71345022e04a806f0fee008435c8185011a04d404583c10fbe32ac09f8e090fd2131c06b81a30285035e046813500de1fdc04a8021030a1ae43f88cab01160f0409f8e090fd2131c50c8502812b015c3e3808b078201bc0f082fd13fa04cc11b80d705b2053c04a840281cb286428440d781160f0404686bd0269022e04580d70ff2015c3e3862913f9035e0728237011601bc3fb8c6d01ad0396045805702661f1a045c06f0fee023409a878b011604ac35c825f01c904ae03787f70fbe04ac2af85df0a1a00d45a98a1913c104ae037808d026a07a407281e90279039601084408117015c3e386b10fe2015c3e387d31b0e18c43fc40838662188c07282490c32352403b831f03360bba037c1db0f56023413f405780ae020a02dcad70915015e046813500de015c0f0877d00b60bb40f4858501161fc202dc1e10d02086202bc06f00b61fdc02b82fd1c5a035a037c05b0fee01bc0c286b90d3d01be3c582a90b72023409a833d00de1f4c095868b0482098a095c58300b61fdc0f48e7b006a02862c5869680df1e2c02d87f70b72015c3f483e5078a38b401a806f03d22d4c1ba861507dd01be04681350b720cf4037405b80ae023409a833d00b6058c16c8ce50ff212840f482e705a202843c5868b1b822f82037c68b04822f8202dc06f030a016c35280570fd21df40a0808d195204d202dc06f00b61a94095413d830a0234242412b867a0894345878a80b7016c037c06f010733943fc406f80de15e402b87e91b5a1f7c095813d0f16020c13b82a7154e05da09ecddf06460c7c18d813f0bd214e46c1412b80ae01bc11b82490f160aa41318ddf03d20c8c02985b706fe0202037c06f03f61f7a037c77d011a04d4035c0fd02d5015e035810900d6015c0f687df03ba0b640468135029a1df471185e31345015e0ee82d900d634fc3fc8057000e01bc3c5406b83ba0b64035812b03e21a0c3be87d30fe20dcc09f800716321e2a095c06b011a077416c833d025607fc341813c8257023409a806b03ba0b6419e85eb05a20ba417387ab043207a41ae870513fa04ac15c81ca80d7077416c808d067a0874179805700d508760ee82d90a2207c6233841108d20a920f6c4a5079a305c1ff41dd8612) (q (ReplayFast.packedGroup 6 0x3449785b908860e840c68c4909ca129402b8841034605c40bb8421182e00fc191801906b6112c30d412b89ca1624095400d801a050e4fe8020801b00444cb8021011a04e4310899f03c2243c4b782d308860b9c0f48007130a00340d184a7108100360bb84b100da01f41fa8563001904f600881eb125d04ce278804480d31d3c0224011802201a2045c08b00e501fe3f6807e8263137c022412d9b5e011208ec3c1022f136c022410f84e2011207ac1dd0d19004e32d801281e700a41a6403b8c460bfc01d801d06c60cd419982ef06b1037e1ca866081370ffc0224097812e158a04cc4810f09020e4f184c7144d010633081e907d1004600883a90106010404c84c9188d02660fa83a881070264008c083011a12e42598011022e1ea2041c6a3075207a40468082813318ac25e84b70d46113c1d4809b0a42148c04c83c90d22120c12e409b8d46113c25e83ac80c315dc0798208808b011406f810f01361f0403080f5128a12d425d8009011a223c07d8dbd0365011608780df00c22e1c4a58045128e25142a684450722252207ac0610c02187c030404580c2273406f810f01361f044a284b500c212ec00480450b06023407a404580c2011408780df01361f045c3894b128a111408e84bb19ee069a08ec50f170e182c2ff844d1c62006c2cd80330d5e26ea087ce3300c1037e04680611c22037c19e812d01be018401184b5170e22d4222875081bf026c06f8061023a2734252861f021e133c43440df80c2187c421825901bd047608787a7023a2a5c09e411d8f0e01142aa8aab0369043e292806081bf037c087809101ce1f82087c0df00c201140878b87029a0aa42228e5b030a00840b08b6f0fc5043e030861f049e133a06fc0610c3e23ac3d3853b11ed026e708806181361a8c030409b81be23ec06f8061021e04740f485510136018208ec3a900c1043e046887a81bf018404c8069075207d40308bed094a13f2045c64303c50186030804501161954589899301be2642045c06103fa04740308555021e022c4c9410f80c2037e53f803503fa16142c5808591a608dc13a82a70a9a170a030c045011a22dc4358061124602144c980a30a322642030c061008a037c01484710041037e022802110d602144c9894d00c2259c0d2898c810b0114042841d004102160428631129901866d6898d1a7e264c2228061008a0784358886b129a377c5ac84730a01021604688b712460b5443588fd064a380c20e8990808b33940468085008a22d4490814d132605a43304045821e037c02284a9129a206c0fc813281bf043c09880df095220ca06fc10f01be04c60d58445031204c45788508826311140d58b6d0a1221ac0038060823b12844c8410f811a008c0428089105a23dc23c87e1022e38444c640858262021408e808d0046043c70f8e110fc104f625087e4826738443e04131821e04740428045011a04cc098888e8267011416981311c4630a4004413183563114191814d13e6111458b411d810a043c02288d7092e23da08dc31b063e0b4409f816705cd021608d8045011a043c25b88fd116e264c04282d310d6388c00a897882370234087811d11f6046c4c9411d808a023408e888f129a045c46b411d823a23dc47e81ab0311047608e808d0d0a22da08ec117131a06ac002867510d5043e0468801101a043c08b8832821f20c4022881b105a037e2228e11171a1dd2042c94d16da2632022c08d1c660114042838700ad021617f8e33008a02144b3858301be21ac04688b711fa20cc315897901fa042c31182d305d607a473d84a1006a05444c840dd83b60baa042c0451c66037c4358833011a22dc06e898d11fa387c02b84431b860dd4042867912f1037e7198045011a0e1c02b82ff0d39037671980450c62264a067c54d0aa200d2056c0910eaa008a052c0dd09cd028e5fd8661027e07a405480351cf62d4c2c18852813f29fc0998699006901e603c80ad02e501a6351808d075207a40348083971e020a04cc2010751020e5f481c280d312b4051404f855e00a6014862313fa1992014ce330052013c0e0804500d2015a027c6230b52185c1a5833107b2145c16d804f071901a601486230b52185c19882b507b20b6c26a86a709ca068c022808d051e06fc06f808d0222068c0348e97081501a6353811d011a068c74b8d7f021d00a604c8301008a0bfc02b834b0346188c046828f013e350c3ae8619014a03540df80cf01ba16242728029010601a406f8a9d008a2a3c098811d9222387c41f40df82ae008c6bf88a280d30114046834b0c461d7430c8d4300ae00f410c846502aa1ab418f85e901da10f408a811d114601a406f84431cb9047607b882302be037a08ac291004500a602b81a3011a00a4087c98d0112008c0b28838805302340d1840b00ae043c10c8115095600a448f410f800e11940878def0c8d045610c8841126220fc629899282070a6c4044099820615dc58f8209013208ca081c0d5051d0266163828e8087010c52240458c4627f43588103022a0ea42878099011a07a404d8044822b02341d481f5022a08040818143099217b408e80990bfa188c25284b9096609f42d083db0f11040e08183a9022a065c046813c828702641d481e90bea023404d8412827b15dc288819d057e191a08ac623066226ac30b81150042) (ReplayFast.packedGroup 6 0x23c42f68567176e06ec5f8401f88ba007a022c0170006132c26884e5027e168c0b880a500fd00e62de83988053001c01080291ce2097400380210a2e2f5c2328e6505c20c643f6836704dd00a60038021005200e4005815e8073001c0108c2119ca00e46d6804502aa070c0d2823a808b00a400381c4807300d40cc8247055215346d681d70b8d00a6003808d184233940a48157004607941548c4906ee015a00fc09d037d004e0a7809a800f16146108655011a2c4c0068005008a07f400f81e102b6001c1798a7f022200d42868029078e0f1410e82090476162c1698db30bca386c2ad81d308ba118c01c8012805329fc01a81e1005238b410e402994fe00d42c285cb046e335413a82a7057d001e3a38b13008a007c0fe8655011a003400285850052001c13a81e100d20dac1b38319089e0512034cb13008a07f432a808d001a00142c28029000e01a413d807d03c20e2a034c58504f601f413a82450c1a06840c14007814e02cc0f082a714fe00d4160823b05a6179422e8007047d00a60fe8b13008a007c2c28655001a0784141802900ee09ec1538dff00d229fc191859c80ef1614022801f03fa00a432a81e105062c4c03b8455016a051c0a2c1d7010b0ad45ce4069853a0d041e282410832091a014c24b066e0a6413a401f8e8e007c1498b1309ca19540068029078a38b4027cdd3015500a632a800d1626078410e858b0109007e01485850caa18341c483810c22007c27f402983c219543118331009e00a408282b307ae05140f84045829e27f4022825f040e184418f8243016a01dc0ba4045829e066c03480450bce0dc40f942c187ce335415fc5890b162d5c120408583c22c4c2c2821d14fe07f4042803483e7161424f81f30fda14aa0cdc14f02610516197819b083e18b418f40b18162029c0a242bd878a003215dce1b023102fe70d8154817b02fc05e8ad881ef08b407b81fe857329241d989e8856b2e842638b32842707d4109429789ca045a108c3a5174505062128398827b079c08b4139813e052409e80230356339433a8156813f027c09c814103ce084409f80448423027c0f280050422078a09ccce502ae0a5c116813d013e079427280470045027e3a0813919ca027c0ab429787e60a5c04d814183ca00140f1813d0282084214bc00503c604fc1f981e5042308440ee428389860f7a13cc4c307c105662618158808b1374022426589c6011212fc4ef0089081e2798044829f053c02241e788da011204fce33013d06be6728296833f33940f3412b8b060d3a043cc1b033d00561038392800b005464d802319ca055c0028445027a008c67281570dfa0794274812b135500160f08004808f06ac6bf4005852616141168ce502ae0014006858b03fa33540228e2d18da0f0411b8307010e09e40238746802b001400a408b811606ba084c109008906be0ab802318d22f1c0d781e48117022c12c80e0835f022c2bc8c208117078c00682b50b12022c311861703ba0c8c705408b856a055c006858f0b1a096414181e300460f9412f81e50552098c13280371bbe2db433a8327035e022a15ac259050600340ab81e3057207942c182b48573008c31182b9061a139464d8c5a857311142e0863b18d10ad6154855b0a161aea156c35f006909262d484e882d707ec0f58b590b1600d40f582a9023236cc1a081e902d60b22008c28f0022008a08dc2e504d606ac622834706460a9c08d8237049200346368292854b386c11d42a185aa0b4c0bd429f9c36057a14ec34104490a6e0488009188a03aa14ace1b03810a4e53f803480230044741428780220a1a081c01102050276008809c81470044051409f8022027a08ac01102290a4600883ea80af004402b428f802210ba086c0110219080e0088202806b004401a428380222daa13fc01107a509f600884f484e300443b141d78022075a136c01108b108660088218807b004401e405180220142135c0111c2d097e008870c84ab004437842538022245a123c01112a109060088956847f00444b0423b802223a2119c01110c508b600888a2844b004449b421d802225c210bc01112d50826008873c83ff004441141fb802220e20fcc011107d07ae00887fa83cb004444b41e3802222220eec0111109076e00888ae8387004446e41c1802223d20dfc01110cd06d60088874834f0044437419d802221820ccc0111331065e0088904831b004448d4189802221720bec011126105ee00888d082d3004448f416580221c9a0afc01110b10556008891082a30044410414d8022205a0a4c011109904f600888088233004440940eb802220aa055c011130d0036008811912aa00344978665002204640ef8954801b0044006811912aa023409c883d05aa04f402b80ab097a36c4022814105fe03ac187413d8022023409c82d5001a387441e41198022023409c800d107a243c08c89a5130904660088997002a00444398011001a20f45b6814c815700440468139001a20f44ec8984801b00440558955011a04e40068119027902ae008814902a202ac00a898482a30eec0a4c011132e1ac44b78623029226140558151133e110c0a9c351003a0a9c5ba89de82a300440a489850dd202ae00889970d62023409c80571c2602ac0224149802205240a6cce5133d052600886b1132e25bc311808d0272))) (q (q (ReplayFast.packedGroup 6 0x153401a8a7f014608ca023cbe707220a4c119403f99ca0904672803f036a0014046815705aa0b9c0f485851526055201fc005011a33940ab82d505ce0e540aa400f99ca06640468023000a198401f8047001a33940f485851cf600d42c5800e807f011c0068005011a00fc0118217048e069c15482390d26028c0fd403f8102011c0068005034e023401182d5007e383a040c047034e085c027c00d078a001411c8e1517f2177c2c4841713bd003e0eb800e808f023401180258a3200160028045031a02240128aff012900960c680050312009404681e319ca05f40448443054205ec17381e90016003402380351cf62d4c305837507ea01b413081770b8a068c2c486671afd011e2c58c6d04b61712012c08d03c600140c68ce502fa0624044814d0b9e0dd4143812d007100163a08005031a3394006808902fa110c53f803518da162c11b85c5054e07f43a3838304e500160798004800f339405f40058026001c0468005001a011c67280a5010200941e08a31009e0aec70d815503862d440f381330935013e003808d000a3394101810d0d7e38b46d98375006a07a45a9402583ce0092023c08d000a001c0068047078a0292023c007011a00144fe80a5008e1624307855917f2177c11b8b82808f001c040804709ca1874191829b009e15642858e3a81030234008404f809e0dd4155404f8b0a001c046800519ca38c4040858b0069011e672808d009e355c0088009008e03aa052c05b054902560098168805300a400380208117022c1d583a31439022e1088a1e810305541018e1a80ff09ac70d81c2808b01fc672804502aa004c02182711c350116040804502be04640cb8b6d038501160218013008a010c1698081002602540a881fb01160aa41a08db3064607a42c1807d088a39ec06780cc8117010c04082d3012a07ec0a881ff088636cc0b581e9011502560098e230139020604080430cca025414f8013013a0bb421689be812b04cc4d540818086004c17283490431016e11f80fd03fd011613e8e1a8087023401e80430346188c4d58331055e04140224043807a004c0ed810b1356008c272850305fe1c1a01ec13903c90096099811680273124009401b967e2f742638bd8802730a46d68ce503ae113c232805b05e60cf40098063044e08a4110873b0912366c06a801b00022b1c56c8acd157e0984642815b04fd006e232805b0026089c24484a118520bcc6728dad1b4a129417c805706ea0e241c08d9b014e0f7400d811500ae00f407b8e2901020a5a009c0131b4900564e58af3077e2bda009cdad19ca113c61481d700b60bcc17c8057094a009415180130a120a3a009c0131852016c1798dad19ca075c02b844f004a006424883530546129417c8043006a19b41098a7f012a3994429838901e2005204ac5090229004e614805b05e636b467281d700ae113c012801906a60be40308043006a143c336851b14fe150426b8613043608540ca843709421364128801301960a42021cdad19ca113c61481d700ae009402182a3094a15342848198804b016c6148dad19ca075c227846509261254012806193962bdc1d58aea804b305c08782f3067a015c0128bdd167e29145e884c70dbe0e7c5ec8b63178210cc1aa8c1f13fa214a012c10f004a0e741d58a2913ce0e0403c839904f239542188061012a00d2012ca33179e2cec1db811f098e2ebc5af8bc919ea03b4094802480b730a402b8dad19ca075c2278ba315ba016c0198a1d02460eac0778b9e80b730a405280d51b36016a052c0631852015c6d68ce503ae113c6d38add17462d54089812116222e7c60b8493092a2ccc0b7810f17422e6401e811501ee131c1ce86be81031284040408b89420032040c2bd0d7d01fe014802080f328f42638a4280ef0524184808a80d3076c64d8cf0807f04fc04d4039829a03f40b44025804a005c6ae884f04f2043a015c0070af20082014c5770005007e6d981c0802706e435b40038026001c67280290042000c1e0802b0bd215c411b8c210ad600e418c80690b6216bc2f58a9b003e04ac16f837f00ed007e03e801f19ca056c22781d700f205cc01f85090a02131c59889e7166a06c419f847d001101f6253809d056101e60d181b701c901a6672856b0b620344605816e808b13e415b402b800e008400183c10056011201cc199034e2144123402b800e00a400f802b004209346e2813f099a139430e856502961284370863c8057000c1e080071a660082001c003000e00a400f802109a204fc18f83210bd215b4307860c8007000c5f180070052007c0108ce509961394268813f005600e4012851d0ad601a42284077880e01e422b4069806a0dfc602844f03ae2f645e4853516f500e60148007003e132c27284d1027e00ac4d5800317c6092c0108ce500d217a416f856b015e16bc01c40698052001c00f84cb09ca134409f802b0042011618e860d0c1e1b1201cc171191e302c0db82f3045500ae4d5800317c6001c010824b19ca10f42b4861d06720c4c72480391a0602bc015403987a22abc05a402b8732050405380b1035e340c0b88c8f0fda258c11588df0055000e0148007004239c412e83c10026007c26584e50006168c1898e488007001c0148013003e008412e83c11ce200e400184d1027e09342d482490a2e011416f813b0102) (ReplayFast.packedGroup 6 0x342cb8aad15be2adc17a812501d2016200ac003001e001c10f8acd04462b1c0e88229139600c457b8305076e017c00a806115ca12541b28aad0032036c4b18c1b001a165c1cb8adf156e14bc1468ee08047008c012c061092a0052011c01500c22ab40038ad915ee272c061804d09222bd40c58023159a086c2eb8ac709422be414285bb0846072c12c825b039a2b4a011c003001e2bdc4e583b715ca0d9400385ff00260c1456c8205045e01240fa81fd0a46148431e8d370ac2038c0138ad303aa008c0e385fb02b61024000802d0322155431a40238006003c1408af713960edc5728365094a2ab40098007060a2afc00c81ed030a0264240840f04721f6c0648396803b00744144017801e036c6af400d801e3412003c0030c0e003c0148007143a018c0c74007800e2e7c1df8ba2800f003c01281c7000e2e540128ba3076e28746078017000611443058602800f00940098add19f628740178cfb143a056c006800709220d940158a951b6a05b4011402b8006003c05c8d47039218e412c864300e60f9469b8b87046208d2012c0250053000c046800d026a2b740098ba30c06182c31280550a9a031c73d81e91b6603e2012c2c516aa28740608add005e003400384951cce2c42011c0850261003600680330026008c1278b9e8047003450e8495000d0036007808d00462d540888add0026003403181a9035a05dc23540238006003c088837a803f3844001401d8122003c00481ab00371d240014011986e000a007ce33000500360de80228017002c006800f00220edc03c89e680232ee42638b36801f0ef41d78082801b00341de83af1459003652183b7177d002e15c84150762006a003c08b15010016004806f06c1000e00980030d62003a001cce5000a10040018ce5000a09c40034005801a0b94001807f000600740068005001e15e41f28011003e07ac1548ddf0cea002c0f48d8a801719846d9800a803f003c0028127003a000c007800d000a15e4172814d0206095c192810c803b0014006806b00230014008801d03d2003c03d8044803b007c0064011801a000c075800502d219840f4800f0af2004415382a9037e000c01d8d6313b500465738090801b0234001803c800b000c672808d001e003404f80050086078a006c00f001a00442c1850d006a178451d40118006003400e801101d60a54048829b03562db41918347037e0a9c083811b0ab605a401c82370616059a008c00d0022116c2f1845d08be1184174800301fa03fc12a82e7007604cc1848045022e09641e0855f0ab20a2c0144011800600340088025021a011416985e5052500a60e980f50479009600180fd003a003c0a68119064a037c0f5858704ad0046001801108f90076046800303ca0544004801d0bc6388a00ec08d000607940a880090022268a005c17f05da098c13480ff051202ec039832d0d361902002c08d00ed000e01480050006339400581550482003c0f080df0369002e00780050006007400481c1079e2f94005826c803b00740028003004a0034007802b03d2014c1ba896516ce0422015c0030cc20012012c00f004a06745fd80a9047204fc01a85831cf607a45bc8266803b000c002800f005600741fe815f04722f840f480a9055900ae001851900190096020800e800b000c672825302fa05ec002800f02b600ac0c48025001a36cc0f485831cf6028401a4025801e03840c48025022205ec0b280350a9a0d043a685c706520cac2c88445089201941a3402b841a003a002c00f054e0aa40c48a9700b9000e01f8003011a078a001c03f000600ac002403f811a07940ee83251a5204fc5f28237007e003c6b3827703460d1201fc1e503ba33940ab83251bbe052201cc66100720bb2008cce5008e25940468c9b001e25cc00884a7007e03ac6d981e905a6161c549816902360ba2023c199094e02aa01fc08d00fa004201dcce50266079c04d81171ae2127425184a5156200ec0be814d01121cb4129403b8266003c0f3809b027e32a4191861d1aca03c416e402580ae009407d871901ce0402012c08d013a06fc00e8219052900760f0800f801e077c012400f811a004c0128623001e08b40ed8149003a0e6c006401d800a00943118239061a13946e98132801f00140128623003a00fc006800f0472276c099830c801f00fc006800f007600140098ce5046606fc028805a807f0014009801d05aa00fc71181be807f001400982d5013a03f406e403b99ca0074009815b04e2308c002401d802600943118005061200ec01f823f03fe0074119403b800a004c18480250c4633940fc81b5015600761078057003a00ec30c82cf001900fe0028013004a00fc07581eb041e015c02385d50019011e00280250c4615545b98323009e04cc30c403f801e110c0028013004a011c01f81be808f00940078443000a004c04e803f841e015c3118152804b004c046800f007e009411681db00d22bfc1bc845b0266047435f4025800a003c01f8ce503ae0094006804700b619840f4800900da01f42c28a93038101b6004884116a2068c0758071037e16140b8817704ae04fc036833f1956155c6c3407184b2028a02dcaff094e0de44208e2909021ce435f83f508f6060405d84e501fe0f041e184ed08b61acc1328643027e2fec038404785aa0894174805b008e)) (q (ReplayFast.packedGroup 5 0x1400c84a5027e000c20d800709ca04cc625801c800f004401180070945000600c809b000a00041ba84a516ce0072003c00d00290016000800d000a026c0038cdd19ee00344fe8d02800f00040d18375003212945b380130012006c0484005801a002c0028021007e183400780370aee001a007c003001a15dc017400b80060034099814f00550016009800300020034002846f001601140ac843307ee19542bb8d330a220da41c7400b8a22310a002c001001a0014003c013000600040068c3502860562002c0670c190006000803d001e115c06981770002113c0028007036619bc01240078032124c6fe8201012e2d22002c01300320004161844f000e003c22b80d9007a003409f8011008a106c621836f03ee128c4598004800f003409983f902790006009808d0032129400580630076009c0b7801d006600a40188017015a001c0008481075e2b3c5648adb06f2012a00bc013011a0064252800b00c600ec013816f003a00cc0148031005a001c0ae80430a121d4401c8b7117822e2454c8b6903a200d400b8cca80730de46fe8770805b004c00580630076009c0b7808d088a00b402a8abb075e2b0200ec01301220014395801c804f009c00c800b00c600ec006813f002200e42f3836f094604cc2728c4b002602440048063007605dc002801a8073000c2f681770835009e00580290bd214a2005c019001a073c0ec848f09220dbc539802300160db45588027074d002e00582648047008c0068315000600aa01ac54d19ca00b2008c0d7002100ce1108010806308a40084029844e0042013c7cd0922009a010c01114fe339400c8137006a00ec01c8029008200cc010802302f2160c0098491091a398c0e78c3501250096012842b006101160018159006e378a007c4f708560092002c00f0009010e007846a8083003c18b400382c6000a01fc00f183500f60078193000500ee007837b000500e60b08002806f061c0014035801e1aba019c00f010e000a018c19f000500be00785b2805b003c105402b801e0312014c5cd0005009e7028002804b2d34001402393e6000a00cc9cd0005003630f80028013003c00440078006001c182800d15b22bdc00c8221044e2b34563828103a2018c00080bd04c2005c613812f19962be4575852f0a9a2ac460283b500e900660068022802f00dc130867f0c6607ba006c003000e2bdc10f8acd04462b1c0e88229060a023400686370cba19f43a18af900c210d40128aad011e2b7c2708019026a346c55b8ca90c1e06143008315002b0dbc539400d802a003c0018007043e2b341118ac70452272c18280b701822afc00b89631836) (ReplayFast.packedGroup 0 0x672801f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24515 : (runProg 6 (evenMask 217) (s24515,get4 s24515 0) p24515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h74 h84 h91 h94 h100 h107 h110 h112 h114 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24515 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4944,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z6794,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,Z1962,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z292,(R Z5323 u91 91),Z292,Z292⟩,⟨(R u7 Z1135 7),Z6925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3501⟩,⟨⟨Z462,(R (R Z5490 u91 91) u112 112),Z462,Z462⟩,⟨(R u84 Z1438 84),Z7197,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4255 u91 91)⟩,⟨⟨(R u7 Z714 7),(R Z5772 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1746 114),Z7668,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u126 Z2813 126),Z4770⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),Z6849,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1996 7),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z319 71),Z5370,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z7020 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u107 Z2240 107) u123 123),Z3613⟩,⟨⟨Z559,Z5563,Z559,Z559⟩,⟨(R (R Z1498 u94 94) u125 125),Z7278,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u114 Z2596 114),(R Z4363 u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z6713 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1823 36),(R Z7760 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u127 Z2856 127),Z4797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5197,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z6874,Z1049,Z1049⟩,(R u36 Z2042 36),Z3372⟩,⟨⟨(R u7 Z339 7),Z5408,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R (R Z7080 u74 74) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2294 u100 100) u112 112),Z3822⟩,⟨⟨Z609,Z5614,Z609,Z609⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7404,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2660 u116 116) u123 123),(R Z4562 u112 112)⟩,⟨⟨Z801,(R (R Z6738 u28 28) u74 74),Z801,Z801⟩,⟨Z1871,(R Z7810 u116 116),Z1871,Z1871⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4830⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5245,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1088,(R Z6894 u74 74),Z1088,Z1088⟩,(R u57 Z2093 57),Z3425⟩,⟨⟨Z386,(R Z5456 u91 91),Z386,Z386⟩,⟨(R u121 Z1280 121),(R Z7145 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2346 u110 110) u125 125),Z4018⟩,⟨⟨Z657,Z5715,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z7472 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2748,Z4703⟩,⟨⟨(R u65 Z851 65),Z6764,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1922 u69 69),(R u57 Z2946 57),(R Z4876 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4950,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z6811,Z935,Z935⟩,(R Z1974 u110 110),(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z5338,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1143 7),Z6939,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2187 u74 74) u110 110) u122 122),Z3517⟩,⟨⟨(R Z518 u43 43),(R Z5500 u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1447,Z7220,Z1447,Z1447⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4298⟩,⟨⟨(R u7 Z722 7),(R Z5819 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),Z7707,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2825,(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1013 84),Z6858,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2012 71),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z327 71),Z5377,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R (R Z7043 u28 28) u74 74),Z1197,Z1197⟩,Z2254,Z3649⟩,⟨⟨Z578,(R Z5569 u112 112),Z578,Z578⟩,⟨Z1558,(R Z7297 u28 28),Z1558,Z1558⟩,(R (R (R u114 Z2610 114) u116 116) u122 122),Z4415⟩,⟨⟨Z771,Z6717,Z771,Z771⟩,⟨(R u36 Z1827 36),Z7778,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 Z2862 127),(R (R Z4806 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,(R Z6881 u116 116),Z1058,Z1058⟩,(R u36 Z2049 36),Z3382⟩,⟨⟨(R u7 Z343 7),Z5413,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R (R Z7093 u74 74) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2313,Z3854⟩,⟨⟨Z629,Z5628,Z629,Z629⟩,⟨Z1637,(R Z7421 u116 116),Z1637,Z1637⟩,(R Z2665 u123 123),Z4583⟩,⟨⟨(R Z808 u112 112),(R Z6742 u74 74),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1893,Z7818,Z1893,Z1893⟩,Z2912,Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5285 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6898 u74 74),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 Z2117 121),Z3443⟩,⟨⟨(R u1 Z398 1),(R Z5462 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7152 u74 74),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2425 u63 63),Z4038⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5733 u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z7541,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2764,Z4735⟩,⟨⟨Z864,(R Z6777 u116 116),Z864,Z864⟩,Z1928,(R u121 Z2962 121),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4963 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z6817,Z943,Z943⟩,(R u7 Z1981 7),(R u127 Z3247 127)⟩,⟨⟨(R u7 Z306 7),(R Z5345 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z6985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2220 107),Z3545⟩,⟨⟨Z546,(R Z5506 u91 91),Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7252 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 (R u114 Z2538 114) 121),(R Z4315 u91 91)⟩,⟨⟨(R u71 Z736 71),Z5833,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u43 43),(R Z7716 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2831,Z4786⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5033,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6863,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2019 71),Z3322⟩,⟨⟨(R u71 Z331 71),(R Z5390 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R Z7050 u74 74),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2258,Z3670⟩,⟨⟨Z582,Z5584,Z582,Z582⟩,⟨(R u127 Z1583 127),Z7348,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2619,Z4450⟩,⟨⟨Z779,Z6723,Z779,Z779⟩,⟨(R u36 Z1831 36),Z7799,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z2866 127),Z4816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5212 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u69 69),(R Z6886 u74 74),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2078 u100 100) u112 112),Z3388⟩,⟨⟨(R u71 Z363 71),(R Z5429 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z7107 u74 74),Z1235,Z1235⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3931⟩,⟨⟨Z644,(R Z5636 u112 112),Z644,Z644⟩,⟨Z1642,(R Z7442 u116 116),Z1642,Z1642⟩,(R u36 Z2683 36),(R Z4655 u112 112)⟩,⟨⟨(R u1 Z814 1),Z6749,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,(R Z7825 u116 116),Z1900,Z1900⟩,(R Z2925 u116 116),Z4856⟩⟩,⟨⟨⟨Z268,Z5305,Z268,Z268⟩,⟨Z1121,Z6905,Z1121,Z1121⟩,(R u121 (R u107 Z2125 107) 121),Z3469⟩,⟨⟨(R u65 Z430 65),(R Z5469 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z7161 u74 74) u116 116),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R u127 (R u107 Z2439 107) 127),Z4113⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5750,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z7607,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2770 u125 125),Z4740⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z6783 u28 28),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u57 Z3022 57),(R Z4887 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4981,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z6837 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1990 7),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z314 7),Z5363,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z7011,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2233 107),Z3550⟩,⟨⟨Z551,(R Z5535 u112 112),Z551,Z551⟩,⟨Z1490,(R Z7270 u116 116),Z1490,Z1490⟩,(R u121 Z2547 121),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5850 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1819 36),(R Z7749 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2850 u63 63),(R Z4792 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5040 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z6867 u116 116),Z1032,Z1032⟩,Z2030,Z3352⟩,⟨⟨(R u7 Z335 7),(R Z5398 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R (R Z7072 u28 28) u74 74),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u36 Z2262 36),Z3756⟩,⟨⟨Z592,Z5609,Z592,Z592⟩,⟨(R u127 Z1595 127),(R Z7375 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2651,Z4539⟩,⟨⟨Z787,(R Z6729 u116 116),Z787,Z787⟩,⟨(R u36 Z1835 36),Z7803,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2878,Z4823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5220 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z6890 u74 74),Z1076,Z1076⟩,(R (R Z2082 u100 100) u112 112),Z3415⟩,⟨⟨(R u71 Z367 71),(R (R Z5436 u91 91) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z7123 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2336,Z3986⟩,⟨⟨(R Z651 u69 69),Z5709,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1655 u94 94),(R Z7459 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4667 u112 112)⟩,⟨⟨(R u65 Z843 65),Z6757,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,(R Z7835 u116 116),Z1911,Z1911⟩,(R Z2930 u116 116),Z4863⟩⟩,⟨⟨⟨Z288,(R Z5317 u91 91),Z288,Z288⟩,⟨(R Z1127 u94 94),Z6911,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2151,Z3489⟩,⟨⟨Z453,(R Z5483 u91 91),Z453,Z453⟩,⟨(R u84 Z1431 84),(R Z7166 u74 74),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u127 (R u107 Z2446 107) 127),Z4214⟩,⟨⟨Z705,Z5766,Z705,Z705⟩,⟨(R u36 Z1723 36),(R Z7616 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 Z2806 126),Z4746⟩,⟨⟨(R u84 Z901 84),Z6787,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1953,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4945 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z909 114),Z6795,(R u114 Z909 114),(R u114 Z909 114)⟩,Z1963,(R (R (R Z3119 u116 116) u122 122) u123 123)⟩,⟨⟨Z293,(R Z5324 u91 91),Z293,Z293⟩,⟨(R u7 Z1137 7),Z6927,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2164,Z3503⟩,⟨⟨Z499,(R (R Z5491 u91 91) u112 112),Z499,Z499⟩,⟨Z1439,(R Z7200 u116 116),Z1439,Z1439⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4259⟩,⟨⟨(R u7 Z716 7),Z5781,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1755 114),(R Z7671 u116 116),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u126 (R u114 Z2815 114) 126),Z4773⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),Z6851,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1997 7),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z320 71),Z5371,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z7021,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u107 Z2241 107) u123 123),Z3644⟩,⟨⟨Z561,Z5564,Z561,Z561⟩,⟨Z1553,(R Z7285 u116 116),Z1553,Z1553⟩,(R u114 Z2605 114),Z4379⟩,⟨⟨Z758,Z6714,Z758,Z758⟩,⟨(R u36 Z1824 36),(R (R Z7761 u28 28) u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2858,(R Z4799 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5198,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,Z6875,Z1051,Z1051⟩,Z2044,Z3373⟩,⟨⟨(R u7 Z340 7),Z5409,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z7083 u74 74),Z1222,Z1222⟩,Z2295,Z3823⟩,⟨⟨Z620,Z5615,Z620,Z620⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7409 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2661 u116 116) u123 123),Z4578⟩,⟨⟨Z805,(R Z6739 u74 74),Z805,Z805⟩,⟨Z1874,(R Z7813 u116 116),Z1874,Z1874⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4831 u112 112)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5266,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6895 u74 74),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u57 Z2102 57),Z3427⟩,⟨⟨Z387,(R (R Z5457 u91 91) u112 112),Z387,Z387⟩,⟨(R Z1282 u91 91),(R Z7146 u74 74),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2347 u125 125),(R Z4022 u112 112)⟩,⟨⟨Z663,(R Z5725 u112 112),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z7481 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,Z4711⟩,⟨⟨(R u65 Z853 65),Z6771,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1923 u69 69),(R u57 Z2947 57),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4956 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z6812,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z1975 u110 110),(R u126 Z3201 126)⟩,⟨⟨(R Z298 u69 69),Z5341,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z6941,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2188 u74 74) u110 110) u122 122),Z3519⟩,⟨⟨(R Z519 u43 43),(R Z5501 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,(R Z7225 u116 116),Z1461,Z1461⟩,Z2507,Z4303⟩,⟨⟨(R u7 Z723 7),(R Z5820 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R Z7710 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2826,Z4782⟩⟩,⟨⟨⟨Z35,Z5019,Z35,Z35⟩,⟨(R u84 Z1017 84),Z6859,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2013 71),Z3317⟩,⟨⟨(R u71 Z328 71),Z5378,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R Z7046 u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2255,Z3651⟩,⟨⟨Z579,(R Z5570 u112 112),Z579,Z579⟩,⟨Z1559,Z7300,Z1559,Z1559⟩,(R (R u114 Z2611 114) u122 122),Z4427⟩,⟨⟨Z774,Z6718,Z774,Z774⟩,⟨(R u36 Z1828 36),(R Z7780 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2863,(R Z4811 u91 91)⟩⟩,⟨⟨⟨Z88,Z5205,Z88,Z88⟩,⟨Z1064,(R Z6883 u116 116),Z1064,Z1064⟩,Z2059,Z3384⟩,⟨⟨(R u7 Z344 7),Z5415,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),(R Z7100 u74 74),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3866⟩,⟨⟨Z631,Z5629,Z631,Z631⟩,⟨Z1638,Z7427,Z1638,Z1638⟩,Z2671,Z4641⟩,⟨⟨(R Z809 u112 112),(R Z6743 u74 74),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1894,(R Z7821 u116 116),Z1894,Z1894⟩,Z2914,Z4851⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5290,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z6899 u74 74) u116 116),Z1103,Z1103⟩,(R u121 Z2119 121),Z3445⟩,⟨⟨(R u65 Z424 65),(R Z5465 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7153 u74 74),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2426 u43 43) u63 63),Z4042⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5736 u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z7547,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2766 u125 125),(R Z4736 u91 91)⟩,⟨⟨Z869,Z6780,Z869,Z869⟩,Z1931,(R u121 Z2963 121),(R Z4884 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4964 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z6818,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1984 7),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z309 7),Z5347,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z6994 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2222 107),Z3546⟩,⟨⟨Z547,Z5511,Z547,Z547⟩,⟨Z1484,Z7265,Z1484,Z1484⟩,(R u121 (R u114 Z2541 114) 121),(R Z4318 u91 91)⟩,⟨⟨(R u71 Z739 71),Z5835,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1805 107),(R Z7741 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2847 u63 63),Z4788⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6864,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2021 71),Z3323⟩,⟨⟨(R u71 Z332 71),Z5392,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z7051 u74 74) u116 116),Z1210,Z1210⟩,(R u36 Z2259 36),Z3752⟩,⟨⟨Z589,Z5598,Z589,Z589⟩,⟨(R u127 Z1588 127),(R Z7357 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2620,Z4463⟩,⟨⟨Z780,Z6724,Z780,Z780⟩,⟨(R u36 Z1832 36),Z7800,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z2868 127),Z4818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5215 u91 91) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u69 69),(R Z6887 u74 74),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R Z2079 u100 100),Z3390⟩,⟨⟨(R u71 Z364 71),(R Z5432 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z7113 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2321 u61 61) u173 173),(R Z3947 u112 112)⟩,⟨⟨(R Z646 u69 69),Z5645,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1649,(R Z7446 u28 28),Z1649,Z1649⟩,(R (R Z2688 u20 20) u50 50),(R Z4659 u112 112)⟩,⟨⟨(R u1 Z817 1),Z6751,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z7828 u116 116),Z1902,Z1902⟩,(R Z2926 u116 116),Z4857⟩⟩,⟨⟨⟨Z269,Z5308,Z269,Z269⟩,⟨(R Z1123 u94 94),Z6906,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2126 121),Z3470⟩,⟨⟨(R u65 Z431 65),(R Z5470 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z7163 u74 74),Z1352,Z1352⟩,(R u107 Z2440 107),Z4115⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5761 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z7610 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2771 u125 125),Z4741⟩,⟨⟨(R u84 Z891 84),Z6784,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u57 Z3033 57),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4983,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R Z6841 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1992 7),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z315 7),Z5365,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z7016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 Z2236 107) u123 123),Z3606⟩,⟨⟨Z553,Z5540,Z553,Z553⟩,⟨(R (R Z1495 u94 94) u125 125),Z7273,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2548 121),(R Z4350 u91 91)⟩,⟨⟨(R u71 Z746 71),Z5864,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1820 36),(R (R Z7752 u28 28) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2851 u63 63),Z4794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5049,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,Z6868,Z1038,Z1038⟩,(R u36 Z2035 36),Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5399 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R Z7074 u74 74),Z1217,Z1217⟩,(R u107 Z2271 107),Z3757⟩,⟨⟨(R Z594 u74 74),(R Z5610 u112 112),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R Z1600 u91 91),Z7378,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2652,Z4543⟩,⟨⟨Z795,(R Z6731 u74 74),Z795,Z795⟩,⟨(R u36 Z1836 36),(R Z7806 u116 116),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2885,Z4824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5228 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z6891 u28 28) u74 74),Z1077,Z1077⟩,Z2083,Z3417⟩,⟨⟨(R u71 Z368 71),(R Z5440 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z7126 u74 74) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2342 u110 110) u125 125),(R Z3990 u91 91)⟩,⟨⟨Z652,(R Z5710 u112 112),Z652,Z652⟩,⟨(R Z1656 u94 94),Z7461,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4698⟩,⟨⟨(R u65 Z845 65),Z6759,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u69 69),(R Z7844 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2940 57),Z4864⟩⟩,⟨⟨⟨Z289,(R Z5319 u91 91),Z289,Z289⟩,⟨(R Z1128 u94 94),Z6912,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3491⟩,⟨⟨Z456,(R Z5485 u91 91),Z456,Z456⟩,⟨(R u84 Z1434 84),(R (R Z7172 u74 74) u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2459,(R Z4227 u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z5769 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1725 36),Z7618,(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u126 Z2807 126),Z4748⟩,⟨⟨(R u84 Z902 84),Z6788,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1954,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4947,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z6799,Z917,Z917⟩,Z1969,(R (R Z3120 u122 122) u123 123)⟩,⟨⟨(R Z294 u69 69),(R Z5325 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1139 7),Z6935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2183 u110 110) u122 122),Z3505⟩,⟨⟨Z514,(R (R Z5492 u91 91) u112 112),Z514,Z514⟩,⟨(R u84 Z1440 84),Z7203,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4262⟩,⟨⟨(R u7 Z719 7),Z5784,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z7673,Z1756,Z1756⟩,(R u126 (R u114 Z2816 114) 126),Z4774⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5014 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z6856,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2007 71),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z321 71),Z5374,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z7029 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2242,Z3645⟩,⟨⟨Z564,(R Z5567 u112 112),Z564,Z564⟩,⟨Z1554,(R Z7288 u116 116),Z1554,Z1554⟩,(R (R (R u114 Z2607 114) u116 116) u122 122),Z4411⟩,⟨⟨Z769,Z6715,Z769,Z769⟩,⟨(R u36 Z1825 36),Z7776,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 Z2859 127),(R Z4803 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z6876 u116 116),Z1054,Z1054⟩,(R u36 Z2047 36),Z3375⟩,⟨⟨(R u7 Z341 7),Z5410,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,(R Z7084 u74 74),Z1224,Z1224⟩,Z2308,Z3824⟩,⟨⟨Z625,(R Z5625 u112 112),Z625,Z625⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7416,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2663 u116 116) u123 123),Z4581⟩,⟨⟨(R Z806 u112 112),(R Z6740 u74 74),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1879,(R Z7815 u116 116),Z1879,Z1879⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5270 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6896 u74 74),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2112 107) 121),Z3428⟩,⟨⟨(R u1 Z389 1),(R Z5459 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z7147 u74 74),Z1288,Z1288⟩,Z2401,Z4030⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5728,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z7486 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2758,Z4722⟩,⟨⟨(R u65 Z854 65),Z6772,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1924,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4958 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z6813,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1976 u110 110),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z304 7),Z5342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z6944 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2216 107),Z3521⟩,⟨⟨(R u107 Z523 107),(R Z5503 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7227,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2518 57),Z4305⟩,⟨⟨(R u7 Z725 7),(R Z5821 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1768 36),Z7713,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2828,(R Z4784 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5029 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6860,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2016 71),Z3319⟩,⟨⟨(R u71 Z329 71),Z5379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R Z7048 u74 74),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u36 Z2256 36),Z3661⟩,⟨⟨Z580,Z5579,Z580,Z580⟩,⟨(R Z1579 u63 63),Z7302,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R u114 Z2612 114) u116 116) u122 122),Z4430⟩,⟨⟨Z777,Z6719,Z777,Z777⟩,⟨(R u36 Z1829 36),Z7797,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2864,Z4813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z6884 u74 74),Z1067,Z1067⟩,Z2072,Z3385⟩,⟨⟨(R u71 Z361 71),(R (R Z5424 u91 91) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z7102 u74 74),Z1228,Z1228⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨Z632,Z5630,Z632,Z632⟩,⟨Z1640,(R Z7432 u116 116),Z1640,Z1640⟩,(R u36 Z2672 36),Z4643⟩,⟨⟨(R Z810 u112 112),(R Z6745 u74 74),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1897,Z7823,Z1897,Z1897⟩,Z2920,(R Z4852 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5293 u112 112),Z247,Z247⟩,⟨Z1105,(R Z6900 u74 74),Z1105,Z1105⟩,(R u121 (R u107 Z2121 107) 121),Z3446⟩,⟨⟨(R u65 Z427 65),(R (R Z5466 u91 91) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7156 u74 74) u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2427 u43 43) u63 63),(R Z4094 u112 112)⟩,⟨⟨Z680,Z5745,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z7550 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2767 u125 125),Z4737⟩,⟨⟨(R Z885 u20 20),Z6781,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1937,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4885 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4972 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z6822,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1986 7),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z310 7),Z5348,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z6996 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2224 107),Z3547⟩,⟨⟨Z548,(R Z5514 u112 112),Z548,Z548⟩,⟨Z1485,Z7266,Z1485,Z1485⟩,(R u121 (R u114 Z2542 114) 121),(R Z4319 u91 91)⟩,⟨⟨(R u71 Z740 71),(R Z5845 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1808 107),(R Z7743 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2848,Z4789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5037 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6865,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2022 71),Z3326⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5394,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1212,(R (R Z7058 u28 28) u74 74),Z1212,Z1212⟩,(R u36 Z2260 36),Z3753⟩,⟨⟨Z590,Z5600,Z590,Z590⟩,⟨(R u127 Z1589 127),Z7365,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2623,Z4514⟩,⟨⟨Z783,Z6725,Z783,Z783⟩,⟨(R u36 Z1833 36),(R Z7801 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z2869 127),(R Z4819 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5217 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u69 69),(R Z6888 u74 74),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2080 u112 112),Z3412⟩,⟨⟨(R u71 Z365 71),(R Z5433 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z7116 u74 74) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2332,Z3963⟩,⟨⟨(R Z647 u69 69),Z5648,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1651,(R Z7448 u28 28),Z1651,Z1651⟩,Z2719,(R Z4662 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z6754 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z7830 u116 116),Z1903,Z1903⟩,(R Z2927 u116 116),Z4860⟩⟩,⟨⟨⟨Z270,Z5310,Z270,Z270⟩,⟨(R Z1124 u94 94),Z6909,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2128 121),Z3471⟩,⟨⟨(R Z436 u74 74),(R Z5471 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1358,(R Z7164 u74 74),Z1358,Z1358⟩,(R u127 Z2441 127),(R Z4195 u91 91)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5764,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1712,Z7613,Z1712,Z1712⟩,(R u126 Z2800 126),Z4743⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z6785,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3071,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R Z6843 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1993 7),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z316 7),(R Z5366 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z7017,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u107 Z2238 107) u123 123),Z3609⟩,⟨⟨Z555,(R Z5544 u112 112),Z555,Z555⟩,⟨(R (R Z1496 u94 94) u125 125),Z7274,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2550 121),(R Z4351 u91 91)⟩,⟨⟨(R u71 Z748 71),Z5866,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1821 36),(R Z7754 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2852,Z4795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5052,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z6869,Z1044,Z1044⟩,(R u36 Z2036 36),Z3355⟩,⟨⟨(R u7 Z337 7),(R Z5400 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z7075 u74 74),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2272 107),Z3800⟩,⟨⟨Z597,Z5612,Z597,Z597⟩,⟨Z1606,(R Z7381 u116 116),Z1606,Z1606⟩,Z2655,Z4545⟩,⟨⟨Z796,(R Z6732 u74 74),Z796,Z796⟩,⟨(R u36 Z1837 36),Z7808,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2888,Z4827⟩⟩,⟨⟨⟨Z141,Z5233,Z141,Z141⟩,⟨Z1079,(R Z6892 u74 74),Z1079,Z1079⟩,(R u57 Z2089 57),Z3422⟩,⟨⟨(R u71 Z369 71),(R Z5441 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R Z7132 u28 28) u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2344 u110 110) u125 125),Z4006⟩,⟨⟨Z653,Z5713,Z653,Z653⟩,⟨(R Z1658 u94 94),(R Z7466 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4699⟩,⟨⟨(R u65 Z847 65),Z6760,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u69 69),(R Z7846 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2941 57),Z4865⟩⟩,⟨⟨⟨Z290,(R (R Z5320 u91 91) u112 112),Z290,Z290⟩,⟨Z1129,(R Z6915 u116 116),Z1129,Z1129⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3498⟩,⟨⟨Z459,(R Z5486 u91 91),Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z7192 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2463,Z4243⟩,⟨⟨(R u7 Z710 7),(R Z5770 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z7636,Z1743,Z1743⟩,(R u126 (R u114 Z2809 114) 126),Z4749⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z6790,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,Z1956,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4937 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4949,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R Z6804 u116 116),Z928,Z928⟩,(R Z1971 u110 110),(R (R (R Z3121 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z295 u69 69),(R Z5333 u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1141 7),(R Z6936 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3506⟩,⟨⟨(R Z515 u43 43),(R Z5499 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1443 u91 91),Z7204,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R (R Z2479 u64 64) u176 176),(R Z4286 u112 112)⟩,⟨⟨(R u7 Z720 7),Z5786,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),Z7698,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z2818 126),Z4776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5016,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z6857,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2010 71),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z322 71),(R Z5375 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z7040 u74 74),Z1182,Z1182⟩,(R u36 Z2253 36),Z3647⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5568 u112 112),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1556,(R Z7292 u116 116),Z1556,Z1556⟩,(R (R (R u114 Z2608 114) u116 116) u122 122),Z4413⟩,⟨⟨Z770,Z6716,Z770,Z770⟩,⟨(R u36 Z1826 36),Z7777,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u127 Z2860 127),(R Z4805 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5201 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z6879 u116 116),Z1056,Z1056⟩,(R u36 Z2048 36),Z3378⟩,⟨⟨(R u7 Z342 7),Z5412,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z7090 u74 74),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2310,Z3825⟩,⟨⟨Z628,Z5627,Z628,Z628⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7418,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2664 u116 116) u123 123),Z4582⟩,⟨⟨(R Z807 u112 112),(R Z6741 u74 74),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1888,(R Z7817 u116 116),Z1888,Z1888⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4836⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6897 u74 74),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2115 121),Z3430⟩,⟨⟨(R u1 Z392 1),(R Z5461 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7150 u74 74) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2423 u43 43),Z4034⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5730,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z7488 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2761,Z4723⟩,⟨⟨(R u65 Z856 65),Z6774,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1925,(R u121 Z2961 121),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4961 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R Z6816 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1977,(R u127 Z3246 127)⟩,⟨⟨(R u7 Z305 7),Z5344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z6964,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2217 107),Z3524⟩,⟨⟨(R Z540 u91 91),(R Z5504 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7250 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 (R u114 Z2535 114) 121),Z4307⟩,⟨⟨(R u71 Z733 71),Z5830,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1771 36),Z7714,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2829,Z4785⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5031,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6861 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2018 71),Z3321⟩,⟨⟨(R u71 Z330 71),Z5380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z7049 u74 74),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u36 Z2257 36),Z3663⟩,⟨⟨Z581,Z5582,Z581,Z581⟩,⟨Z1582,(R Z7305 u116 116),Z1582,Z1582⟩,Z2613,(R Z4443 u112 112)⟩,⟨⟨Z778,Z6720,Z778,Z778⟩,⟨(R u36 Z1830 36),Z7798,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z2865 127),Z4815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5211 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),(R Z6885 u74 74),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2077 u100 100) u112 112),Z3386⟩,⟨⟨(R u71 Z362 71),(R Z5428 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R (R Z7105 u74 74) u116 116),Z1232,Z1232⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3895⟩,⟨⟨Z635,(R Z5635 u112 112),Z635,Z635⟩,⟨Z1641,Z7437,Z1641,Z1641⟩,(R u36 Z2674 36),(R Z4654 u112 112)⟩,⟨⟨Z811,(R (R Z6746 u74 74) u116 116),Z811,Z811⟩,⟨Z1899,Z7824,Z1899,Z1899⟩,Z2924,Z4855⟩⟩,⟨⟨⟨Z267,(R Z5296 u112 112),Z267,Z267⟩,⟨Z1114,Z6903,Z1114,Z1114⟩,(R u121 (R u107 Z2123 107) 121),Z3449⟩,⟨⟨(R u65 Z428 65),(R Z5468 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z7158 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R u107 Z2438 107),Z4102⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5748,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),Z7605,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2769 u125 125),Z4738⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z6782,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u57 Z3020 57),(R Z4886 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4977,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z6832,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u7 Z1987 7),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z312 7),Z5350,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),Z7009,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2226 107),Z3548⟩,⟨⟨Z550,Z5519,Z550,Z550⟩,⟨Z1487,Z7267,Z1487,Z1487⟩,(R u121 Z2544 121),(R Z4339 u91 91)⟩,⟨⟨(R u71 Z742 71),(R Z5848 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R (R Z7746 u28 28) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2849 u63 63),Z4791⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5039 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6866,Z1023,Z1023⟩,(R u71 Z2023 71),Z3351⟩,⟨⟨Z334,Z5395,Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z7063 u74 74),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2261,Z3754⟩,⟨⟨Z591,Z5606,Z591,Z591⟩,⟨(R u127 Z1594 127),Z7372,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2632,Z4535⟩,⟨⟨Z785,Z6726,Z785,Z785⟩,⟨(R u36 Z1834 36),Z7802,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2874,Z4821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5219 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u69 69),(R Z6889 u74 74),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R Z2081 u100 100) u112 112),Z3413⟩,⟨⟨(R u71 Z366 71),(R Z5435 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z7121 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2334,Z3974⟩,⟨⟨(R Z649 u69 69),Z5650,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1654 u94 94),Z7454,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2735,(R Z4666 u112 112)⟩,⟨⟨(R u65 Z840 65),Z6756,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z7832 u116 116),Z1905,Z1905⟩,(R Z2929 u116 116),(R Z4861 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z5316 u91 91),Z287,Z287⟩,⟨(R Z1126 u94 94),Z6910,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2136,Z3472⟩,⟨⟨Z452,(R (R Z5481 u91 91) u112 112),Z452,Z452⟩,⟨Z1359,(R (R Z7165 u74 74) u116 116),Z1359,Z1359⟩,(R u127 (R u107 Z2444 107) 127),Z4211⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5765,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1713 36),Z7614,(R u36 Z1713 36),(R u36 Z1713 36)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4744 u112 112)⟩,⟨⟨(R u114 Z897 114),Z6786,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1951,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R (R Z6846 u28 28) u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1995 7),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z317 7),Z5369,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z7018,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u107 Z2239 107) u123 123),Z3610⟩,⟨⟨Z557,Z5549,Z557,Z557⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7276 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2551 121),(R Z4359 u91 91)⟩,⟨⟨(R u71 Z749 71),Z5869,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1822 36),(R Z7759 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z2853 127),Z4796⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5054,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z6872 u116 116),Z1046,Z1046⟩,(R u36 Z2041 36),Z3357⟩,⟨⟨(R u7 Z338 7),(R Z5401 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z7077 u74 74),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2278 107),Z3818⟩,⟨⟨Z599,Z5613,Z599,Z599⟩,⟨Z1614,(R Z7390 u116 116),Z1614,Z1614⟩,Z2658,Z4547⟩,⟨⟨Z798,(R Z6735 u74 74),Z798,Z798⟩,⟨(R u36 Z1838 36),Z7809,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2897,Z4828⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5237,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R Z6893 u74 74),Z1082,Z1082⟩,(R u57 Z2091 57),Z3424⟩,⟨⟨(R u71 Z370 71),(R Z5454 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z7140 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2345 u110 110) u125 125),Z4010⟩,⟨⟨Z654,Z5714,Z654,Z654⟩,⟨(R u1 Z1663 1),Z7469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4702⟩,⟨⟨(R u65 Z849 65),(R Z6762 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1921 u69 69),(R u57 Z2945 57),Z4866⟩⟩,⟨⟨⟨Z291,(R Z5322 u91 91),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z6922 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3500⟩,⟨⟨Z460,(R (R Z5489 u91 91) u112 112),Z460,Z460⟩,⟨(R u84 Z1437 84),Z7195,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2472,Z4247⟩,⟨⟨(R u7 Z713 7),(R Z5771 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1744 114),Z7667,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u126 Z2812 126),Z4768⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z6791 u116 116),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,Z1957,Z3116,Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24515 ok24515)
