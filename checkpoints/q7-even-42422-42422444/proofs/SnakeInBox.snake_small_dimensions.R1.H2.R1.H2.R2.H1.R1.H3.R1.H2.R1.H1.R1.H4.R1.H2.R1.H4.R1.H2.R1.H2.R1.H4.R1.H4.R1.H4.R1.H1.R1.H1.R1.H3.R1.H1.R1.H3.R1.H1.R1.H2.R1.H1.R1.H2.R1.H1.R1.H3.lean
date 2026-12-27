import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900822189115768890) (lf 130849266401342) (lf 57349)) (node (lf 87046201075363972919787536) (lf 8486367067296275890234) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 1103472078054785036) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 7305649318299359805448) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 110511187370117) (lf 136347495776263) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416589991) (lf 8486529200181396406336) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300482) (lf 1130494776270176282) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584153648) (lf 765688908372852748) (lf 7584153648) (lf 7584153648))) (node (node (lf 1812127763) (lf 8855446045267516456984) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 8486511192379956658252) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1130514568285077542) (lf 5704933443) (lf 5704933443)) (node (lf 17248952545) (lf 909809594007109654) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094446217) (lf 1008908577555300404) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115739) (lf 9150621011627589025888) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 134705073340478) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 8781541983078813581350) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 1116998268757737483) (lf 999907975907491910) (lf 1597573)) (node (lf 2885984291) (lf 8043735281518988918842) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 134699570495500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 74772696776712) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758505101) (lf 1026904284635496472) (lf 13758505101) (lf 13758505101)) (node (lf 58827831877675) (lf 8412634141893413404744) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738501) (lf 1130494776672829472) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 1071933684510818316) (lf 2007219) (lf 2007219))) (node (node (lf 29138736029701) (lf 1080947481909264408) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460911) (lf 9150566961834990714964) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 1103492970789290026) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227913) (lf 909811792090742810) (lf 3227913) (lf 3227913))) (node (node (lf 12550660251) (lf 109959619084340) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 1117019159479009382) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195679) (lf 1103492972668338246) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 882798991359115306) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 1080976068271767563) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1008908579568877626) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 138001058529300) (lf 15503794375) (lf 15503794375)) (node (lf 58830449360938) (lf 1071931485487562760) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302673) (lf 8486367048604578218008) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8855419050058031251528) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 1103503965234642976) (lf 1827023) (lf 1827023)) (node (lf 66528440295513) (lf 7453376399873705295892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256524826167014998022) (lf 864785693569187884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 1035944470984310868) (lf 3557187619) (lf 3557187619)) (node (lf 14094483606) (lf 1103492971191943216) (lf 14094483606) (lf 14094483606)) (node (lf 3195157) (lf 891800693055733792) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1008926169741606964) (lf 14832279693) (lf 14832279693)) (node (lf 140750441808032) (lf 1103469878763061256) (lf 140750441808032) (lf 140750441808032)) (node (lf 15101304993) (lf 134705073340504) (lf 15101304993) (lf 15101304993)) (node (lf 3342703) (lf 891809489148756016) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 1035951068658057312) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 8265042170506912530496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1130500273559961622) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 8191020978444014092300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288604689) (lf 8043735262827291246616) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 9150620998433449492552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758963857) (lf 1130512369127571492) (lf 13758963857) (lf 13758963857)) (node (lf 2105565) (lf 747680007421476886) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768329) (lf 8486484153190006341676) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416508055) (lf 8855473103149164445786) (lf 12416508055) (lf 12416508055)) (node (lf 52232909840411) (lf 134703731900490) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 891802892078989348) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 125352782102580) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1130512367248523272) (lf 14161633475) (lf 14161633475)) (node (lf 57181383442500) (lf 7305577260705321746440) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116976279532273688) (lf 999910180299456586) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 548869) (lf 102263641948218) (lf 8781541999571487998020) (lf 548869)) (node (lf 106113677910169) (lf 864793391492759610) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 1130496974353940492) (lf 117111747322053) (lf 117111747322053)) (node (lf 4353927054535982366758) (lf 747672311913824264) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 7379382255801213173892) (lf 1117024657037197323) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 1035933474525855808) (lf 11879620745) (lf 11879620745)) (node (lf 119860593516738) (lf 137999044558874) (lf 119860593516738) (lf 119860593516738)) (node (lf 17248952497) (lf 909828289194442764) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403094675) (lf 1026904285038542872) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 8855464088253328293964) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 134701315325990) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 82470352125974) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 105560230330420) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34088820293658) (lf 9150666047623862812768) (lf 34088820293658) (lf 34088820293658)) (node (lf 1810645) (lf 134706147213374) (lf 1810645) (lf 1810645)) (node (lf 3211583) (lf 1071947978162110502) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1071967769371279434) (lf 1335443)) (node (lf 3422904355) (lf 9150539925943575281722) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1103464382010146836) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 882780300735184904) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835717) (lf 1116976278525083672) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 918844283602698312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480269) (lf 134702523744288) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 675621313871790100) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 1116987273641361452) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 1008922871877861460) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 1130525563669954602) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 8781559990880253329434) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 1035940071326974004) (lf 14698373275) (lf 14698373275)) (node (lf 11732696719070832476190) (lf 1117019159881777254) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 1130525565549002822) (lf 14967070879) (lf 14967070879)) (node (lf 3293515) (lf 891806191687614506) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 1035944469373550603) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 1026922978078392378) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1130512368053829652) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 8265042148516679974936) (lf 1433735) (lf 1433735)) (node (lf 26391299309580) (lf 8486511190180933402696) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040714443) (lf 1130534359092019232) (lf 16040714443) (lf 16040714443)) (node (lf 8121024600) (lf 8191264177221939052564) (lf 8121024600) (lf 8121024600))) (node (node (lf 1252017190627065862) (lf 8265042159511796252716) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1532083) (lf 9150666041026793046100) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 1103503966308384816) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 87967910264864) (lf 3277079) (lf 3277079))) (node (node (lf 120956615032972) (lf 1117012562409111604) (lf 120956615032972) (lf 120956615032972)) (node (lf 5033730115) (lf 1103473177297993736) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 138004682096728) (lf 6913040483) (lf 6913040483)) (node (lf 3219847) (lf 1071953475720118320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 1324114368627269638) (lf 900825487046672448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1663051) (lf 1130511268676403222) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 675616915825278988) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187981) (lf 954846691000483864) (lf 1187981) (lf 1187981)) (node (lf 4228259887) (lf 109959619362888) (lf 4228259887) (lf 4228259887)) (node (lf 16175079625) (lf 134701181108260) (lf 16175079625) (lf 16175079625)) (node (lf 1153058959936815324) (lf 8781442895090918227990) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 48930482233365) (lf 1008900882987483180) (lf 48930482233365) (lf 48930482233365)) (node (lf 101167016493206) (lf 1117012562409242714) (lf 101167016493206) (lf 101167016493206)) (node (lf 51683154018330) (lf 16443179112) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211559) (lf 7453250308979743342630) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 126452293746740) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 137997836812296) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 6493929528659879837704) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116987274648551468) (lf 130854232637544) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548875) (lf 102263642112058) (lf 1071964470836396100) (lf 548875)) (node (lf 12953329809) (lf 8486403096093294919738) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853765) (lf 137998105034764) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704518) (lf 792708308187611144) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 614411) (lf 7527046284777389129752) (lf 614411) (lf 614411)) (node (lf 101166882275492) (lf 1080969471202246720) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167988748) (lf 1130514567479771162) (lf 5167988748) (lf 5167988748)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 1035911484293300248) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 1035940072937799756) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 1130500274902138922) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7453223280784909303834) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 954873077803057204) (lf 1269787) (lf 1269787)) (node (lf 137451504287914) (lf 1035953267077333092) (lf 137451504287914) (lf 137451504287914)) (node (lf 69825498701915) (lf 1130514570298343492) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326271) (lf 909828291207708714) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1089541) (lf 1080973870792310856) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 8855419042361449857082) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1130491477332590612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 8191246156226359771144) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 253969) (lf 8486340027006813945880) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 8486457146985404858440) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1103489671583268896) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 720657310145576980) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 8043618180232095678508) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 8486529211176512684116) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 134702523875376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 765699903489130528) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952621714) (lf 981901273039798324) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362584096) (lf 1117024657439916144) (lf 4362584096) (lf 4362584096)) (node (lf 6510329944) (lf 1130534361642156102) (lf 6510329944) (lf 6510329944)) (node (lf 3293535) (lf 8781559999676346351658) (lf 3293535) (lf 3293535)))) (node (node (node (lf 11074117765) (lf 1117009263874179083) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 1035930177333149754) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 137998642249748) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 8855337958876459368472) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 1008916276150272072) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214409) (lf 1103478676735262756) (lf 13893214409) (lf 13893214409)) (node (lf 16712106168) (lf 7453178242589612261398) (lf 16712106168) (lf 16712106168))) (node (node (lf 10671562903) (lf 9150503889449974857772) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 1008926170412744794) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1103512762401538096) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 7453250307880231714852) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 123152416636980) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1130500272620437512) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 134706147213416) (lf 15504023779) (lf 15504023779)) (node (lf 918817895927611416) (lf 909834889216999492) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 40133852274697) (lf 1117018060974129252) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433767) (lf 9150539929242110165056) (lf 1433767) (lf 1433767)) (node (lf 58829979623499) (lf 134700241453078) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436039342) (lf 828752500785184780) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879587985) (lf 8265123213309972791320) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8265096220299510841420) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069697327304) (lf 1103478676869480486) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 69826438225983) (lf 909809593067487254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954929301) (lf 9150620983040286703660) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 1117012562812010586) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 134703328297022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 909828290939273254) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 1117024657037197364) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1103512759717183496) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 675614716802023432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 125351036878859) (lf 107759119401022) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105560230330379) (lf 909835983359918150) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 8043699252721969889338) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311429) (lf 1103492968776024076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1071957875511640072) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017446539126980612) (lf 774702705905336344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 1080969472141819968) (lf 101166882259080) (lf 101166882259080)) (node (lf 14832738507) (lf 137999044902938) (lf 14832738507) (lf 14832738507)) (node (lf 64877763379250) (lf 891789699013197836) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7748434236364146507923) (lf 1080947480969691160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 8265123246295321624660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 138000118300714) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 7453277323980437848090) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1035937872303685684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244511) (lf 9150666049822886068324) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424664121374) (lf 134703328591940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 1071957877793341482) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 109960223506504) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 8486511182484352008250) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 1130496974890811412) (lf 13490512067) (lf 13490512067)) (node (lf 58830516477995) (lf 909801898499457032) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 837753102030815256) (lf 647199) (lf 647199)) (node (lf 102266125508770) (lf 954873080621727816) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731143) (lf 1103492970118201376) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 909828289731313684) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 837764097147093036) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 1026937271729553492) (lf 132504104607889) (lf 132504104607889)) (node (lf 14161600663) (lf 1103489672657010736) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 909815090625626144) (lf 3260687) (lf 3260687))) (node (node (lf 14832328845) (lf 116555346772020) (lf 14832328845) (lf 14832328845)) (node (lf 141300197630113) (lf 1130484879457419272) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321437) (lf 134703731245130) (lf 15101321437) (lf 15101321437)) (node (lf 3309929) (lf 1071957878195994672) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 119855827992666) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 9150666026733141884986) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1103469879702585366) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 7231790286609372577804) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 8412634115505134338072) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 9150611991234194735176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174932169) (lf 134701180764196) (lf 16174932169) (lf 16174932169)) (node (lf 2056429) (lf 7453223278585886048278) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 8855392013067104190508) (lf 1253401) (lf 1253401)) (node (lf 29140413874196) (lf 8855464095949909688410) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426767385) (lf 134703329247300) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 909828290805055524) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 1035953265466703924) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 137997836599304) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (node (lf 1026904286984699928) (lf 108863999901766) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 9740205143286557491204) (lf 1117019160485757030) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 9150566950839874437184) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 137998776467478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913457) (lf 7453232280287582666764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 981868290106933272) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150539935839179931724) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069697294480) (lf 1103489671985922086) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 69826371108926) (lf 7453376400973216923670) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 101715631349911) (lf 94566456573996) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 9150612004428334268512) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 134703730999358) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 7453367402570055188518) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 7527136375461634375738) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681079912863791333380) (lf 1130485979237498892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 828750301493461000) (lf 61029942616135) (lf 61029942616135)) (node (lf 136347495333895) (lf 111056580591678) (lf 136347495333895) (lf 136347495333895)))))) (node (node (node (node (node (lf 90117) (lf 981886982408585274) (lf 7453376426261984362564) (lf 90117)) (node (lf 10805829785) (lf 864793390150582330) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 1130493675819008012) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 738665111585325064) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490004101) (lf 136347495776267) (lf 13490004101) (lf 13490004101)) (node (lf 11879637129) (lf 1026926275271098432) (lf 11879637129) (lf 11879637129)) (node (lf 113263389532354) (lf 1130496975293464602) (lf 113263389532354) (lf 113263389532354)) (node (lf 17248952559) (lf 828759097855049740) (lf 17248952559) (lf 17248952559))) (node (node (lf 3422773267) (lf 9150593950447406153752) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 9150593979034708475980) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 134701315194918) (lf 5704933395) (lf 5704933395)) (node (lf 17248952513) (lf 8191264178321450680342) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715631349897) (lf 102261695397940) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576050203) (lf 1035951068054077536) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 138003608223806) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 909818390100131878) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 105562176995392) (lf 1071965570348154950) (lf 1204359)) (node (lf 2886000675) (lf 8265096210403906191418) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 137998105378828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 7305793433487435923464) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552868493) (lf 1035911484024455192) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831894059) (lf 8486421118188385828936) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480325) (lf 1130496975696117792) (lf 15906480325) (lf 15906480325)) (node (lf 2056419) (lf 1071933684510949388) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 1116976278928293912) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 981901275455766612) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 1130514568553513002) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 909811793030365210) (lf 3260681) (lf 3260681))) (node (node (lf 14698143899) (lf 954875276826345524) (lf 14698143899) (lf 14698143899)) (node (lf 11732417495893935505438) (lf 126452293779558) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321423) (lf 1130514570432561222) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 882798992432857130) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 112158642372619) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 8486529196882861523002) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 137998641905684) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 999873891047030792) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 9150566955237920948296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 1130525562998865952) (lf 1958095) (lf 1958095)) (node (lf 66528373178456) (lf 891794095985967124) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1252017190694215698) (lf 9150449846254446313516) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3557187603) (lf 1080980466318524500) (lf 3557187603) (lf 3557187603)) (node (lf 14899789974) (lf 1130514568956166192) (lf 14899789974) (lf 14899789974)) (node (lf 3162391) (lf 891800694129475616) (lf 3162391) (lf 3162391))) (node (node (lf 87971266199692) (lf 1035947767908483124) (lf 87971266199692) (lf 87971266199692)) (node (lf 1153027619828400288) (lf 1130491476527284232) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 17248821409) (lf 16442523736) (lf 17248821409) (lf 17248821409)) (node (lf 3162487) (lf 891809490222497840) (lf 3162487) (lf 3162487)))) (node (node (node (lf 319495) (lf 1035951066443415563) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8412616123096857378880) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 138001058545686) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 666609717644263436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 1035937873914544200) (lf 1433647) (lf 1433647)) (node (lf 16175079629) (lf 1103492970386636836) (lf 16175079629) (lf 16175079629)) (node (lf 2007277) (lf 7453250300183650320406) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233367) (lf 9150566939844758159404) (lf 48930482233367) (lf 48930482233367)) (node (lf 12013854871) (lf 9150621008329054142554) (lf 12013854871) (lf 12013854871)) (node (lf 50033349713947) (lf 138002266783818) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 909817290588504100) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 126450951569460) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1103492968507588616) (lf 15235375299) (lf 15235375299)) (node (lf 57181383442468) (lf 7453151213295266594824) (lf 57181383442468) (lf 57181383442468)) (node (lf 837764092583575559) (lf 111063023288394) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 286727) (lf 102261695397899) (lf 909834883848290372) (lf 286727)) (node (lf 10805780625) (lf 7822320309438543102010) (lf 10805780625) (lf 10805780625)) (node (lf 125907840344261) (lf 1103478675124649996) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 7453250292487068925960) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 136348502573176) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 8855473088855513284672) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1130511268944838682) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837104) (lf 101164465717260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013707411) (lf 8855464059666025971736) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 9150611993433217990732) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 1071939182068957206) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 1116998268757737524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34088820228122) (lf 1117015861346893920) (lf 34088820228122) (lf 34088820228122)) (node (lf 1810637) (lf 138004682096702) (lf 1810637) (lf 1810637)) (node (lf 3244351) (lf 828759099868315690) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 1035937874518523976) (lf 8781650089261079969866) (lf 1597587)) (node (lf 6644129827) (lf 8412697184591615311930) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 1130485979774369812) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 8781532959386884407304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758734477) (lf 83571339853848) (lf 13758734477) (lf 13758734477)) (node (lf 90068884532267569981440010) (lf 8043735289215570313288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 138001058627616) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645284720644) (lf 94566456131628) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16174686381) (lf 8855446078252865290324) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653364932) (lf 134701583761450) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195149) (lf 7453232291282698944544) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 1080976068271767604) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 1117024657037197418) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 134703462809670) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 909820589123387434) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 1080980467862077524) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1035930175990972474) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1130514567077117972) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 8412616101106624823320) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 1008916274808094792) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972615) (lf 1130494776941264932) (lf 14966972615) (lf 14966972615)) (node (lf 17181909236) (lf 8781559987581718446100) (lf 17181909236) (lf 17181909236))) (node (node (lf 10268893331) (lf 8855337969871575646252) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 1080980467258097748) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 1130525564072607792) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 1071944679627096096) (lf 3293463) (lf 3293463))) (node (node (lf 120957017686156) (lf 119855223881780) (lf 120957017686156) (lf 120957017686156)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 134705073422430) (lf 7181475939) (lf 7181475939)) (node (lf 83571943604235) (lf 111063023042622) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1368199) (lf 125351439925259) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 9150503900445091135552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 1103490770423824406) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235982) (lf 6272586616372495335436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715081) (lf 8855392002071987912728) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 9150666034429723279432) (lf 7449485359) (lf 7449485359)) (node (lf 15101141137) (lf 1103512761596231716) (lf 15101141137) (lf 15101141137)) (node (lf 69826975227999) (lf 909828289865531414) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 48929945329673) (lf 1026915280154820652) (lf 48929945329673) (lf 48929945329673)) (node (lf 12349390998) (lf 119855224012890) (lf 12349390998) (lf 12349390998)) (node (lf 50033282596890) (lf 16845832296) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227943) (lf 7453277330577507614758) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 131948912394292) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1130525561388253192) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 828744803935240200) (lf 130307497435301) (lf 130307497435301)) (node (lf 1116987273641295883) (lf 891820483057057854) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 286739) (lf 900825487650652224) (lf 999906876395864132) (lf 286739)) (node (lf 15100813457) (lf 8855337977568157040698) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 1130511268005314572) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 882806691161735176) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1116998268758081600) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336164282380) (lf 137999044771866) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 882782498684698636) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 8855473066865280729112) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1117004865827848268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 134702523826218) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 981894675969933364) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451504287898) (lf 1080989262411546724) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825498701903) (lf 134703328460868) (lf 69825498701903) (lf 69825498701903)) (node (lf 3350935) (lf 101166478983210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 1117002666804314119) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 9150566947541339553850) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 1103472078591655956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196226605860028488) (lf 891787499989942280) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 385041) (lf 837753100688637976) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 954873079279550536) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 1130511269347491872) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7453232284685629177876) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 8264979109117012951084) (lf 10268876933) (lf 10268876933)) (node (lf 12953460881) (lf 1026937270387376212) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653250196) (lf 138001058758704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162383) (lf 792721502327144480) (lf 3162383) (lf 3162383))) (node (node (lf 10805797013) (lf 1008922871206674484) (lf 10805797013) (lf 10805797013)) (node (lf 4362469408) (lf 1103458883646619656) (lf 4362469408) (lf 4362469408)) (node (lf 53332622901280) (lf 134703731114058) (lf 53332622901280) (lf 53332622901280)) (node (lf 3318163) (lf 93465468403754) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 1008926172358901850) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 1080966172667363386) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1103512760522489876) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 6493920523659648335884) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837191354318982) (lf 9150485864056349065240) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 8486529204579442917448) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190349) (lf 1130500274499485732) (lf 15101190349) (lf 15101190349)) (node (lf 2056411) (lf 828750302432985110) (lf 2056411) (lf 2056411))) (node (node (lf 1253527) (lf 918828890439909420) (lf 1253527) (lf 1253527)) (node (lf 29140480991253) (lf 9150593986731289870426) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1130534360165761072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 765702102512386084) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 1080987063388209204) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 134702523547656) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 138004682096744) (lf 15369789635) (lf 15369789635)) (node (lf 954846692946640920) (lf 107764488405060) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 9739988966106397196292) (lf 1117018059967332363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 8486484164185122619456) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 137998776336406) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 7453223273088327909388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1319057) (lf 8412697165899917639704) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 8486457149184428113996) (lf 4228243495) (lf 4228243495)) (node (lf 1008919579920498832) (lf 1130500274633703462) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 69826908110942) (lf 7305793441184017317910) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 84122774184073) (lf 1035922480751755308) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515673) (lf 8486529217773582450784) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029609626) (lf 138001863180350) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293663) (lf 131949851967540) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1130534357481406472) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 675614717875765256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 126450682724363) (lf 909835981346619454) (lf 126450682724363) (lf 126450682724363))))) (node (node (node (node (lf 1106053) (lf 1080969471201902599) (lf 999907975236354118) (lf 1106053)) (node (lf 8265006124671624741008) (lf 8265060181606887161914) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 1130514566540247052) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 882780298319216648) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270329483274) (lf 9150359763266782461976) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1400875) (lf 1116998269160849472) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 1130534358689366042) (lf 15906480331) (lf 15906480331)) (node (lf 2056437) (lf 8781541968785162420236) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1116976278525526040) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 8486484175180238897236) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1103489672254357546) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426501148682) (lf 109958276907060) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956091) (lf 1080989263351119972) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 138001863475268) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211591) (lf 909820588183765034) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 954875280248963148) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1008908578226700346) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 1103478675661520916) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320979018) (lf 8781559980984648679432) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 647215) (lf 7379562404179991855128) (lf 647215) (lf 647215)) (node (lf 102266259726498) (lf 8265123239698251857992) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449862223) (lf 1130514567882424352) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 101165002588180) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 7379562415175108132908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8855301943827497320592) (lf 1035944469642133588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966907031) (lf 1130511270421233712) (lf 14966907031) (lf 14966907031)) (node (lf 3293455) (lf 87966836310048) (lf 3293455) (lf 3293455))) (node (node (lf 10805747853) (lf 1080980466318344244) (lf 10805747853) (lf 10805747853)) (node (lf 106115221553312) (lf 1103464381204840456) (lf 106115221553312) (lf 106115221553312)) (node (lf 17248821471) (lf 138002266128458) (lf 17248821471) (lf 17248821471)) (node (lf 3342697) (lf 909823886718648368) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7231862348606289805445) (lf 1117012562409111563) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 1080966173606936634) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1130491477466808342) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 7305577262904345001996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 8855355973274968883224) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 1026930674659786824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079631) (lf 137999715647524) (lf 16175079631) (lf 16175079631)) (node (lf 2056413) (lf 738672808166719510) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768341) (lf 9150539918246993887276) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557064724) (lf 9150612001129799385178) (lf 3557064724) (lf 3557064724)) (node (lf 12691900407449987481672) (lf 138001864130628) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211553) (lf 101166076330020) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 125351439925300) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1103489669972656136) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 7453115184498247565320) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1035911486239457304) (lf 108864000032838) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 9740205143287027277830) (lf 1117019159478976523) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 981890280339488832) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1130534358420930582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584202856) (lf 747674510937079820) (lf 7584202856) (lf 7584202856))) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 954875279644983372) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069563076752) (lf 1130511269750145062) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17249018097) (lf 891795195497594902) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094462601) (lf 9150666019036560490540) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 1026943868799320160) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 138002265882686) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 8191237165519779430438) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808763408) (lf 8043645209526441345082) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681115941660810297348) (lf 1103466580496564236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 7453205256490795139080) (lf 61029942616103) (lf 61029942616103)) (node (lf 136348502523956) (lf 111057654333502) (lf 136348502523956) (lf 136348502523956)))))) (node (node (node (node (node (lf 155653) (lf 1035930175722176523) (lf 891820484265033796) (lf 155653)) (node (lf 12953329823) (lf 8855301948771138011194) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 1130494775330652172) (lf 125907840311491) (lf 125907840311491)) (node (lf 4353927054535982596166) (lf 7453232278088559411208) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 10268844169) (lf 8456585227) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 9150611986836148224064) (lf 12416508041) (lf 12416508041)) (node (lf 119860593524939) (lf 1130500273828397082) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175194289) (lf 7305703363693911605260) (lf 16175194289) (lf 16175194289))) (node (node (lf 5570256915) (lf 1008889887871205400) (lf 5570256915) (lf 5570256915)) (node (lf 1071953480082866342) (lf 1008918475173527628) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1745107) (lf 137999850078246) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 909809595080851478) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 1116994970222805044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 1117015860944126048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 16442523710) (lf 1843421) (lf 1843421)) (node (lf 3309873) (lf 91266445148198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 105561572507659) (lf 999910174259609674) (lf 1335431)) (node (lf 3422871587) (lf 8486457139288823463994) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 1103512759985618956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 882780299661443080) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988677) (lf 83569997676568) (lf 11610988677) (lf 11610988677)) (node (lf 90067113590792198824411146) (lf 8855355999663247949896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 1103478676466827296) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 828744804740546580) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122309) (lf 1008900880973856812) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607919) (lf 8412724220483030745172) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 134701583630378) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293449) (lf 8191264180520473935898) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 981896874993221684) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608856825886) (lf 9150666050922397696102) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321375) (lf 134703462678598) (lf 15101321375) (lf 15101321375)) (node (lf 3162443) (lf 7453376411968333201450) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 1008922873824018516) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404707) (lf 1026922976736215098) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503843527) (lf 1103489670777962516) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 1071931485487693832) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 864774699795087384) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 981894678385999944) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 134700912672800) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 891794097059708948) (lf 8121139304) (lf 8121139304))) (node (node (lf 1252013892092182534) (lf 864785694911365164) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 3959840803) (lf 1117009263874359380) (lf 3959840803) (lf 3959840803)) (node (lf 122059885166742) (lf 134701986283568) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211543) (lf 909815091565248544) (lf 3211543) (lf 3211543))) (node (node (lf 120957017735316) (lf 119853881704500) (lf 120957017735316) (lf 120957017735316)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 16845176920) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3252619) (lf 909823887658270768) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 1324083581831888902) (lf 8486403099391829803072) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13490495625) (lf 137998776123414) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 1080973869248757832) (lf 3288719403) (lf 3288719403)) (node (lf 15101173905) (lf 134701180977188) (lf 15101173905) (lf 15101173905)) (node (lf 2007261) (lf 765694405930991638) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 981879285223211052) (lf 48929945346057) (lf 48929945346057)) (node (lf 12349489318) (lf 1035947769519194202) (lf 12349489318) (lf 12349489318)) (node (lf 51683154083914) (lf 16443179096) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227941) (lf 909817291662245924) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1080990361923141684) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1130514566271811592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531914428452) (lf 666607517547266056) (lf 55531914428452) (lf 55531914428452)) (node (lf 94565113888779) (lf 12348883032) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 155659) (lf 1116994971229945914) (lf 999906875724726340) (lf 155659)) (node (lf 12953329817) (lf 8265042167208377647162) (lf 12953329817) (lf 12953329817)) (node (lf 112713432342661) (lf 1130500272888872972) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 765686710423339016) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 136347898544139) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 9150620994035402981440) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1130512368456482842) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1071957875780075532) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 9150611964845915668504) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8855473095452583051340) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794259) (lf 1130534359494672422) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 7453205266386399789082) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 105561572507700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 32438948806682) (lf 8855473108646722584676) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 1103490773510832196) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 7453277332776530870314) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 1035937872303685643) (lf 122052770775128) (lf 1597603)) (node (lf 11208532131) (lf 8486484160886587736122) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1130488178797658132) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 7453376393276635529224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401540) (lf 8264979098121896673304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082665643) (lf 8265096218100487585864) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 134700912328736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 7084387488397454164012) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766673) (lf 9150593983432754987092) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364884) (lf 138000118644778) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 747685504979615776) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 1117004865827602484) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 131949851967594) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 138001997692998) (lf 1843297) (lf 1843297)) (node (lf 3211609) (lf 8191264189316566958122) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221568645) (lf 1117009263874179079) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 8855473085556978401338) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 134700107235348) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 8486403077401597247512) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 8855446071655795523656) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1103475378200330276) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 81370840498196) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268893331) (lf 9150485875051465343020) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 1117009264277127252) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 134701986414640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 7453232293481722200100) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1026943867054456884) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 1130496974085505032) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 138003608305758) (lf 7181492323) (lf 7181492323)) (node (lf 774702707851493400) (lf 12348883006) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1630343) (lf 1080989263955099748) (lf 1630343) (lf 1630343)) (node (lf 1368227) (lf 8265096213702441074752) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 1130512368188047382) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235950) (lf 7453178237092054122508) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1080973870188331080) (lf 3154468903) (lf 3154468903)) (node (lf 16174882961) (lf 1130534359360454692) (lf 16174882961) (lf 16174882961)) (node (lf 69826975227967) (lf 101165136805910) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48930482233353) (lf 9150611975841031946284) (lf 48930482233353) (lf 48930482233353)) (node (lf 11946737814) (lf 9150666044325327929434) (lf 11946737814) (lf 11946737814)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 792724799788285990) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 136347495776308) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 134699302060040) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260036) (lf 7305586267904576503816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 112155286732811) (lf 909834881834975294) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 548883) (lf 981890277923356679) (lf 1071964470836527172) (lf 548883)) (node (lf 15101075617) (lf 9150485882748046737466) (lf 15101075617) (lf 15101075617)) (node (lf 125908377247941) (lf 1103490769752735756) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008761233574) (lf 101164197281800) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9887652990688889487364) (lf 8264916047727113371672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101166211170440) (lf 105561572851776) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167939596) (lf 1130525562596212762) (lf 5167939596) (lf 5167939596)) (node (lf 811059) (lf 7453376395475658784780) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 9150620972045170425880) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 9150666036628746534988) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7453250302382673575962) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 1008916274136809524) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451504222362) (lf 1117018059967381604) (lf 137451504222362) (lf 137451504222362)) (node (lf 69825364451407) (lf 1103503967650562116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195205) (lf 999900283755282474) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 1117002667811340360) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 981886981804605498) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 1103473178103300116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076801099) (lf 909801897425715208) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647185) (lf 8855274908481676066840) (lf 647185) (lf 647185)) (node (lf 95669055742114) (lf 8855392028460266979400) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449731147) (lf 1103490771094913056) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8191102047635353419796) (lf 2007253) (lf 2007253))) (node (node (lf 14295441557) (lf 837764095804915756) (lf 14295441557) (lf 14295441557)) (node (lf 16174817457) (lf 8855464092651374805076) (lf 16174817457) (lf 16174817457)) (node (lf 14967005383) (lf 134701986070576) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 909828290536620064) (lf 3211535) (lf 3211535))) (node (node (lf 10805797005) (lf 1026937269984591924) (lf 10805797005) (lf 10805797005)) (node (lf 106115288670369) (lf 1130480481410842632) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510329888) (lf 138002265997386) (lf 6510329888) (lf 6510329888)) (node (lf 3162467) (lf 1071950177185234986) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 1035947770123173978) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1116994970223198266) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 828743704692031500) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 900803496814116888) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1026930673317609544) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174932173) (lf 134702523777060) (lf 16174932173) (lf 16174932173)) (node (lf 2056379) (lf 7453205264187376533526) (lf 2056379) (lf 2056379))) (node (node (lf 1237139) (lf 8265096202707324796972) (lf 1237139) (lf 1237139)) (node (lf 3557179428) (lf 1008926171754922074) (lf 3557179428) (lf 3557179428)) (node (lf 53332287234073) (lf 16443179070) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1117015860944044084) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 138001058430984) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 981868290710913048) (lf 1071964475802632260) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 79791760533807327459983364) (lf 125352782102539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1892519) (lf 981890278997311552) (lf 1892519) (lf 1892519)) (node (lf 58829979607107) (lf 1130525562327777302) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 738667310608580620) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1450129) (lf 8855419023669752184856) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 954875278302806092) (lf 7449468967) (lf 7449468967)) (node (lf 1080977173958426768) (lf 134701314981926) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 69826908110910) (lf 7453367393773962166294) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 101715094462613) (lf 1080958476085968940) (lf 101715094462613) (lf 101715094462613)) (node (lf 2039993) (lf 1026943867457142880) (lf 2039993) (lf 2039993)) (node (lf 9224362949183415074970) (lf 134703462531134) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 909818389160509478) (lf 3195179) (lf 3195179))) (node (node (lf 35736342700049) (lf 136347898544180) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021381) (lf 1103463281961631756) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820014244) (lf 7305604282303086018568) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 9060565044) (lf 108857557303358) (lf 9060565044) (lf 9060565044))))) (node (node (node (node (lf 1204357) (lf 1080969472745799744) (lf 108858631192646) (lf 1204357)) (node (lf 1335331) (lf 918836585679126586) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 134699570364428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 891787497708175368) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940485) (lf 900803493190074392) (lf 9731940485) (lf 9731940485)) (node (lf 32438747504683) (lf 7822338331533634011208) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 1103472079396962336) (lf 13758980237) (lf 13758980237)) (node (lf 2007267) (lf 909804096448970764) (lf 2007267) (lf 2007267))) (node (node (lf 29138736029715) (lf 83571340296216) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 981901274113589332) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1130511270018580522) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 101165405241370) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 1080973869248479284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 1117018060370149476) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321435) (lf 1103512763743715396) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 93464394448938) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 8855446063959214129210) (lf 15235113123) (lf 15235113123)) (node (lf 13893181639) (lf 1130500273425743892) (lf 13893181639) (lf 13893181639)) (node (lf 60480320978986) (lf 999873890375893000) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 81605370723245044590002182) (lf 8043645190834743672856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8412697192288196706376) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 134700912541728) (lf 1695947) (lf 1695947)) (node (lf 1684415537923154022) (lf 101165002719252) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 1237015) (lf 8043645201829859950636) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 14899888326) (lf 1103490772168654896) (lf 14899888326) (lf 14899888326)) (node (lf 3326223) (lf 882793494874718240) (lf 3326223) (lf 3326223))) (node (node (lf 14832378005) (lf 1117009263874179124) (lf 14832378005) (lf 14832378005)) (node (lf 140750441873584) (lf 1130485978969063432) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101321377) (lf 1103512764146368586) (lf 15101321377) (lf 15101321377)) (node (lf 3285391) (lf 882802289893998640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 119855828156506) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 1116994970625966138) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 1130494776001740822) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 9150503878454858579992) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 1035937872572366920) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101173961) (lf 1103489671851704356) (lf 15101173961) (lf 15101173961)) (node (lf 2105589) (lf 7305658333195195957270) (lf 2105589) (lf 2105589))) (node (node (lf 13745439023113) (lf 954857687458938924) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416606375) (lf 1026940570264436826) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 909817289648881700) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1080989262411497524) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1130511267736879112) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 630578720528236552) (lf 1876069) (lf 1876069)) (node (lf 1035911484024225803) (lf 1071965575314260038) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 9731907717) (lf 126452897923174) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 8412724209487914467392) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 1130491477735243802) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789796400) (lf 828755799320117260) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 3422724115) (lf 8486511163792654336024) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 9150566957436944203852) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 8191246163922941165590) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 1080958477025542188) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 1035951066711900256) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 16442392638) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 891803991590617126) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164884619280) (lf 8265006138411358617658) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342723) (lf 1130488178260787212) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 720650713075810312) (lf 65427989127207) (lf 65427989127207)) (node (lf 136347495333899) (lf 1071967769371164734) (lf 136347495333899) (lf 136347495333899)))))) (node (node (node (node (node (lf 286725) (lf 102261695397895) (lf 891820485338775620) (lf 286725)) (node (lf 15100813471) (lf 9150449853951027707962) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 1103475376589717516) (lf 125908377182403) (lf 125908377182403)) (node (lf 4058752127208773959718) (lf 747672310840082440) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 13490135177) (lf 1117024658043895920) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 1026926276613275712) (lf 12416589989) (lf 12416589989)) (node (lf 119860459299010) (lf 138001058578458) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175177905) (lf 792710506137124876) (lf 16175177905) (lf 16175177905))) (node (node (lf 10134659219) (lf 8486529178191163850776) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8486529206778466173004) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1130525563401519142) (lf 14698586323) (lf 14698586323)) (node (lf 1157561459784024256) (lf 8781559988681230073878) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 720660063086346376) (lf 1026926274868150324) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34088820293674) (lf 123153758896224) (lf 34088820293674) (lf 34088820293674)) (node (lf 14832804045) (lf 16845176894) (lf 14832804045) (lf 14832804045)) (node (lf 3162431) (lf 1071947978161979430) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597575) (lf 954873081225707592) (lf 111057654448202) (lf 1597575)) (node (lf 6644097059) (lf 8855392020763685584954) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167501956) (lf 1130534357749841932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 8191237149027105013768) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758472325) (lf 1080947480969248792) (lf 13758472325) (lf 13758472325)) (node (lf 90068884478223274941366282) (lf 9150503904843137646664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 1130500274231050272) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 7453160227091591118868) (lf 2056371) (lf 2056371))) (node (node (lf 10182836929063844724740) (lf 94565113954348) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 8486511196778003169364) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 138000118513706) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 909811794104107034) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 1008918473160097844) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719620923834398) (lf 1080990362862747750) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14967070927) (lf 138001997561926) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 891806190613872682) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 1035944471588290644) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 9150611983537613340730) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1103490770289606676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 5534689831825006821388) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 7822320290746845429784) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 8412724213885960978504) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966972619) (lf 137999447556128) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 909808494495481876) (lf 8121139288) (lf 8121139288))) (node (node (lf 1252017190694215686) (lf 7822320301741961707564) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 3959840787) (lf 116556689129556) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 138000521166896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 909815092638990368) (lf 3227927) (lf 3227927))) (node (node (lf 120957017735308) (lf 1080983764853276724) (lf 120957017735308) (lf 120957017735308)) (node (lf 4765294659) (lf 1130493675550572552) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 134706147213400) (lf 1859683) (lf 1859683)) (node (lf 3187075) (lf 96764003287088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 9150485886046581620800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 1103489670912180246) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192058063) (lf 7305586270103599759372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 8486457120597125791768) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 1117002666804592712) (lf 3288719399) (lf 3288719399)) (node (lf 16174915729) (lf 1130525563267301412) (lf 16174915729) (lf 16174915729)) (node (lf 1941725) (lf 792716003695263766) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 9150593961442522431532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12349489302) (lf 1080983764853407834) (lf 12349489302) (lf 12349489302)) (node (lf 51683154083866) (lf 138003608961118) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 1071946878650351652) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1117019159478976564) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 134699301928968) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 666607518621007880) (lf 130307497681061) (lf 130307497681061)) (node (lf 1116987273641295879) (lf 130854232637528) (lf 1116987273641295879) (lf 1116987273641295879))))) (node (node (node (node (lf 286731) (lf 1116994970222805003) (lf 107759119564868) (lf 286731)) (node (lf 15100813465) (lf 8412616119798322495546) (lf 15100813465) (lf 15100813465)) (node (lf 125908377215173) (lf 134702523580428) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 792708307113869320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 7379472332187444281368) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 1035933475868033088) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167988804) (lf 1103492969715548186) (lf 5167988804) (lf 5167988804)) (node (lf 974931) (lf 909804095509348364) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1026904286380720152) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 9150621000632472748108) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 1103478677137915946) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 720660608680460314) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635262088) (lf 918844280247222324) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 102816351084699) (lf 9150621013826612281444) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 1130512371275055172) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 792726998811541546) (lf 3309887) (lf 3309887)))) (node (node (node (lf 873787397950718084) (lf 109960223342664) (lf 130849266532440) (lf 873787397950718084)) (node (lf 11476967587) (lf 981886980462428218) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 1103469879568367636) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282160193960349040712) (lf 891787498916200456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 139275) (lf 8412553050711841521688) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 8412670170690432434248) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 137999447212064) (lf 1695823) (lf 1695823)) (node (lf 1126034062429536434) (lf 7453205263087864905748) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 117108257235091) (lf 7379535393577343860780) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 1008922873220038740) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098995421161226388) (lf 1130534359763107882) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260685) (lf 7453250305681208459296) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 112158642372660) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362584112) (lf 136347898544234) (lf 4362584112) (lf 4362584112)) (node (lf 53332690018337) (lf 1103512763877933126) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 909820590197129258) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 1117009264881107028) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 9150620990736868098106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 134700107366420) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994217999302828) (lf 6124985642184786214924) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695903) (lf 900803495471939608) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 9150593976835685220424) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130496975964553252) (lf 16040845519) (lf 16040845519)) (node (lf 140754200461496) (lf 1071938082557329428) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10671562903) (lf 900814491930394668) (lf 10671562903) (lf 10671562903)) (node (lf 12550824099) (lf 8412724223781565628506) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 138000521297968) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 828755800930730020) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 1035951066443415604) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1103478674856214536) (lf 5570650179) (lf 5570650179)) (node (lf 106993846205060452603936802) (lf 1130534363252768862) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 900803497418096664) (lf 130854232637502) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1122313) (lf 1080989262411497483) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 8412670166292385923136) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 1130514567211335702) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 8781343810401557757964) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187977) (lf 954846692342661144) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 1117002667207360584) (lf 4228243499) (lf 4228243499)) (node (lf 16175079569) (lf 1130496976098770982) (lf 16175079569) (lf 16175079569)) (node (lf 69826975096895) (lf 1071957876451164182) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 396334361072549908) (lf 1035922479409578028) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1581241) (lf 1080983765792981082) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029675210) (lf 138004682702958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 8781442903887011250214) (lf 3309863) (lf 3309863))) (node (node (lf 999887088878043286) (lf 8456585268) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55530505183301) (lf 137997836943368) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260004) (lf 7453160220494521352200) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 123154362794036) (lf 107758045659198) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 548899) (lf 1035933476472012864) (lf 909835982286176326) (lf 548899)) (node (lf 106113677861009) (lf 900822188511789114) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 1130512367516958732) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387475110) (lf 101164197412872) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 9887797105876965343236) (lf 8486276976612030644248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101166882275464) (lf 9150666030031676768320) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980293) (lf 134700510019610) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 891789697939456012) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1035911485635477528) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 1117004866230616140) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 134701583417386) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 765696606027989018) (lf 3293443) (lf 3293443))) (node (node (lf 10404224882845061103626) (lf 1026930672914726964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126002723126591642) (lf 125352782151780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913153249393756454942) (lf 1130525565414785092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227973) (lf 101166479114282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 1117002666804314123) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 8412724206189379584058) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 1130494775867523092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 8191264170624869285896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 9150422813661565763608) (lf 385055) (lf 385055)) (node (lf 102266259734699) (lf 9150539933640156676168) (lf 102266259734699) (lf 102266259734699)) (node (lf 6375989319) (lf 1130512368859136032) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7453250299084138692628) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 9150422824656682041388) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 9150611997831264501844) (lf 16174686353) (lf 16174686353)) (node (lf 14967005335) (lf 138000520953904) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 101165807894560) (lf 3244303) (lf 3244303))) (node (node (lf 10403094669) (lf 1035944469373550644) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695649) (lf 1103463281693196296) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510280736) (lf 1130525565817438282) (lf 6510280736) (lf 6510280736)) (node (lf 3211625) (lf 101166881636400) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221666949) (lf 1035947767908483083) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 102263037968442) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1130488178931875862) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929871) (lf 666609714825691148) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 8265060162915189489688) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 8855464086054305038408) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190345) (lf 138001058660388) (lf 15101190345) (lf 15101190345)) (node (lf 2105595) (lf 720658409657204758) (lf 2105595) (lf 2105595))) (node (node (lf 1302679) (lf 954857686116761644) (lf 1302679) (lf 1302679)) (node (lf 3557179412) (lf 8486529214475047567450) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769369) (lf 16845832254) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 792723700276658212) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 123153758814260) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 134699301715976) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 828739306377019400) (lf 15504007363) (lf 15504007363)) (node (lf 1008889888475185176) (lf 909835988728627270) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 9740205138888510980100) (lf 126450951569419) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 8855419045659984740416) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 134700241584150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 7305658327697637818380) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 9150566928849641881624) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8855392030659290234956) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069697327248) (lf 137999849865254) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826907979838) (lf 882787996242837526) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 88520954929289) (lf 1116987273641803820) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 8855464099248444571744) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 138001997414462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293657) (lf 7379562422871689527354) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926090784102505085681668) (lf 1130484879725854732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7453178234893030866952) (lf 1892455) (lf 1892455)) (node (lf 7113965579) (lf 108858631045182) (lf 7113965579) (lf 7113965579))))) (node (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1071965570348023878) (lf 1335429)) (node (lf 2617548835) (lf 9150503897146556252218) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1130525561656688652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 909801896486092808) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11611021453) (lf 918817891967991832) (lf 11611021453) (lf 11611021453)) (node (lf 58827026571307) (lf 8265060189303468556360) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 1130493677161185312) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 76972793987084) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 9150666008041444212760) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 8855419056655101018196) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 1130512369530224682) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211529) (lf 101165405372442) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 1117002666804314164) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1080990361923174502) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 1130534361507938372) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 7453367404769078444074) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 112157300195339) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 9150593969139103825978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 134702523645972) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320782378) (lf 74773770731528) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1187975) (lf 8412580072309605793816) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8486484168583169130568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 137999447425056) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 909808493555859476) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 8412580083304722071596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 9150621005030519259220) (lf 3959857203) (lf 3959857203)) (node (lf 14899888278) (lf 1130512369932877872) (lf 14899888278) (lf 14899888278)) (node (lf 3178773) (lf 7453376406470775062560) (lf 3178773) (lf 3178773))) (node (node (lf 14832377997) (lf 116556688949300) (lf 14832377997) (lf 14832377997)) (node (lf 140750441873568) (lf 1130488177992351752) (lf 140750441873568) (lf 140750441873568)) (node (lf 141302345490593) (lf 1130534361910591562) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309935) (lf 882802290967740464) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 1026943869403299936) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 7822320312737077985344) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 1130496975025029142) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 666609716570521612) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 918817895323631640) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 8855473093253559795784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174915785) (lf 1103490771363348516) (lf 16174915785) (lf 16174915785)) (node (lf 2105581) (lf 7453232285785140805654) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346069) (lf 8412697176895033917484) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416606359) (lf 1035947768177016922) (lf 12416606359) (lf 12416606359)) (node (lf 52232909905995) (lf 138001998348358) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 90165859565604) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1117018059967332404) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1103490769484300296) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 828743704423596040) (lf 57731139018789) (lf 57731139018789)) (node (lf 1080947482513244184) (lf 111063023157322) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 10268778629) (lf 126452293746699) (lf 10268778629) (lf 10268778629)) (node (lf 11208532105) (lf 9150593972437638709312) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 1130493676758532122) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584202800) (lf 7453250294686092181516) (lf 7584202800) (lf 7584202800))) (node (node (lf 5570207763) (lf 1008889886529028120) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 981896877409255500) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 891795196571336726) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 1116987274044571692) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576115755) (lf 8855473106447699329120) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810651) (lf 16845045822) (lf 1810651) (lf 1810651)) (node (lf 3211569) (lf 891803992664358950) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516225552) (lf 8412580091001303466042) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853827) (lf 1130491476795719692) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 720650714149552136) (lf 57731273252903) (lf 57731273252903)) (node (lf 864793387331960839) (lf 6980042814) (lf 864793387331960839) (lf 864793387331960839)))))))
set_option maxRecDepth 524288 in
private def p40338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430c8df869b0d4e1a8c36c836d06de0dd413a8a930bde2a2435b8741150546fe34d86a70d461b641b3836d06ea09f413a8baf0bde2e8c35c8b970e831874362434787120e2c1a3833f053a1d048df51c1851a0a2c64282bf18fd46fe6448bd9218631948e08c11036e06d46218caf02b6430c63281b5195e07440db8c4300c204fc3a187490f8e1ef439f876d237e43040208cf704fe336a8e0c2c30582336c1448d368e831b4c36a8c89218631948e08caf03c606c40da81091822310c06b815d0e8147068618c6501ba05843a050c383d2430a3a0d1bd00be01cc38e871f0f8e1f243b38741218233dc8df8c1105860b0466d827b1a6d46fe0db8127188546f60198035182206dc62151bb894a02b28dccc830c6e324282dd05b177d46de3699056a36b04048bf51b381aa46b28d8c6a3235f185433a51ad8986034a8d5d14119de347c13485ff1a5946a626785aaa31b12dc259918ca34f02f48738774a32f1f1c3b95179a32e45e460451a58da6348c83d8d1ea3471b4c2429189091600cc04b51a18446180c135519f80c6430413486031a3d46763e2876aa337057409f519981be036c5da5197858a0b0466751958eba464e3e28720a2ef018c8bb519182c207ea8c7c6d3096a12e48c6cd0120f633fa8bfc06122fd462e19f8354a3131b4c83d8485093a305a8c3c0e101be2f0a8c2ca891516196454a5183854e46063ba870f8e1e1da4860517f817a1cdc389c7130e8e05228bec77522f7444c18a5179857e300a0bec04902f945de01a8072a2eb34043018da2a2e71f2439550bba1760c528b8d0d1180945be3698c811922180c83d8c8ca2db02f439b87130ed609a28b5c08f00c6088c89d82a722d31da48b3c7c90ee945963098b5ea2c708541e1516180c644ea8afc65516c945760e780bd012e456e39987c70e51456607484a522af014c056515588a6349a8a9c0db058a0c528a8c6d514a21954525514f80d21b6c8a6808902ee05cc0e2514d8db6011c02481c8a1a312f4868471b896a12e46d147198f4602f438d873c8e171d9c3b7870b0e321c743d0910aa2971c4c8a4c7370179451e05e87330e6e1c2c389871d0f3a442e8858076a28b1f143ce51438ede1ecc3d0514180c6019467f513f84ce44f610e82baa277088c1335139898244ac03190d11a8644de29d8d3f226b180c89950d18da64342899c3cb086d44c601482baa25f06d4653512d8bf6353a895c6d3096a12e4894cd4320f634fa893c6370796158423d5125a0ae329a891c6030869448625780f301a5447e83d8da8a23b1b4c25d90571a51446e646907b192144660398005027d0c5e18b80bca22f025418991158e56444e3e4877ea22312f4069510da21a02f2887c7c50e8d2a2e54c8a910cba2a2a886c7470f8a1cda18bc73b062e1e1638c8784a2170024218400b85d61b4c18990bd0efa002c03080650e16317c636877320f60a9c884c63718dd441e046808f190544163e38742a16f01cc05e90b70e39440e33c8d2ca2031ef43aa50ff8daa08d415d50fda0ee0c4a87dc0bd0e6e1c4c3b590c0a19b433405e50f98e261dac13250d7a1ae1d9a87bc1d7027d43d63e38766a1e71f243a850f185c243be11782baa1db1f1c3cc50eb817a43a63a890e78f921cd2866d0cd0e754396385871d00e5438e05e873721c31c4c86fc747028143763a487bd0ed9436e09f807321b31d0c86bc7c70e3943563e48740a1a70224231853ca1a3127424250cf8e96088c866c26521971c643b750c98b9618ea863d07b0a8943163b780bd0e321cea861c6d50da642fa860c22304c942fe08781b0a17b0c4c85dc0bd21731df485bc7c70e6542d636984b7096642ce6d8907b1b7d42c636b869b06ea1b32857c2750c2542b635d86f4a1571b5436981b0a1531adc36250a78d4a1502852c6a30c25428e34590a1898619d284fc5530c5a1b0a204c6b50812161c29546cf8d6a1b3a11bc23704721aba841c58b2105427610b83330785426e042818ca1331a5c2b3509782a60da284ac6b90c4a1b0a849c6b70ded424627680d28d971ac437d86ca86ef1ac41bb86d0a11f08c4017508d89fe159a845c6b50a0a162409a852ca1131bfc358837b0d9d421e35886ca86731b541c98395069e0ad2192c339064a034a842c3010569420e10880a1038d4206351869d209113ee17f82b489e313c406284faa0ff0074015841ea0fb14ec29a8118a0c30f6c830507b898a0f6c2444b09961241e683c861b0c4e2c3a83ccb150c3a2c32584cb0b161218845834001800e00041738267062a41de3b390758f8e1df21cbc6d5072d1e1e3e3878682fb019c075817d011141ce3cf90718f7a1d22119c0cb005d08c611882330d5d41be2638488a0db1aa429f506b8aba415c82d50698b7a419e26084f8a0cb1b5452b506385fa19ca830c4c50901417e2e185c10dd141762dd85b90dd1416e5f2856117d5413e1ea904ea0b312fc036845f07a6111a826c4bf2099415e0f385bd20ab13042d5505380ce12fc2318446a0a3019c07784650111413e24b84bd0901413623184f8a0971a9434f90498b161ba2823c4710ac9411618082b6856708d4159504388e218fa820c5830dd140fe3568373207b09d41b4503b88e215aa26bc4d709d6034a81cc5090a1600ba81bc6c7206b1a441aa5033861a1a02818c30d058d) (ReplayFast.packedGroup 6 0x430c62e51eb9a220e0c69b42cd8daa0b3415c513d82ba44f28f4d19503f52eb66168baca3cf0e0c0cb51e580be035c04a807523c7464c39651e1820204fa8efc08f0549476633386a323b1477685581090395476e0f181caa3b312fc30851d787360eba8eac2f90575474e36a90fea3a3017c06e81d1239b07ec09f9183a21e1d728bdc7bd0ef144f60b38c5aa2431dec3d98730a1ff08d417f82baa147113c6454cbf8ef6006438bc7b30e2d31ce3de8738985b30b462d816d177930b60b2816317852eb66398cbf02c22fa25d1c6850ce125ae27f85510a4122ce39d80bc8ee732248618c6487330cfc1ab429d8da61b5414e896b0732430c4598d3718ca01843b98caf01c207445d680cd019e07ac6c18ba31a320aec87f802d19ee12241738d7b012212cc85d86770ce22a0e5418d8a9747038404782e51746362c33886750cee17dc85d916b096e33dc3078d76974712ec5d14bada18622cc6328773195e07440308d370db61b4c36a81b10052008c0158109039630b468c8bad2146362c5d184af096a12246bd4ba385ca023c0708ba2a1471a9483a84cf099a151283ac0e901a52eb669b8d1905ca023c07086d301a212246bd8bad060633dc8b582230bee0a9c33587750cee45ea5d6cd371a320b9404780e1175a362a616d0c318ca074407080610da61b541a282bb015603441718301090a362c6bd8091175b12d45d1d0bb150719e46c347739166430c63280611a6e1b4c36a81e3036206d4014802b02123044621808b01b600ec04a872b0e521f243e387350ee62a0c15d80d105c60c042448d8b1af612d405e905703be360a541cc11011634dc68c82e5054e088c1108cf719b609f46ab4a7585763462459d0c30d4e1b641b6836704e243fc13e836f05b6250240cc77320ea0c4a1ccc39912d6321464482e9053a1a9c1388c8106ca0db4031836f11660a6c1808c9b14ea31f40e983ad01c2206454a90bd0de212e464a853b191929d664d86d3174629d45418a949747326c369906515071bc482b8c9494eb0e6c4f7896f867e0e324a0c6d5126a25e41cd89409167018c64191070446460a1ccc96b053a22cc1cc8c809167322436b86d521fe22cc49a89790736202c4a048b38db20b6c13e8c86873325ac36b82630732202e1b783bc87333204031896b190a3224174829d0da61b6436a8a7518fa0e64517893510162a0c643876f0ed60dcc3d987c5130622cc38b87770552320c15d802d043a08bc17081bb015630b42438a1d02420474648846f00310e6653a8c7d12de29140348c8112d63214644829d0d4e0d941b9839901aa037c10d8bbf09ae453a1ccc06305d22e8c1cd839915061dbc3d9873b2242221405e4a8380c61b545414ba380c61b5418987810f8a1dac541d0c104ca44f46414a75948a3204031896b190a3224174829d0da6074c1d680e1103229d454a8313217a1e0425785950f8a32543b5853b04d246c43318c9a92df29144b781e518f92916353836c92df0734640806312d6321464482e9053a1b4c35383ad01c2206453a8a95217a0db42ca81ed192925ae14e8a450d361a9c35186d923a232244b5832b12de0e6c5d68a8306ca09ec13a8c990bde2e8c30d8b9695071a6c35186d9050e0dd464c85ef175e189c5cb496fa3a225ac193831b06561a9c4b7827506ca2a0c64c496f8cda461464d496ba3a23224522869b0d4e1a8c36c89790736250419a836f12ea0d9413d8275193217bc4b7861b12d52a0e351869b050e1b642f791cd05022504541832b06362a4430d90a315114736193837b066a25d44b5862712ed291635386d5126a0cac52991cd1489428e3098615099a19c2522c69b0d461b6436a8c87050e0dd464c85ef14aa189c522429da1460a7434d86a30db21b548e88c87050e31fc2f78a450496260a8e8c6a7239b430c1b390c30d4e4726140836ca1470a7434d86a70d461b6436a91c92186470c851836d04fa260c66985ef04962912851d1c30daa428c1b78a02a147430c35386d70db21b541868a5306da09d413890a2a393321c642829d19121b5483282bd0da61b5c8e680c3019a03448e48c7f057e0b146418bfd05720c0400f8c9b015a1bc464a85ab09c6294c1868a03239f08541e051c9853a1b5415e827d068e32046448c8505d21b5440588072392320a8e6c2e90daa0a744058807057a0adc64182bf18fe09f464091c9844646068c082aaa383355c13e828119b60afc69b51bfa31235ea3a0cd7b096a362a1a2c6d506890d1e11782b8868b0ae415b8029019a42aa14ec347053a0e341a2833f0e82430c8df839b2381471e08481b0a3831a9c4c487a986de0d9a3a0c2bd0da61b5464182b9056e007c016822f046a030c06882e305f20c042448c7f1902321464d8c91058a018c1328091096a2ff43b780ad0f66122c3d4847907921294645429d857a0a743a091c70736472464391c104fa0a1c5df8c811932321402f80df21820b043b78bfd0f66014439280e9015a129464591cb88b600e403b51c998fe321c34d86a30db217bc1b7898904962a0a8e3d1bf239231fc34d86a30db2471a8e4cc87057a0a1c1b78373190a2a54160830d075a2ff45d68c7d01ca01440f280ad09c6086a8e3c9ef049617bc5cb4741a1861a9c8df839b0e82470c8e2c27d06d9470e86186a706cd1d0686186a706ce)) (q (ReplayFast.packedGroup 6 0xa746409239220e320c8dc80bd0c6e41ec244873722de32341e283d50f8a322c3ce8c62a473098c0e680cf019a031c02f86d505760b3c016821d17fa022c01980bd18561ccc2fb86030f8e323490cc71d243148de25d8c69039a017c04680bd0e6e1f143ce90c5240e1ce43de87af0e661f1c39480cd0daa48e437892370ac2348c15b82cf057a437c60d5239811a033436a8d19056e0b3c15e90df182148de0e6859aa46b1bc42b0859aa4631b4c68c8d230de215845b25207819e033402f86d30daa11a4244802d078a0f5415d8d1d19de48148d250c5897631a40e6805f011a02f439c87bd0f1a1cdc3e2876b0e6a1f243d387330f8e1ca406786d3218a1214244848b07aa43449189207234548c60468cfb180a00e404b520780be4682902c60318c5431604684bb039a1b4c36a90c51af61584375c637145e2dac23d8385079f1bac1e750c58de20e0c1d44bf98da61b545fc8cae98f318dc5174c6987a207949198263019a1b4c36a80dd01be035c63e8caf198633246538bff059e43446518bf999760e0c31b8561145d0f46919829f04c60734066805f18ae317463a808d246248141e88c5f17f231ec17a8c791856037c06b920718c12fe614f826318ae48cc63a80cf0daa03341e88c5f18ba0adc9029231011a073402f86750ce217dc5fc8c2b05ce0cac6304c2ba18a099a1e8c29f246631d49028c5d2462098c62b808d039a033c066805f05da0f4463d86750ce217dc133876f0f661cec05e8bf981be1a1463043d1853e3174176923318ea48141318c570da62fe463785610c6e2dac3788c64879f0f3c1e8869897f348c41318c57011a0734067805f0da641ec2448c6d078a0f543018c690072113c218879b0f3a1f243e2870d0e6e006405e80fb01ba035c6158c5b03762fe2919c1ed148931e62fd8c78a463033436a821d04460aec62f522f8da612d425c9210a45b0bd402f80df017a1ccc39b87c70f8a1df43b5831904ce19dc32985f72309488617380cf019a19d433885f70cee099c83b8318a43f0aec651521b83ce32ba90cc447089201da90ac265241f1dbc3d9874b0291482664a81e718f9443602f910ca4030bcc86d50e1a1c21dda8f7d1930f0147b6080808d240129d606686d5043a088c53a51e580be01ea89ed0e10ea5443601b8072a1bf00cc04a50c782c2037417390da986f17dc33a472f9a5e0b3467643a78cea354a14fc13d1489098e0e680cf019a1b4c36a81eb03c6098c1d3829f23de33dc6838ca1243e4884677834505760af401684891a02024461b83ad19e6483c16787bd180a1cbc04a4c3782c2487c8f781fb23a21d7c8f687bd186e1cbc0db893b812a301214fc1e303d6430c06780cd0da61b5c36c91d323ca431c14f84b3097612dc85a91a50cea19c43078dad196e35dc6d18685090a4624868849707820b7469f84df1b1e0eb4160845b1275431e36986a5011e0244618d0c71a450a7e8e983a703c607ac86181cd00be0a7c68c8ca301ba058488680bd0e6e30c43e2800521bd44368e980cf019a1a9417b92191a5d30c61d381e323a6328c0b080dd21c90a7e1d381e32186073402f9209053e44f40b08cab195e30c41778033017a1ccc3e38729012a0b0490d429fa4120e9c0e6805f053e00148de813f05de4432904c1e300de03748c380d72412329a14fc1e300de0a7c90a829f24520734915c05f216d48a617782e51a6d0a7e0f590c3039a033c066805f0d4a0a7c90490e5017a0bbc1788d8b243319d43078544a1cb017c8724c3197fe06dc618520983220a740f180cf019a03745ff90d1243232ea14fc191053a073402f80d724120a7c85b520981ae0e9c0e6805f012a1cb43e28747028d47968e983a703c607ac0e6805f1b06330c69480dd011e0bbc8f280bd0e661f1c3ac9209075a359c1408d4aa3cb474c0f58d29011e0e9c0f18cc302c2033c06686d3244e36dc83d84891b520f5425c8d971b9e00e422790d10ce2307c34291e50582352a913c0cf019a12c425a8da91b9e48963078674a44718dc6db522184c6487c8c683a703c632840b08cf723de073402f808f05de42da90fc033006a30140db8c36a31b1b4c8c6521d85ee34ba90dc281194d486631b8ba31991485e8e986d70db219dc345860f1a3e34fc65b8d7705de037c885c3ad0631333e8e98d1504fa333a6b7cced04fa35ba631c44f08610e9e86181eb18ea4814632826318ba474c62f82ef03c6316c06e81cd00be023c05e87390f7a1e3439b87c50f3a1ccc3e3871d221631ec37883a7075a318c1408c60a217033c066805f0cea183c2fb8c6d18f21154885521581ba461c65350db80be44643d9876f04ca004c00390daa233017c392874b2231484e25d90b484c7430c353826306d9484665d907b196d483e3a481cd241b017c0b08146a4171ef43c65209839a4642872d0e50e65481e1678bf8a40b1b4c25984b718de41ec63652038202075c04783832403065c8f0910f0ea5439e00c80bd21ce1c328ffc73b054a47f63d9877aa1df1b5466990ef1a2147ee8fd8c9a859b08bc16651fb870634ba8fcc4891a8547ce0ec808d23e547de11782dca3eb0be467747a38f261e8a167c6d5059e0ada8f9c3a3032e1e3c3d98756a2b7456c05e51f18e6a02f2874c383017a43a40cb51ef81ba035c65081b5180947b607d80f91902) (q (ReplayFast.packedGroup 6 0x2a62005c1e7062e0a7c8e98761045635bc1319107039a017c05e87330f8e1df400586f11a52359c13e8a8319cd002e131829f23a6441c3b081cd00be02f439c87bd0f1a079411583a50016317c1c18c568017098c14f91d3220e1d840e6805f017a1ce43de878d04560e9439987c70efa1c740f283171ade002c68a8ccf04fa00dc189807322f205740dd8c388017098c14f91d3220e07341c1829d0542002a6b7c263053e474c88381cd00be332469781e71b9e42d405e87330f8e1df46b78a83857e0c4a115c29f23a61d8418b8263220e0734067805f0da62a0c1158c9b199247ec0f281e718f6373c08090b5017a1cd439b87c90f8a1d443ce819d0ac236fc83d84891b620f141ea8c31885e113c6cf422b80be098c14f831723a61d845419107039a033c369822b186218dc54c80bd0e6e1f143ce8c632206324483d8489191a428e1e283d5214610ba631ca99019e017c36986f10cba318c0f38cbb20f6122465b83c507aa10c42278cb298c7033c02f86d31b6e41ec2448da9078a0f546314a998da648bc25d8a98a2070e0c131829f23a6441c0e6805f20cb02f439c87bd0f1a0ea2618d107039a1b4c3528ca3190644740f281e7017a34a439c87bd0f5e48d4618422ba20e073414e822b194644740f28a91a36a317a115c1cd0da60e0c83286ed0de208ac54887750f921cd405e922f153312e40f3911e952b41ec6db4a918dae1b6436a82a9061a1a2c529422b8da61b5451784b50ac602f439a87c90eea0aac114c22b04521a62541d1d3220e196e90d8caf1912360c0f28c650202196a53bc3850d31196e0e6921922fd0c5e06780cd243e19c418b865b075a2a0a32dd21f053e033c06686710dae07c41e0831714ee474c3b08263220e073402f86d30db21b54548865b193634bc8fd90b913f6280c16e90bd08e643446df465b84c60a7c8e99107039a017c32d4a9184c60a7c8e99107039a017c6c5865ba17a195e32b865b152929de06780cd0ce22a0c18680cf019a19c414f91d304c61b5453b8a0323f609d48c24a77861a033c0668671053e474c36a8a771412195469782bf1add29de06780cd0ce2098c14f91d323f60a8488143178dae07c414f80cf019a487c33883c123a6098c36986d5062e46fc54c8a77140a2a441508d2f1906346437881951a5207b462f91c182c247428dfd1d3075a470468c4317853e474c06780cd243e19c43b086d703e20f0413181cd00be1b6c18b91bf0126071a18bd1070daa0c5c54c8a051522197c8fd8d8aa37f033c1d68d8b248212d425c91bea483098c14f91d3220e073402f90baa43f1b5c36c921f0d1548fe0b091e08e371c6c6d884b11b7d48f66c181ed18c948ee39980bca46743446bd521f853e033c06690ef84ea19d285cc3ad070624b23b0d22905d234621e8c0bd21761ccc3e3877d2216346415f8cda853f098c0e680cf019a017c91983d103ca1d84338867721de0a7c6408ca119ee341c8c6808d01ba02f439987c70efa42e48858cf2a173033c0668ba30ec10a7e066876107a20794919805f0daa0a7c85c8cc301ba48e46a583ad24420874111921ea473033c0668ba2a43f0aec69450b9a1de033c06687610cea17dc1e881e504c6073402f86d30daa42e463e80dd2236484415d802d043a12246158091192148468838c83044630aa88dc6d3096612dc88d50b9a1de033c06687610cea17dc33883d103ca073402f86d3011a42e490f9237185612cc25b9210a46f037c3428ca6a43f033436a821d0446487a85cc08d053e43bc06780cd0ec219d42fb8671039a017c36986a30daa037430a842920f642e410e822305764694259916ca17319dc615826709661d9c3e386850efa442c6a14a75817a0eb485c8318853f43bc06780cd0ec219d42fb83d103ca48cc14f81cd00be1dcc6578a751b06023406e8c2b24331b4c25984b71af6481e83d8d76a1df033c06687610ce21b5487782f305ce0bb468c8c691a6d43be06780cd0ec219c436a8cf705de0ba46778cf318d30cac15b47618ec2209641282f505ee33da412cd0d05e6362a3b0cc6907a207949198263039a033402f86d5104a343464d8cc91b16373c85a808d017a1ccc3e3871d0ec243bc69782bb056e087411782bd19da00dc6158077049e187c6e950ef84c6326c04681cd00be42d405e87350f921d4406786d30706065c0cd80050ac236fc242848b22ba43168688c26904b31a491982630da620946838d83192a4314694838321de12d425c911fa23e36da877d0c51a52088c1318c95011a0734067805f0da602f439a87370f921f143ba879d055618dc6db907b091236a41e283d50c06318e6318d96a18b098c64a808d039a033c06680c700be1b4c36a82bb005a0874117848919ce36dc01b84b5185602f42fb86030e6636a43e39218904b31a41e881e5039a017c36986d7097648dc1e090c5104a023405e87370f8a1e7490390ef194233dc6808cf30de248ea877d2390dae07941e080cd0da61b5410e821f14ea0aec87786f11946348c91dc3ad0ac229ea91cc4bb039a48b602f808d2199209636b83d103ca0f0425d8263039a033436a8c81191231f46428c830de20eb415d8825043a48b2862c6d707a2079491b83c10976098c0e6808f218a32046448c7d190a088c1d6922ca46f12ec6348263039a033c02f86d3246e) (ReplayFast.packedGroup 6 0x28d4517892f0cbe332291fc199033604041c18c64874f0334067829f1532442413191d3220e073402f921d074e02f291ecc6518de0c5c23d4a83853e2a0c06680cf15324422541c719053e002c54c921b032a098c8e99107039a017c05e87350f921e9c3a89107039a1b4c0cd8199002a2a0c1c18d771b1641ec23d8d7a95071ce43de87af1a32328c6948d2f0de216642d78d2694931bc4911473d8e7a02f20caca990016098c14f91d3220e073406780cd00be1b4c0ca81e7224e4424609921b017a1cd439c87c90f7a1dd43c68719149241ec5418383244e48e46db5227870608a636a863704512a0e6e78561216529261408d5e832b2a6414f81cd019e03343698a4903da44240ca9227227a41ec91287410706479c4978a82a3cf31ec25a8c6e925f017c497513d83da2a64131829f23a6441c0e6805f196e31b48f3810102c244f2913d1d31a3e489490e5109a2120bbc1788d77244a362a884d1d31a32347c9129146832b29240f68a9904c60a7c8e99107039a033c066805f0da602f439a87c90ea21dd48f3907b244a0e9c0ca819700260404155910918f5065652483a70e6e1f143a3858d039a06541c1923d195d0e9e39b87c50e8e0a7c8e983a71945479e6368d1f1aee04048f34a839506332290ed1a5096a34ba8fcd1472485292614f800b1532486c8e98c1304c6441c0e6805f0da6449c1c182ef017a1cd43e487510eea1c640cb800500260a9415582bd149236a46e7907b24452926131829f23a6441c0e6805f017a1cec3d987bf0e721ef43c687330f8e1c7454c800b0182033434d86a30db21b542b090b30de20e941d5833b04f647e433b80770bde199430f8a48a437033c06686d31746484c6d49227152942ce36990b2a24f1b4c6bb8d8320f644762b08d7a982746942b08d289533098c14f91d3220e073402f87191532304c64d8c83243a0bc405e4c13a23a49048938c13039a017c91f921b125e319291fd23f223b449c88e524198262a6438c8263053e474c88381cd00be490492291271826098c14f91d3220e073439a87c90ea206640808c64a483304c54c871904c60a7c8e99107039a017c0ca9241248b02f4921cd1905e2362a920cc13039a1cdc3e28747247e163490d923da3da48f291fd12704c607ba893cc1315321c64131829f23a6441c0e6805f027a48f468c8d8b05e202f439a87c90f4e48fc8938d7aa47f098c14f91d3220e2a640e6805f18261c646c58d1905e202f406786d30912440c1ea8d728b371bc42cd52398de20ea288ec1e72239487e05e87330f8e1c7403b521d8e32098c06786d323a2122488183d5191548262458484a3db017c0b08140a30b0f542444c1384c60a7c8e991071532073402f8719228e02f439c87bd0f5e1cdc3e28747182647448f691851a5d47b638c8c1323a20e0c14f800b23da47ee22a91f9850235aa8f6c263053e474c8838a99039a017c38c9147017a1cd43e487510e661f1c38e8077000a065a6b7c05f1add08a61148a56a3a30a7c8e98263237f0a748dc8c9a88f718dc23d51859a4646fc6519185074f098c14f91d31906073402f83a6a37f07340f39185a46a34a28a3c2ef2439304e54c871904c60a7c8e99107039a033c02f86d3090a125c868848b182634bc68e82f71adf440c05e4c139532098c14f91d3220e073402f82ef017a35bc8818c8b182600cc8a3915d03ca32ca8a3c58d223b10a43528544a2071ccc3e3871d00be42d26b7c263053e474c8838a99039a017c17780bd0e661f1c38e8d6f03ce365c85ac039089e01da6b7c263199f1b6c0e34a998e320a7c8e98263039a017c25c84b7193634bc6e78d8b03ce07b41c18cc918f624be0b091ec8e3348e40054475820205221d3c1ed247e317a115c4891a45002e0058d37053e002c13180cf019a1b6c115912b1aa6489469f84b70962352c6a181e721a2071a115c29f23a6002c68882ef04c632141c19107039a033c066805f0da61b5405e87350f921dd41158d3f20f6350c9128d530c6e295c517822985561bb42b18228862f0bbc1c18015002e067423a82aa8457098c14f91d3220e002c68882ef039a017c05e87370f8a1e7406786d31a9e11541158431078a0f2c8fc422b819e03342fb85f9074d002e131829f23a6441c0e680cf019a017c3698317001619d433885f70c1e19dc11582e9153207940f38719017a1cdc3e2879d125e318c8998dbb086e0f142444c6388aa196a497c263053e474c88382e9039a017c05e87350f921d440678c8d1b52347c63683830202067485d8561058246246d147198db20a7c8e98263019e1b4c36a8719191a36a468f8dad09660e0c6d184852312434482784df05820b746c7845b125d1c6636c829f23a6098c06786d30daa12dc25892091a5237346db838308aa121486884df183e0b7438c4a9984560ba406780cd001619c436c829f0cea183c2fb831704c6474c88381cd0da61b5463e8ca3198e32dc1c184550cb612c465d848521a2137c16e8bff0e330b04497465b80be451a115c3172436002c14f80cf019a19d430785f704c6474c88381cd00be1d846c38d771b06115425b87190869002e18b8263053e474c88387610cb608ac14f91d30ec20c5c1319107039a017c36b86d51ade2a0c05e800b0e6e31f465183c10f8a0e0c5048a030f3a18dc6314a83896a)))) (q (q (ReplayFast.packedGroup 6 0x3d488e8488870b17fc6e9409b81360e14609d1d31a310e160c9809b1b16204490981db011a1b4c1c28c1301a20b8c17c8489224e33dc69b83d50c06037c91e8d7298270e1440886d30daa46021c2cd19013720440c9921303b6023402f86d322060344171848907aa026c8e982fb182634746888039089e037c90f409b90221b4c88180d1091200b417186d5070a0be415c809b216b4344922409b857a064c369881120f612241ea921303b6023402f80bd0e661f1c38e906521a2023402f80bd0e661f1c39486d3090a122c04d91a3180a180c8b6506580be36c485a8d9e870b419406b8384a20720440c9921303b6023402f86d3246a47448e98c13228e02f482791031a3948d600586d501aa035c1c282bb004a44428e8c6d310221b548329181857600b487cc4bd091141de0198098a0cb064c909808d03b6209402f80bd0e661f1c39486d310220e1425e80332412025a408c5611af6158483b8d2310220b8c0c98dbf2426076c046805f07061bc487c82fb1a86037c83250f9832615846df86f120ee348c1c1881105c6076c680822300be0ea487c878aa0ef064c909808d03b62044171805f0ac20be46a180df23a634046df916d19f717ec6dd4811832615846df800b19f641dc6bd8d230daa0e0c378881101a603d48e85077832615846df8cfb1a4612fc6bd83830de241dc25f8da30daa47646dd85f914a1452e39d87b30f7e36fc178921307061bc425f8da31b7e41dc33b86650bf236ea83bc6d514ae1a8c52d86530c22294267dc56119f6037c06b8d43059e306a6d6c05f218133ee0c985611b7e484c0ed808d00be1b548e982bb1a02087417a90cc83270234005805f0da6064c67d8dad20f6132454c84891b5234a41ea8d970072113c8688c1f01ae32fc17182fd0606352c68382c104460a9403b91930eed32fe26486d30912009c65f86709b5b33ec0c9808d00be36dc6d682e305fa0c0c1808d4b1a0e360c69480df0446076483b8da9229611cc8c0514b80be02f461587330bee1f1c82c871d1b2e472c6e65077896230ac2ff8dcc9b5b130c67d8db70326023400586710d0a352c4978dcd1a5236b40ec8d829b5b0b9406f86750bee017c6c88da9244a341c111913b18561dac23987c50eee0aaa6c8c0df0962318a6c7c31920ee430267dc08d03b648d417182fd060633ec8938d3719ee490c6c34cfba46a0c0418182fd05c603442b081db032602343698d9120f61214868849709120f1491f924519f6138c26f92371b36363c22d8dac9b3711542278d9a99f7017c33585f719f633fc9208d3e99f7017c25b914b19f5491606f80d7181933ee02f879d0ed610c4227913b19f548fe2b081db011a017c1c291a51a3a035c01984b7247d3646180830305fa0b8c068805f1a46350c68080df044649043348dbb2486368c82c8d910072116c03b871d0f8e1d9c132524381be12dc2ff8c62a483088c36a866b0bee099c615876b0b2a1f1452d87770f160a9418683a4a47f113c90f523d889e196a91ac561001648d426186711af648ce3699232a46f1b5450b8591141948d62b0800b0da6130c338921b246712240138cbea437002c26186710d0a24bc8e880d300d601b48d8492f8daa0aec012892ea3a3350c69186d70db21b5407980e919760f048aecc1b05ba44f616090b8997f1b4c8848484925f1b6436a82b70576034c1178bf8845700542174193832608ac064913c8457360c36a8383197e34a401282ba8327064c046805f045624bc17182fd06020e9c68c92191a6e035c01982c122b60252497c4c300161b4c338892f090a1224273911d804e034a497d11d0457158436986d5070624bc01280270192032c15d822aa27b360c65fc00b0db21b541c18d2906020adc15d822f098632fa884c4e701a524be2b0800b0db21b541c1892f18260c0415b82bb045e2a646d184bf197f19c4069868517f303a41704a998daa0c0415d802d0da613242444a838bee30aa497c3830ac2064c046800b00be1b4c21484b7125e03cc26182631a460e1424280d70066034c245809705c6456a497c4b708521584046805f0da6130c1318d2319460e1424280dd0066122c8ae82e305d20a7c338426389861a8c8e98301235d065618082ba8017033406782630016037c06b8195190a2ff48688ba323a11c6633892250d0a34fa0cac19508df079c0f286a50a7d0f3e8688c1e874f360c608856124650e166948c090ac24344691429f8d0a34420cac00b01ba035c5ff90d119760a7c8e98ca3032a332431b86d30daa32bc1c28383079228bc659846f094a28721c2c00b01ba035c5ff90d119760a7c8e98ca3032a332431b80df194e02cc1319107195e2fe41c18cc303da316c080838504f6327a1c2c05f006e088465f82aa832b002c06e80cf019a48dc338400b853e098c06780cd0da62a640058c8d20f648948e8400b9532002c131829f23a6441c0e680cf019a017c0ca83a703ca079c884921b017a1cd439c87c90f7a1d443ba87a70f5e24bc91286d3125e41ec5418719247a04040ce8383070a360c6bd863708f60f3c5b5471998f61c646c54a839a32469469492351a5d24be6368d1f1aee1c66080838303390e9e0ca8a9904c60a7c8e99107039a033c066805f0da61b5454181ed22121c6489e907b074e48fc3a887c90e6a02f48f387410706) (q (ReplayFast.packedGroup 6 0x1cdc3e2876b1b8a340489d85ff1b7537161d382ef011a076402f80bd0e6e1f143ce87350f921dd43a88317085e11542298dc4a2e30e9c177808d03b2017c05e87370f8a1e7439a87c90eea1d4404d831722e1474617e91aea347365c217517180be1304217843708a617dc33a8dc8874f026c1d38c318da6292e0c886db1277434482b81c6874f076404d800b0da60a7c52583a709721c6c25a921d00da14ec8e991e720ae463c65d90c71a860be486f43a794960bdc0ec809b011a017c05e87370f8a1e743a383a723a6348c49d8d1f0a76317c080814102ca349a49dd1d30796017c8aa842e874f292c17b81d9013645c449d8c310136076417b808d00be02f439b87c50e8e0e9c8c4c05f19fe14ec62e81010282059468243a785ee017c05e86a7223a0e9a8c0c05f1a8e31840b28146874f1cdc3e2876b0e661f1c3be82f700be1b5469f83a705ee1b4c18983ad20ae32da618c2f7011a076402f80bd0e6e1f143b5879d085230c4680917504ce005c21b4c31811a017c05e87370f8a1e741e58c31230210ba665c7330f8e1c7402f86d5057608bc665803700ee46062298d0498630f2c02f80bd0e6e1f143ce8c3098070874615493b811a017c05e809b00161b5417c82cd059e0adc15d82bd004a087449d8c0321bf132c670c0f501a5300e39987c70e5202346708c17006e025249dc08d00be02f439987c70e52300c01b893b0f1b017c3c64c038e661f1c394808d21be300a8b8c2f7011a076402f80bd0e6e1f143ce8d2319de45c468f853b152145c602f91349497026c14f86a71a5e36fc8e98a4b224f1c6c88ec53b06d9292e69791d3104a0764046805f017a1cdc3e2879d149636c429d91b518f5292e1e58a4b1b2f114c6e44a4b80be10ba397c7370f8a1dac69791d31a1a209402f872f074b087c132429f83b2023402f84cf074a474c18192250ce2347c88e8a4b0f3a1f1439b80bd05d20a7a1d2c00b099e07641d291031b2e447429d90c519de349c62f912382ca436a88ec65b04c6347a32dc4290962196a881c2e905e633ca6cbc00b074a133c0ec808d00be02f439b87c50f3a1dac52591031a3e365c61bc301186d440e26781d9011a14ec54890c5860224ba6cbc05f0daa33fc68f8301227d292e267805f14960f2c21b842f0bee114c33a83011a4d292e214865b84c6348a1d2c4cf03270bf45d1409b8326026c1d2865b079e360a3c6c60318550f3e1e7808d03b21e321e7c0d7079d1e366e782f10da641ec6d484b900be02f439987c70e521e346a590d1097a419460f478d8da641ec5258dcf1b5212e4178805f017a1cdc3e2879d0f1a373c6d484b900be448c683465b8326026c6e786d3074a41ec6d484b9011a34a48e98d0705ea180c6cb8d8303b2196a6cbc09b1a520e9406f923505f2352a32dca4b0da641ec32d8da894971b4c83d8da9089e413c6cb43a58326026c6e7808d00161a8c36a8db7074a035406f80d71a96307c6c182cf1a5218dc1c18809218a0bec06984bf1b5218446e685f91495431606f8d4b01ae307c1678d290166373c683822305561ddc3e2876b218a17ec6e650c58166017c89d50b58c06292a167c2f9059d0e9604d8db71b06064c04d8dcf096a023402f81d905ee02f439a87c90eea0e948e992271a51296e1558013032d0e960c9809b1b9e12d404681d900be0bdc05e87350f921dd468383a51a5218dc1c1822305550e9604d8d070326373c25a808d03b2017c17b80bd074a352c52d86791b9918d631a86989863180c21b4a5b85ee02f439b87c50ed61b54408d0bb074f0af415c821d04c90e9639987c70e52026c04686d505f20b3c15b8c1f057a437a04dc1931022026c61883a522e2026c0c9881118620e946c582f12426076c046805f0da602f439987c70e52296c69b9127074d4196160906494b72044618878d80161cee17d8d1c874b076c046838322060bec85a86d32206034424483d5078a0bec177829b20f6484c02f86d90daa02f486287370e721cec37887c50f7a1ecc3ce878d0f7e0e9486882dd1272296c332911d061a34fa52dc6d50db2295c36b86530d16296a88ec05f0cca10c4186844f1a75440e881800b00d60354888510385de01ac14d86d320f6484c005805f0db21b5405e87390f7a1e3488190c50de20e94868904f097a447416e848501a6296c49c84e1061a34ec50b844f1a7d431690982ef00be02f439987c70e52354c36990c5224f0b0425e9065a41241da618c09b1022064c8328c31224e45c606b83a6a24f064c408809b20ca30c436980d109120f541e282e32426076c046805f017a1cdc3e2879d0326362c02f912719ee48146b94c318da6034424483d5078a0b8c83d86a30c320a6c90981db011a017c36a8383060a30c405e80d7231243143788a510c0645c2618c6a30c321b5461886f114a2295c329832314b530c639b87c50f3a484c02f8c311b614196408800b20ca347485a50658136064c83286d3102241ec6bb9213011a076c6c582f100be02f439b87c50ed6468467b4d1d8da63472832c1931022026c0ed808d0706419437886d514ae1b4c83d86a30c3229443298a5b0016447625e9232a0cb419406b90c4a0cb343411182ef0da641ec909805f017a1ccc39a87c70f921c743ba82a52206354c83282c107aa309c24f8486a2071b4c0058d1d897a) (ReplayFast.packedGroup 6 0x3d404d808d0016017c3758d8322e213040e78193104a258405e8d770e6e14ec3e28c650e8e0e9a375c60101ea026c046800b00be1b4c36a81db1496064c4128d8b017a1cd43e487a712c235dc036907b1af6034c17c86eb1a3125866c58cf70da61a8c36a84290c06186442a8b5f145a2d94069865505f22d8468c831f05422582525c60119ee023402f84bd097e130c6bd8d77104a362c1e58603017a1cdc3e2879d1b8a10c2300c09b00161a9c30084af152a292c6cbd11d12771b4c0c886db12761c6a54ac4af0da630b49098dcf097212d454a91a2985b12bc0c946018c0213040ec808d00be002c5258825017a1cdc3e2879d0e8e0c5c68287330f8e1d6436985ab0b5a1a9c82b911d196e369c524c16d03f90c5e02f92271b2e0c5a300c09b00161b4c36a8c2d032618046838d0d0de203d451a885d01a60e0c8fa460183b2023402f8c2d0326209405e87390f7a1ebc04d86d30daa180483d913f246e0e0c5178a49146948de036800b246e48fe694923d81ea482291bc1d90136166a89fc1d9011a017c05e87350f921d4404d872f18d30e0c0cd46018136002c36986a30daa18648d186010c0621545af8a2d16ca0e0c37886551a5231a45b046018e6a1f243a881d90136023436986d51b9e1cbc1c18a35033a28b437781050206180434c4c2d8986209461684bf182530b60ec808d00be02f439c87bd0f5e026c35184290c3230b40ec808d00be02f439b87c50ed6034404d86d30daa48dc3018a2d16ca0e0c378913f1a5148de0ec808d00be02f439a87c90ea2026c36986d51b9e1cbc25e914b070648ce5179225946a067431c86ef020a040c34c479b8f361f243d3520985f2034a115c22b0339468e36986a30daa36a46d886190de22d9451a8b6b10ba194c1c18b6f1a3e31a617c8c68a2eb017c05e87330f8e1c7403b8007185531a636a82b706630cc40694c2d9a0e166c6864c1381a2026c36986a30daa36a46d886190de228d45b58b650706194c68f8c6916dd301667782cf18090c5e214842f086a0f141e5920522ea36fa178cc11059e346204dc09b062e0bc406e9170874f04048f642f181360c5c1d386d3001616ac17885ad00de35dc6bf91710a76415c61681cf18ca04048f68ba38e861f1c3ac81fc9497292c17e91a285e3026c1d38317011a017c1788ba31826362c25c8d371afe45c41758453039e05b4892c0bd0e661cdc3e387c50e3a1e7403a8009085d304e04d800b062e02341818675182617dc8db8cbf246a34dc9148d871b2235ea5d1c2f1074e0c5c04d808d00be2e8c6c584b91a0a44949124ba3874e10a48d78ba30962026c369831703221b6c8fdc93b1af546be35182e3235d2e8e18b8ba31b8b114c6bf4ba3811a017c5d180bd0e661cdc3e387c50e3a1e746e2842e97470c5c904809a8e77415c65742f18852026c00583a7062e023402f92330e7646dc5d18d8b0e36304c1789235017a47ec6bd5235839e32ba8fdc3cb00be1cdc3e2879d23f610ba5d1c2fb174548ce21483a7062e026c046805f1496362c25c88251a0a48963ce87c50e6e02f4904c1cf22e346dc6574d05897210a402f8d05078a0f2c902917522e210d2902c6d30911341625c805f085e10dc22986031a09454633b86d514ae1964893c6d522a22932892c2eb05ea33ca18bc09b00161b4c353831701aa037406f90df224a13048e89057223a32da892c09b062e037406b912701be437c613838301aa002c1d391d121a244928e8c06b05f6034a893c6d320ae2ffa892c4290da61a8c36a8a4b0c32415c65d8cc9194218dc85a50df8da64492613c6d320ae328c1678bfe94a734bc1678c2694971a8c8e843a78982026a114c77504510c5e1d3831690130c0c65f446b8e3a1f1c3b390c0874f1b4c525809a862f0e9c0ec809b0016017c3698317095e16ac2d683cd08d6368c036853b18de36d4080816502821d0c3e387591012415c65d8201075a350c17d90de943b0c0c912480998de0bbc86d8d0088d7026c1d38317079a1b4c00584af0b5616b41c182ef03b2023403786d5096a11ac2398a1d1012449c902871b244e14ec3a1874920ae138c27287c70f7a33245d68a5301a61d643bc82fb04020aa41868d52a40b0c0c90451278daa202400584af0d4e48cc9029126a4671a9c88e86d30dae1b5469f9057196e0f0490bc3ad140548262718670a40b1a8c17e867521be18521e6c6d3001612bc2d585ad03b2017c21484b10e3645c482b921b197636d417e816d1a860eb403d919504010c5e1d382ef03b2026c046805f017a1cd439b87c90f8a1dd43a38317079a08a46d1853b18de04040a081651b690f3618b83a705de02340ec805f017a1cdc3e287470e661f1c3be809b079a489c90283030ce219d490491b7242d489e02f91e7020205040b28dc8a4130bec1838718a40b026c1d382ef011a076402f80bd0e6e1f143b5874721824622541c05f1505479e6d8853b18f546d60ec808d2369468e03690de879b132c2678db0862f0e9c177808d03b2017c05e87370f8a1e7439a87c90eea026c2c68317045245c41e6842ea2e3114c6da43cd879a15926e2c00900ed08a61c182ef011a08a218bcdc5062e36fc181921a862f0e9c177808d03b2017c05e87370f8a1e7439a87c90eea1d4418b91710606468a6e2c3a705de02340ec805f017a))) (q (ReplayFast.packedGroup 6 0x32fc2368d77096235ea236c4af0ce2002c65f809b0da61b541c1921b145e11b406984e714310f3614f822b017202ec02f806f0da60f3438c921919ee360c6bb917120ae14ec6328bad020247b43a187490f8e1ef438e876d00e644ec01c85f710211c661e68719053e040c04d86d30d4e1b5c36a83830eae415c1e089fb06da0eb429d8cb68eaf2a0c14f822b0706026c3ab8d0695070a7c1c1822b231a026c3abc0b90176066e046805f21821dbc3d9875703350f3638c829f0456064436d86d3096212dc1e691fb1b050f3611584b70962040c04d8383150630c41e64a8385361b4c36c86d51b6e434416e8c1f12c30b044984719845612bc081800b12c20c0c38c8cbf0962350a4b0c10304561a9c4b08d3f225212cc88e8d4a92c308ac08184b1096e350c6188d4a853f08ac081809b0d4e0a7c909865b12c212e425a921d23a6365c369911e92c31b4c35386d71b1634bc6e791d320ae0f046648dc9075a05b445e87a786e60d9232dd12b1aa50a7e115810300161bac68c865b234a11a4259829f1a51196e25b865b186234a2375c4af218911ee8628d10862f130c338422b8456040c04d808d00be1b4c375831723a61d8405e87350f921d443d38a83152225846118d8b1aee41ec6bd847b002a0662611c6eb011a31a24b0ca9115061bac046805f0456040c18b91d30ec202f439a87c90f4e1ccc3e3872901361b4c6118d8b12c235ec86884bd20ca3042611ca910dd6023402f822b02060c5c8e9876122952a4618b91d31522345260bc67916dd2a4618b91d30dd608ac081876123a602341b08a9095071bac046805f0456040c18b91d30ec202f439a87c90eea1d441818a83182e130c33a8a1d0bee35dc6318d86982f0c0c035809b011a002c1c1819d00260a9416084c3197e19d4069921b0bee03a46118a1d1b22305a541c30323a6130c33a8a1d0bee347c6318d2c902341646b94317862e1bac046805f1506209405e87330f8e1c744088d77214a46ba408c3170dd6023402f8a83104a02f439c87bd0f5e1cdc3e287470136341468691891021341618b86eb011a017c5418825017a1ccc3e3877d0456040c04d86d30dae1b648b685f71a0a349c5b586530d162dba693c6d30daa197432c9227145d3416046805f017a1ccc3e3871d1b62481c82c80771b3e11646e443178dd6023402f8a83104a02f439b87c50ed61cd43e48751062e34141c18cf72342362a682c09b199702340cd431795061a8c2148619104a1bac115809b011a017c36986d5062e33dc68c8d8b0c062d7c6158b65043a19541e7c2b9057a42ea18bca830dd6023402f8825017a1cdc3e2879d062e343467783cf1a0920462cd8d06879f0344665431795061bac046805f104a02f439b87c50ed608ac36a83cf1a4e0c5c33b8810862f1a8c214861901361b4c18b860322be44fa18bc08d00be02f439b87c50e8e1e7411583171b9e490c6e94d278852467c69743cf95061a8c21486190dd6023402f8825017a1cd43e487a70daa034426084bd079e460415d43cf9a5e0f3c301923095071bac081808d00be36b46939229017a1ccc3e3871d22aa35dc67b8223150646be82c8d732396361a8aac08d00be452e05e87350f921d4404d8c689a4f130c081800b1a4e431468c4d278dd6130c115810305d247d48a58d2d08ba349a6d6d155020648a404d808d00be02f439a87c90ea236b46348cf69b5b1cdc3e2876b1b59455621484c304c646bc68c81d922aa452a8c0c21d245908ae081808d00be34dc0ec92331aa60bdc05e87370e721f143de87470f5e08ac69f8d371aa6076404d91810b36352a8dbc61316c908ae0818d3703b2023402f92331aa60bdc05e87370f8a1e7404d91b723a608aa8dbcd53236e13046825233820634dc0ec84c32466474c181822b0e3148ce08184c31a6e076404d808d0016017c36986d5220602f439a87370f921f143a88747246a34fc89490c5230234448f592331a9548d60818d3703b210a4131822b9a2208ac2298d46a2531b4c894522787360c62903c007245947e615b8d18a30314ec8c051f5801643128afd15f16bd46de21486a30c321b4c69b8cf31aa6352c8c1c6f10c062d92115c08d00be040c91480bd0e6e1f143ce87350f921d4414d809b23d608aa8a5c08d00be02f439b87c50ed61ccc3e3871d19de01dc0038264a27f1b4c5b78b670cba2d826e2cd3718f2354a1d3c0770e3a1f1c3cc842e8207002c1d3806b05f6040c2578ce08207040c375c1d9246a46dc375410382060e9c17d91d300d6026c0058ce11b4f130426181050e5e35bc63c8a949adf12fc6bb4c798da61b541c186f114691cbe26184bf1b61041625f8d1e82070e9c17d810300d6002c6704103874e474c046805f0206130c8fc80bd020a13046c141058e6a1f243d384c3074e474c26083ce82070e9c17d91d301360234005805f098647e405e87350f921e9c0818d191b1634744b08d7a8207023402f80bd0e6a1f243a8809b0da61b543978383145e28d46b7819d0de21bbc6cf81050206413c8a586390d312a5636986d51b5234a46e7907b070631e46db43cf813602346e78d29079e25846db4a4ba30608024b0c3cb08f51cbe39c87bd0f5e026c2cd872e8dd707640ed8d828c030bb486043a78136002c369860101ea0e9c25781930e82258490343a78c02) (q (ReplayFast.packedGroup 6 0x1dc38e87c70ece0f3489d407b81360a7403d83cf23a611ec861875700f60f3c8e9847b0da61b5400581b10212041439790c301360a743cc914705e2017c03786d7070a42cc6378c4b1a4600d40ae808f21ca02f4909865f1b6e415c1e0922f075a061c462438580f60f3c8e9847b0da61b5400581b10212041439790c301360a743cc914700be01bc36b80910d9a0e1405e84b3096a11cc62a8dcf02ba415c1e08cc9030e0eb445e438581360a748e986cd00be1ccc3e3871d102218dc1c28c3890231ccc3e3871d00be0e1462a43cf80f6209408282f11006026c64d847b190a32446468c81012212d41e781dd020614ec62b43cf81be026c14e805f0daa02f439b87c50ed645b41328653043a0f3a178c07b020a026c14e82f123a611ec861872f0eae451c4084855875a07ea408c47b0da61b5400581b1021203dc86184290e36026c14e805f10aa024405e87370f8a1d1c36688590c6e204242cc05f233630e2366c6cd18f5215602f8d2318de216462547999a86344431b8d5285e3041403d8825100610a438d809b0da6326c6488c8105e2180c048809b190a037c6318c9880f7026c00586d30daa130c03d885500d60c0c50e8c8d0362034c084879890ab130c082807b100621523a4cc6d0e9231223ccc6db0f312156881809b190a32446468c8101be215429d8c571926077489148558136002c8628c830122321406f805f0206325488d90fa8abf157c34c479981e61d8607481ca80f710a403d90c3214d1d260ae90da8e5f037406f912f248901ee261810501361b4c6428c9105d2024403d83030cea17dc64c8d9105e3074c081905718f901ee1e584b1020a026c64280df05e2324c369809b00be114c21787990f8e1c7482b807b02da31f2178c09b190202441748103192a490c64c419ba4521d84688410581360a7400586d30daa064c0828c891b1606c4015819b0c6e0b3687c8d7a833704140cd82f91a3104160c9800b020a0b348e982fb05e21cba166c1050136002c36986d5059a1d2483d8489191a00ac0d84749859a064c412810501360a74005805f0da61b5449d90c303620bc407b810905f2215450c86371a0231bc625822302ba05143a487bd0eda33ec1354a19a186348c62f81dd1431215602f8c7b1a5e34340ee90cf10a9286636986d5001606c408480f72186026c14e805f012212d431b8c3918be057409f87490f7a1ce405e80dd01ae328c0da8c089277026c00586d5191a11ec03682f9056e0ca406942cd83262094082809b0016017c36986d5059a11a4244802d00560f148558c9b190245bc25c84370f421ecc3b791d50136017c89d8c82859b064c41286a7127610a438d809b00be326c6408c9108f6180c1e582cd086e31fc3d0821f0f661dbc13342f18db61b4c36a82f088f7026c8df4105820a03440c991d308f61cba3c6c08f22fd1cbe04d829d0016326c68e91b8820b026c26080d1053a002c36986d50f1a1cbc50c81b100520aec08286371a3a12fc6d14a19897e32323c6c0d10016347404d810303262094353878d1277430c1b6478d895e034404d829d0daa326c6408c912372024416782bb17fa087406b878c90b3023c0ae90e290ab017c63d8811a3363152401d0c314891d5e0ee8c7b18de1b3631b8c5e88f7430c236c6a705020d9a1e6c5ff19310bc60d8802302120bc40694385806a057403942f181ce03c40e5429fa1da1c720c9c4c30325066e04d800b0da61b546448d19226206c2081c1dd03c231d48618c948137040c06f80dd0136066c14f82f121be37146a542f1853e002c04d819b0da61a8c178806b05f634741c28d8b19c235ec25f8d6f0c6e361c30885f916bd0e16005809b02060bc417d8d1d053e035436986d5070628bc8e884c1070a31e491143858016026c081819b01aa0bc436a86d323a212fc34d86a30dae1b6413d82810bde374c30886cd145628b430e8a3285e30a7c005809b0206035c0cd80d50da61a8c1788c111b1643446bd863716d621641c284bf01a60c8c5b3865922c90e1667b8d8b0da61a8c30c8d770c062d7a178c29f0536026c081819b01ba1b4c36a8383145e0e14214907b05e231e431b8a9520ae32ea178c6d30016040c06a86d501360a7c1c188030336037c14d82f101a60c8c33f8a30870b1b54369809b053e0e0c0cd8a35145e1a8c30c8a2d0cba34341c28db085e31b543698a35145e1a8c25f8da70c3228b432e83851a190a7e04d810301be066c06e86d3053e437c69b8d531a22352c8e986f119e60bc48968b6485e3040c06f829f033634448e990a4853f002c04d810301ae066c06e86a314a6309c178829f00d6474c17d8d291a3a338425f8da71a5a18442fc9230853f040c06b8c0501ba309c0cd8a530016026c06a86d30d460a7c1e691a300da48fc3788b6b01a60c8c5b78653236d0f3636986a30852180c30c885516ca1bc491f429f8136066c36986a3097e1864609860316ca0a7c37884551b990a7e3698b5f16ca2afc32a84d9227d066e00584c30326040c06f847b1a6e0e0c36a809b0da6035440180d3060633cc05880b3033508ae02f8d8e820708ac081809b0da61b5c36a829f079a484c32d846d070628bc51a865f1b9e415c1e08cc90e330eb44fd446d84560f3490986d30e82360c83d893a879b0a7c11584af00160f340358a1d0606) (ReplayFast.packedGroup 6 0x26c36c810506021b5415b82bb045e0b8410e86a308f6030406786750dd607b40a1826b0c2a118c2d280ab09e509ae0058bcb1786461c03183ad2441050e2fb821d004a007c88181d900161a8c5e88cf318c2018c080826b0c2a1dbc23187b301121d2c0ac81428dd7055c0f7447b8db20c0436a82b7057608bc1708025057a1bac88181d9011a1d2423d800b17962f0c8c38063075a42f23a4c00b17a211ee07191ac820b076404d8105019a033c33a85f70e923404691877303ca11ec63747739a46088c0318d4319760eb407092208e9304143a481e514891d2608286a700f61c3e0f6836c854b1b6416e800b179a20445e8407b8dae026c1e08719199e0a941c1807b1012341c2b08772854b01ec67741058136440c0ec808d0da604146808d2300c6088c1c18749054a415c0058be5008e1c3c39781831ac51cbe26180eb00ce0224397821a8e1f002c5f280eb00ce1c3a152cd231a861b4c36c86d505ba306c16080db12620a9449c87750f921cd405e859520ae36da3a4cd2307063404031800b17ca019c6a186512206076436986d70daa0f0465d83ad01c228241f280e3008e11cc2c684cf0b5616b4397808902b208043ae87c50ed644ec3a1c6bb0de51cbe351846309d21d22239c6d30daa27ec50486db0dae36dc2c885c513f90f966918d430db21b548ae410581361b4c35186d909860f9482b80f30e5e2094239810500ce011c39d81830ffd1c3e36b86a5077a060c86941058da6415c04d910303b202340058bcb17d6018c387810488e70e0c04d910303b2023436986d90daa0b7442c87430582036c49887e3126a15842398d07017a088c8ff485980161b4c36a905b12c22ed2412c38301e61b4c82b800b0db21b543528bd11a96019c2b0873b03060a2c16d8cd312620b0c6068047015a06ec0449051081230f469d8d470a3a2882397c0f30da6415c261910303b2002c35186d9179a34446778d2900ce018c25985610e76060c39780470fff0224145846305b6185405684df0cd51cbe0058bcd011a302406d80bd0e661cd43e387c90e521d4406d808d03320a2c002917901290f96261809b2206076404686d30dae1b541e083e519de33cc6508383075a03843ff8a0313f611cc2b080bd1a0e1ccc2d587c70b5a1d640ff43e58dae026c1e084c322061b4c03d85ab199e1cbc1c1882507ca002c36986d517862fa48c383ad140627ec238847313f246d425284dd177a2f744fb853b08962f82412c09b00f6333c00583e517a11cbe0058bcd07cb011c03386a70d461a9439d836d02aa054c29d905107ca0a2c397481180161b545e1913d17691d5e39c80bc80f7018c36b809b0782440c0ec808d0daa1c646678757070620243b9856119860eb40708a0308e602f439a87c90ea21dd403d82bf19ce0a2c6b34773808e1b5c1e0869b0da61a9c35186d90daa1cec4fd836d075a05ec828828b0be632cc64f8773198d2026023869b0da61a9c35186d90daa352c2b0873b06da05ec828828b1a7617cc6698d4f0ee7177c5154757808e03bc033910303b202343538d11194634a407084b30e7602f41b6873702f61f14044876b08c646aa38cc00b0da61b545e68bd11786416c1c187188e93185433547438db20b7436986d5181a307c2b0893122f20a2c39dc6a706c91cbe11f802e8ac7018c90142cf80161b6c5f9905b17d631e45e682cf038d11ee08082f300c6088c23d409b8d4e026c1b642cd80c645b204dc1570136002c2b1409b8daa026c17c82bb004a0b34377c0f50ddb12fc06942cd8daa026c17c82bb004a0b34366c0f50c6b130406942cd83260b34351861900161b4c5e58bf317c2416c8c18bea8ac70b345ec455fa2b6026223dd20f04d50f3e1c085630dda18d21bfc6ef06fe157a04dc09b14890bc626680d28137026c0c982f1237d0f3619080d2874f0c8c06942f185e20b3635382cc85e3002c36986a30daa2f2c5ec8be517e60e0c31b8a2f20b614ec30c90b517c10b361468364820b1dd43a8856100161b4c36a8bcb17b2088c1c192250555026e0058bcd051a345203dc2a50026088c0ce8d010ac2341a005c09b00161b4c36a807b191206c401582cd013601ec3b98c890da61b5400581b10212310c0ae81050e5e46f414e809105e233dc8e98d19033618dc6c583a72456077c0e8873b1b050e9e25784b1143a35da178c09b00f61dcc17881df03a245c46c142f1820a01ec04d877319121b4c36a800b03620424621815d0e5e45dc38e87c70e8603dc02f814080f7041404d800b0da601ec83d82f123a6066c40483a703a6040c26385ab214e430c2de8c7c874f1b4c83d809b00161b5435283a7079e32321d3c6d320f6002c36a86a508f60f3404d805f074d11ee04d805f21860e9e64291071936037c25c80bd0e6e1f143ce84bd21464812178c6d300f641ec04d805f05e202c405c8103098e481485383c507aa430c6458c8d1b3600e41d342f1820a440c369807b20f611a404d800b0daa0bc48948c8d19fe037c86181b102121d22178c10500f61b4c83d800b0daa1a9417883cfa1860f360d8802b070b1224263854485e3440c17884690136017c64d8c85190245bc25c80df097a48141ea8c8b089e45d4385800f04cd0bc6369907b0136002c02f84c91532481401583d52156322c6428c8d1902320c01c844f01be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c082828317b1041603d819305060b3a081d1a70555026e2668a1c80f71b4c0a09057028201ec64880910136322464a810319361bc46438c9b190a002c5df869b0d461b5c36c8183051607bc63f868b193217bc64586790bbe2e6a081cc89053a321c6408c850986325488d810300162efc075806722061a6c35186d903060a2c0f78c7f193217bc64585df020a098c06d8bfd008e02243978463019a46c2131c21f00c630ac85d85f7057e098c33a4105990a130c36c8677020a19c4188830f06020b6c49f429d9902321464a911b1912040c0058bbf01d6018c03391030dae1a941d583bd03060a2c63f847517fa011c86942638602320a0a0c07b1902018c6488091013632248818c85053a1b5463e81d3075a03840a08263237e326c25a80bd0e661f1c3be90bd22160af43298c030571098e6448c810d4e098c258911d1919098e07081d30122098c33b810484c703840e9806314e9050604d807b191232048818c8518fa0384648809103a6018c64a911b017a1ccc3e3877d221619dc0828c9b0cf23262082c063098619c433583010bee484203dc09b0da601ec6bd810520ae05040f891711b0615846ab800b17b203ac033869b0d461b6436a8183051607bc6b985f3079e0c0413182bb08c6007c04443cf99b634dc36986d91a320b6c15f895f0bbe361a0f7c04d20a1041603d809b1af632bc08287411b1634dc07081cf19ee0b9c031808d1b0e17ec8b641419b0615846c58d370d461b5c36c868b0c26361c33c913e820b355c69b8caf01c233dc173806300162f6436a81ef099e0a2c66d821f020a12c46bb83cf0cee050406686750bee099c3b387c70efa0c5415e82bf23f104160058bd90516336c10f84cf01c2073c1738063011a30ac61b8104828303840e786d30b5614ec2d68d7f18ca04040b18ba302810f3e26781cf00c619ac2fb8d7f0a76099c632876f0202058c3d9874b0281041668c80e1039e0b9c031808d017a041407082e700c6002c1e78bd8820b1cdc3e2876b099e04120f7ccaf039e002c5ec8067011a1b546c184b3098603bc237830104c60aec4978463003e07bc0bd808888df002c5ec84c31a6e038403182e7017a1cdc3e2876b1a3204141e7c28b07a1041617380630cee19ac2fb913a80f71b4c03d9057020a026c1e78dbf1b6e1bc46df8d431a021a8c36b86d90cad0f3e2cc807b020a026c2cb83cf08de341c35186d70db21a2c3098dcd0cf217ec545912707362e9a237c6a30dae1b642374597a206076400586a717e634346e780eb00c6484c2b0873b03060a2c1b68ced03ca087c10d82650b5a1dbc3d987b10b2d195e34586131b7619e42fd8ba68b331b5c04d880a88df1a2c309846e88eb0b1406d90bc88df1b4c2b086f1227e2dac3298b64879f354c6a585610de2354c67986d30d4644b48db4143857e24c203dc1050136440c353807b028634046a18cbb00c60eb4070846f0e1e36da0a1c07b0d4e1c3c36b809b07820414005859917a233cc653865b1aa6352c031814280f71b5c04d83c1020a440c0ec808d0da601ec6808d431b7e32ec03183ad01c20f3c2378db708ea16ac3a4875f0f7a1ce43c180bd0cae442a23ac4af0e8d11be65d81d9011a484c05e87330f8e1d640ff85af1b690f3e6a18cbb075a002c5f280670dae0f041828d2307ca0e0c071863508e501ee36b809b0782041488186d30d4e01ec2378599199e11d46508cc9079e32ac26085ab0dd60c4488e800b1786038c02380671992328434d86a30db21a9430c8cb70a82180c0bd808920a20a2c27485ed1966331c64f85df17190f3e353911d1992328436986a30daa186465b860314e6280454783cf15111bae031922f03b202343754475a206076404686d3075a038423a8d0d231e13042d587490ebe1ef439c80bd00c2450429d8c5c88eb03841d681d9011a1b4c0318475096a02f439987c70eb21d1c3a485aa8e8f018c36a80d1056e0af485e447580c603841d681d9011a1b4c26085ab0e921d743af87c50f7a1d1c39c80bd096211d48f347498b5a07fa375c0bd236a1cdc62d87c50a761e7489a8cb68b331b5c04d83c1020a1b4c66785990e920eb43758d0d231e341c2b0881502851d2636b86d30db2332466185610de21a2c60b8cc68dd7038c02386eb03b202340708063220612d405e87370f8a1e7439987c70efa1d6436b83c102860eb4033874908c602240ac8201221616b433b904c8e9312d403191351b511bae0708063220607640468dcf242602f439d87370f8a1dac1458265043e33b22ccc00b0da62fcc5e1905b17d60eb43788a7a88df1b5c1e0910303b2002c5e88cf3194e196c6a980630286352c23785990dd614ec630810124291bae3528d3f0a82180c89c914308f5166636a821d043e0ae41688cd288f7018c133446f80c607640468c0d01b202f439b87c50f3a46d489b8c6083eb1b6436a90f1056d050e88181d9011a1b4c35385610de21cec53d836d02f623e40fb81f50b3202f463987ae80f71b5c04d83c1020a0c140a1807b0452019c66780e30c6908a600586d517e62f345e186370706485a0a1d1030da61a9c36a879919e634448f58d53100e295c51786f10452352c3e4836d0ed214ec8d08d3e820b026c36c86d5020a0c0415b82bb004a08bc170814301ca46b4237814284d707940f3853e8287) (q (ReplayFast.packedGroup 6 0x10c204ac08b012911e60488478885f0194217443780ca10da21ac065086909a60318268829301840a4414580c205120a3c061028d04fe030813e88ef024423b40978116025a155c08f05550aa604782a88e231f1438847658f8a1d9235ec7c70d79173e3e385ce8f731f1c91d47098f8e1c223d2c7c70f491e4e3c987c08f6b1e4c3dd47b38f661efa3d7c7b30f711e563de87ae8ebf1ef43af470d8f921c323b1c7c90f291c563e487628d7b1f0c35e45cf8f6a173a00cc71500311c4638880188e1b1c3400c47098e1200623b5c0dd00be1daa3d8c38303b20bbc1d147ab80be073c06f8167006a1daa300c0630c011e76080806121ed1d9e0e787668f3303cc83445ef8d6617ba1c9c6d5072514b635a852c8ae31b4c2b845738da615ca2bac6d30ae915be369856e888f01b4223408980ce02222f6c6b30bd917d635985f48be31acc2f845f38d6617ca299c6b50a6514be35a852e8a571ad429545318d6a14c2368c6b10da10e5636a839487231b541c845778da615da3cbc46900f51e3e0058be88f17002c5f2477f80162f823bdc00b17991dd60058bee8ee72064153446b81c20b9c031816708d645da395c72b1f951dbe32486e88ed747a403945fd8bfa3eba3b3c08d01f6065a3adc0df22ed1d56254905e8e4300d406f805f011e065c3a987c50e4201cc3a8c16b1f051d3e1458f508e8f12dc2318fa48e83193416d473b811e0e0c155877b0f661cc4237800501291ce6174873884cf3c6c111808f05d20a2c78882bf04ce0a9a39cc0e1075a0c4a133c7750f921dfc3bb87c50ed6011c071806305d201a40bd808904ce1cec07087388e770ba418983ad0e733d1c2ff84631e7d11be04781d9070611bc0cb4735875a03841c182e90e6a3dc239bc08f0ebe1d6c3de87c90ef21d4452d4735811e0a2c7a68221057e20641554733a2261dd21fcc44901d6023c0cb87530eaa1f143de87970ef20aac1548017000e088415e8f4d015a122c13085dd08160fe47bc46399e7204040eb808d0e5618e40b18ff88e570afc1458f5c8c73088c17380630c711c6e38d8e8f0e561cbe7ae828b1f951cae173808d04460b0415387750f921dfc3bb87c50eca036c01e916b062a093c30d8ffa8e373f2c02380eb05ce019c14581831eba02247fd82bf22d617fc2318ff28b2f02340ec83830202018c17982230b2d1c667a8828b1f211c5e174865b0dd63c5477181d91f220404389c063241e0e96031828b074a3d42375c2e90dd6088c047806321821dac3e28777054e0afc788828b1e351bae111808f05d20e0c15587770f8a1dac03182e921811a6e0ec806323c1196e7898edf020207647b48383011e0ba40cb87550f7a1de415582211e9a0a2c7b8465781be01cc01c8fed057a46ea31cd0e1054d11d604684748b3345fc0a485950e9611b41d4459785561c4c3bb4475833a11be23782aa88e716ac286857488df45ec3aa446d8f661e3a1f2c2f303b20e0c86083a90ed61f143c543d18f261eaa1e7c7c70e9d02f686082a121f901ee03d80bd2385050e04580db058a00f404a40bd80f6050c05e800b17ca0a1440140bda1861a9c05e837f850a0db21a2c0190e2e1dba05ed0c300161a9c36b8bd9017a0f041bf91d306d902f604881b3036a430c00586d317a22ef48cc8bb517720ba403081dd00760d1404a872b0f921cd405e84b320ae2faa1a2c00b057a0b041a28bcc86ff430c0058bd1230e2ef45e181dd075a0dfc5dc80f902b6002c8618bbd00c247321bfc00b179a2f4436986d90daa06dc0848bb505ba42ac1608941127a07ac4a2892d0c720dfc5f5430f81f2056c09f41438016050c140828317a90a960158424833707ac3664143900601ea0a0c6d523a904160058bd480f7002c03d8105177e0a14643410580f6002c0a0810500f6474c36986d903360a940a1828504fe0b6c6b1905707061b4c36a8d331ace158449882bf19ad050e15283830336041403d91d300160c3c0a1827d17a9050e0058bd10da61b6436a8bc705b6050a187c00b20d50a9603d91d300162f341428d14833701ec141819a853b07940694229805a10920cdc00b05022f52082c10500f6002c0a0cbd9050a355a082c6d7020a0f0403d91d300161b6436a814117ca350c65d8d2307ca0eb41c18a09140611cc0cd8dbf0caa1a2c502419b808e474c36c83030136133c338830f04fe0b6a0a0c6d7020a0f0403d86a7028203bc0cd8463050a453c1b3419b80f6041436b83c1028208a41e8914d01de474c0cd86db0d361b64352871b053a09fc16d80ad094a071415280870a560f3a152c07b020a1b5c1e082a502810b3e0a58118853b0e0c0ec91d3220e1a8c142827f0c220b3c14e86d905ba1b546a98cc922f242e21e8c1d90dae0f048e9819b220e1b646888d2f194612d407083ad04fe1a2c696867910360f421e7c13b020e150214ec29d0c6e4542114c22900f50a7614e83cf194e036c5ff43cf81c20364606430f81de02b426f82a4859f01946af42a581de1a948a78540853b02f439987c70e520a746698c0d007a0b0c04a429da2f242ea114c303098643ba0a0d1d300161b4c36a8bcd17a22f0c38c82a5070608a41d68303099e026c50189fb0ce22f8423889f917de137c25289f7089a2f72082c105028201ea131c4410a81050617d806b0d9a07b4236410580f6) (ReplayFast.packedGroup 6 0x387c6fd83830ac61cdc1558def03fa1de48b38069220247c466584af0b1e38dc0f6853b01a638b417e84b91c7522f60bb8a73032e05dc52d804705da088c1c187c70ac60aac07d8777233a2a2c1468eb902e6022445e916095170a347754a83832e088c5418e1f1bb61f1c07d81bb1bc52a0e0cb82ed04462a0c544c1bd1d1d2a0e0bb828d032e06ec53acfcb04461f1c07d8eb894e70a347444a5b851a3f2a14ec0690539295e0ec81cf1e71294e342833a948b1a2434386e8946b17242f24a2181ae00cc0394197943238145108e7901ae3da40cb8f12946303442794a2f81e213cc27a868720bd28b61d587b0944328647028f131ed2288479580dd032f065c7ba4a2b8b0e1ba20cbc1970e3a01cc00280070f8d065e1c182ef079e465c0cb8013055528867b88f691e2605dc0dd8eb301f628843e38f749443088450ec2871e99065e1c181d9032d286650c8f7083f7088415381fb049d1026282840894330a340bb4a09a1ba09a2502c4a51fa1280e81484bb20491d3e161874e94030cfc1c349fb8b0e14b200cc13f20e20062154c2a900f127e625f84f28e6b039439a49f78e3a1d6a4b0c3d3083d257e0168420928b231438e494188ba479249fc7710f4610ca49ec02904c124ee03980331d11231611188c4927308c4130493580ee24c686b8600925f05740b58f00925b1c74462d0f504c922f623188599fc617fc7eb4825a0be086a40dc4a901592066172917d054d205630090dd0f391cc6398872c9023464c0394809839e00d43b547ab87a610823b9c3d308451d96039871d220a1f023a7c03d0442025489082a68e63443c09f4639811e0afc11087728bfb0f6401744ab87b20f5c35742d780a20b5c25580ac87f301cc86c879c85531c74882813e83f71d943bb4177855205dc39841bd87060fe20bbc177055206f40fd8f9b1f2239fc79783ad1e2a17f47a881d90c72382c01987bf0f561dac7718eb702b2041c02a813b0b12071a31cce7f1e5e0eb43a785fd85ce089606d803d058a200a0dec07b055207ec78a81771cfe08947cd85fd1c1606f47c8442d81e613ca0dec03301b606f4865872500ee3eac22e8fae837b0d7c0bc8033027a036c0ec808d1a4207c4173806304ca09a410e8013043e3d4431c8eb7020e015409d81bd0a0a1abc2169149232601dc0398faf08ba05ba216c50500d210b415e880784c21c662e9802e885b17dc01980db012a1cb48c98077085a14ac82c8fa48e2713fc1f6851e8c7300cc06d86390e3a1c7c1e790d5032e462c32b81268c73195c03945fd8e3211ae06d82e7007a087c16282650ed245cc04a42259f360dac77180db05ce076408082251c16436c0b28faa874b1db48388148844b0b9c38941fb8552088c173817703f639b416082a70eee467430041fb84460b9c1d282ab054e0e0c1608e8e82ef0aa43988177055211ac78a8f9b1c1607641128f2f03f6089e0b68faa83f73e6c1d682e703f60994003876a83f73e6c1d680df0eda1d7c0fd422583763adc31c8227044a195c01a80fb1f360764173875b0e3a1c7c1e790f521aa0664134812909fe17f434c473589f21d5427a463983763adc173826521961c9431c865782d63eaa31cc75b03763ada235c2a905ce05dc11186390e6a387c79c846b0c023afc3b490cb22ce1c94153804f0cae1d260b68ff88caf03a432b47478556459c3c4473584460b9c30087690eda459c3af82ab070637dc78680df075a074c0fd872b82da3c8a31cc6391c3e1804865872503763afc3ad871782d63fe231cc22305ce18043b490cb22ce1c9415583831bee06ec755875b04cf05ac791417785521cc40bb82a900f618e41338f2f1f361c5c0bd8f908e2f3e44071804701123c5404680e1039e0eb4173806305163d4410f82650eda432c87a875f11661df4257874706263eb415e81ed015a162c3a4847284cf1c5c1338f208e2f088c17386010ed2459c15582a707061caa31cc2a902ee1c5c1b58ef11f3618e47904177855205dc398cfbb1e323e3438dc2ef0dd70e0c11183f985560e963bb919d04c905de02380e305520fe478a8f9b0e2e05dc04483a508920b9c05a81ef08c63e7c7d78fa5078e17fc237c269228610c21d2c1bb1d6e03ec071804702ee02247c881d9011a0b9c03183a50ed2432c87988b303321d1c2ae90571f590fe615486eb0e363c82154cf131eea3da47b5838305de0fe473c82c101b60aa48fe87311ee211bc702803301291c86080814888df39e406d8f6905823c4c1458f4d04421cea1fccf131eea07647b482ef07063dac1fc8e0508de3cac1d683a30f12459c155801323e511be237865b83763aca237cf1301f607641c1872087f33c4c7ba81d91ed20bbc1c18f6b01c6196c39a80471e5605dc0dd80891d6603ec237821d07f1195e02f86568b3307842cc40bd80c602f23b9c2e50ee51cee177873a9007022c88b455f8116157a3ffc06318551f8e0488d908f930b9c921422b85ce08aa385c0650e151f1e177846e87cb018c1f247c585d2442a2cdc4bb0b351f0e2599132861f074418746ef80da1bba3e0c1d123d91efe0e890c68f7b022c83b47bb85da45aa03bc05f00ed01ce02f807280f3017c03c407580be01d20cbc08d032d099603182648133022c04c42a7811e0a9a0ccc08d03310676046819c88670194219443180ca))) (q (ReplayFast.packedGroup 6 0x16442b44a2f90fe28b635b86c6943b1c0c19a83c294331c0c3744a058a42251634786c6927707dc2db492f8d1a1782462c3570fe521a609c85308e33175438c48598a0e15ba40dc1a9103314342b84331863e0cc2109c213040e034a164c30d0591201e1f384928f8f023404885790b02212439d88568f870c043ddc22f05691de63a888688eef024404584908ea3024404787468e9f0c9c1de4749898213bc06947478b96190239dc4ff0ad51cde03187a1228a432c8a4800f08f51cd604884b50f711cae84180d28e370f2c22a871788620a7e14f80768dd7079c07986348cc701843e190730291195e01c80df08b601da2afc0db091a00fc2af45998b0a072a2cbc29f00e9158e17e8685098619ba16ac5a70a1a15ba133c64d0959089e06280c30ce107ee3578231100d06f61d681d30ed5065e0ee813e82ef14342bc859d0add040e15f8221103102be0bb80af02063da44628e0b032e089c79741979f22231470581bd032e035c0dd8e7e832f06f44628e0b1e2a348c69081bb1cfe00cc7cd82f3050e3d4410f8265032e1da486584af22e61c9404b80770916112451741bd918a382c32b8eb6832f023403182f303b24332081c0af05aa040c0cb80dd01ae07ec78682ed044606f20fdc1fb1cda06ec1338eaa83f70bb411181fb03762a220fdc2ed0dd61c5a081c0af032e040c0fd872b1e1911d601b807683f7040c05782d503f6065a0dec1bd1e710ed630586ae83f71c6c3a48f388207065c16a82ed015e05dc08182671d563c6c0dd82871cda1d3c788410382ee02bc16a81970b320ed408181fb039a07940f38fcb05da088c031808f07063f8423a8eea83f703c41118159043606ec2de8fcb0cc63a2417e86850e760af419d410381e2158c06681cd03ca079c0818ef102ca3fe2081c2ed0446018c1c1810305561ddc8ce85971e063c1425d84b71e0e3be48b086850bee0cec82c82bd050e3bd476c803903f5158e07882ed0446018c0ac821b037616f42b181d9020630b4331c2ed0446018c1c181d902060aac3bb8779233a4404905847b19960ea42ca866320550ed617682230769196e2ed86ae876b0ed432d8fca8b3329d41da822300c61cd40e681e503ce24bc176822300c6023c75f8ea70b323b2239ac73501e2056410d86ef0b7a1cdc75f8ec91d82076425b81028e6b03c40ac80cd05fa086c2de87350e6f03ec0b587c71ff11cd675f8ecb1d92076425d81028ac70a1c2b147178e2e3afa0cbc2d5032e37dc38d8e1e8e5f1624374419785aa02bc0bb872f02b203b439a8049051a022423182ed044621647e591610706065c3b44599870611d6080859908e91cd61468a748cb70e0c3a38a2c8ac73a3c3a78f5c85ab02bc50c8e0505aa3cac0b68f8287bf0f7c1ee86ae85ab286470280af05aa035c73c87510cb50b567b88177015e286470287511d6606ec73c8f7505de1d3c50e41c1811e0bbc8744103811e0bbc1c18102832f459c15540af82ee065c2b180d5016602bc0e08e0b01ba035c7978e7f03763c5416a8f51050e3e4234dc4550bfe01e4343d0d708f50b5610f8f9b08563b8c7c881e51f363adc6918d21076a05e410d81bf0b7a417c7d68fab05aa1a1c40d833b00a60bf47cf85331f62147437888ee88571a6c86e8264838305dc46280af8ac602c406a819702ee1cdc06e80d7015e3c3473681c103763aaa0e0c00b00de07047688f1b03ca3c8464783b502f2086c2de905f1e4a0b54343881b0676014c06882fd0e6a3ca4793846708821bc42fd8916838303e430090dd027d02be2b1873701ae02cc0cb80af0dd63a3a057c0af009e158c39b80dd0016065c11180b301aa05dc0dd8f3919720e0c0e0881b05561ddc8c9910f233a1a6c8b08ed51e6a05d43e383950dd200143448079116a188c7a342a98956107a057c5630e6e03740cb8223015e02cc03182a91e723abc1c180fb006a0aac3bb9193233a1c441e2807922c2112421585f7117a3cfa154c5630e6e02bc059819702ee0aa475c80fb006a1eec7e5481587721ba23ddc22300c60e0c155877723264674388807922c20f14224842b0bee22f47eb42a981aa02cc005806f076a0aa40f28179037e086c3758d791d7e3fe482f82d50d0e206c19d805301a20bf47f685330e6a3ff47fd851d08ce17ec22088e6855302cc057881501f600d449d8ef1076a02c47fd87bb00a63fb422d82a88f7735e400580b301aa206c4a281bf0dd2417c344833b057a02ac3dd84f70bfe12fc7f949459af2002c06882fd06463ff42fd91610e6a432c224872500f124ee111806307060aac3bb9193221e467438880790d3645841e28449085617dc77c88bd897e111a40ac8151d4d1cde0bb8737117907ee2ef81fa92631414295481b85aa206a39bc1970ac602cc0bb893104461cda498c28d1f96088c05981bc925b13fc2b245638ac63e442b18197126205dc7cd82f3050e3d4410f892d221924c62b181771c1623161468f908ac7065c0bb85631262251417688c50e3a24ea4a2c28705da25148868073006639ca498c931221a01cc8f280310072296c0738f5905a628140564a5b850e3d9422e8f6294af16f410d456382ee03d40bb8563117b37dc397c28d1e35158e0cb856305da088c3978737837a387a397c2ed0e9e1c6c3974563832e0bb4111808f00c605dc5418a57117a) (q (ReplayFast.packedGroup 6 0x379c22e84590f3638a42dc8e1f0016112403690071b5638de3748e33819602fc2518d9709e9207e443830d103d38a60368e289c3f01b470f85bb1c53406c22e90209c3f115422985bb2059382e0ee90da8a53009c00d85290b07160c20f4de78f36307c6f18449019602fc03680671bce13d47058e1f08a2115c5ef8e291c45387e7058e1f1bc611243cb80bf019613d4714cd9720b9387e03680671c2738cc2258e289c1702fc22480cb09ea378c2dc85bb00ce2f9c0368e2f08921ba471f8d97089a3892702c01b17ba37de32386e89bcf01b40338de71bee37ee4308e2e9bef379c03680671bde388c22b8e329bdf019c22584511c51379e3cd8c1f1bc61124251879720b9378e0368069214d1e5e013801b0d6a1acc211478b8f2e1e2a6dac0270036108c324841e9b63385c2268e128f3735e46da8db11aa6219403388450a9a378c3cd88619c4a113471f479b9b62354c43288450a9a019c6f18e3d1b6a1124013801b083e122c03384971c6a01ac0338e071c7e1e6c2ff88609bc736c46a98865108a15346da8de188aa1b226edc45b2039374e2c389309b6b36c46a988651af221142a68db49b9f1a441ab4dc99b92019c0368de11d8a11747614dc99b92373622a84531d9937260338dc908a2379a6e4c0671bc936c66a98db10b6137162e885ee9b7f1aa42a04dbb8e6a1c726dbc449019602fc2278453201e40b4279848b092e1e6c8134db580da359c80d4db18aa6151c6bc884e9b5b1c0c677479b879612c406580c70bee16ac2ae879b086d36a62c38bbc9b4f00cc85b4da39b4611742298fda9b473f6422a8fe49b3f291414b4d9b8d6e1bca697c21f1a5d365e013801b0c8a190c210479b8f3611da6c8c39b2125363e27f851e8e2f005c00387169b17190c2f64d878c961ba26c1c1230a4935fe03680671c82180c7174d7ba3de0c526b3c0cb018e01b40348d669af301b40348d778a0a15026b9c6bb1adf19643794d678b5614342a04d6382b637aa6afcd5f02c2059c7524d5f9d5a057476943a5874a11ea6abc0cb017e13e432284f29aa70dd469d4d4f8afe06a40e24d4b90521f3c0fb88129a8f15fc3744d4380d601a41a4836c9a7f174430a4d3b80d601a41b54d3787be414a699d0d9028d34be17387fe8e171c2c23d4d2d8afe072a694c21f1a4f0bd423d4d23827634862c4852a9a3f011c07180889a3b13342234d19893e0f542404d158ac20672688c1e105ee48e2390c1d70e41343628783e30d5d341e0ee81489a0b15f423e82d49a0307c41d84cff983e135a67dc0f30b8933de0e391c70b3133ce1b783be99df1b543744ced8a0a1aba673c6272151338638286e899b70fc466bc5cb0bc1334e3138ccf8bc61a343624ccb99663326349863a8a371a4c28d85e4998f1b9c661c1c7038a013c0564cbf8ba217b265dc5c90bc12f0e2f785ed00b22f0a65bc655219132ce2c88564995f194c2e6863a9957193405582dc994f1004209802e854b00741524ca3860e19f2650c4410c291a1e3438076993f021c14c4c9b858a39f264cc6a90a893256043818c99270fcc2f04c918c861ba2647c44108cd323608d8c888f6719943d988b29917172c2f14c898a922812643c4710c7532162388640990713fc2a581230a413206283857498ff00cc38dc4b10e3531f62e886ae98f7173463cc2a10c7931d627f8591208d31ce2c8856698df14342ba4c6d841a0efa634c20f038d3196183867e98c713fc2904c618cba42b262fc2a1070d317636e86d7069e1abc11e839698b712d41e58603086d315e301843498ab120c244857d1031312e04884b30f71312617981e12291310e0f380d2987b012c0444c398c56189c56f4c378c42189430e8ad6986319645754c1f80d2307a616c5cb0bc930ae3548614984f0c341d745978b2e10ba611ce5f02ca391a60fc06d0a85306e02a813a982f13fc8234c13a3c60252080c0f902023922608c1150361303603090e2981301640174c058dfa421a601c5d70d5d1cce17283130e66477a5ffc4b90bf210c243bc4c510ed2ff631e8bf385360e425f7c68d0de52fae1a4839097d3162c05581ca90ff17242f148638b021ba242bc5810a551fce32a86f48ef31fcc3bc88628fe70244046887f0fe6296c42b487b81d213da43bc3db088d1de63bc887b0dfa21da5f2c6fb0dd12f86045808f0597092c16544278d2a179220ec41d0042109a5eec0e901592f36029849f17870f5420f48778ef2421c43d47c78af6141c296477990ee1f1c3bc482d8a0e14c2402c1a903911f1e402882d10fe1adc3e388630aa61b1a424c1530a8920163e38863100a21fc35b86c70a922124517c40f0fbb141429747c7900a2f0c3e38bdd109228bc5e685510fb92f762078532979b083c5e64bd98aa21b1a5eac7010dd12f46328858d0de52f36402808717970dcc0c74bc390fe1adc4168bc30d8d2f1e35485ef0bda01641eb841e978720142a68849177f16045dec5050a592ee60a6906c976b10542f948c582a60d9a402c7f310ae046c04680910ad61a5c46247f38fe62e8c4024bad8caa18fa5d1c1a916cf0d241c947f3811a023c1c6833f0fe52d7e3828215077d2a262bf8a88953315245164a9587ce14aa548c1530a7d2a2e2ab86c6951306a42b84a83867a0d5a11dc23b047a1aba53ac5d5005d29ce046809114b7) (ReplayFast.packedGroup 6 0x10826d8c6ab0c29368e0b092009b3f037c3854d7f82ce00d40de4d57878e10ca693c2bf0e711c5e26483010cdd1c2e38b870a9487189c3108a429a330fcc6164c6b8c52188c3168b8e986f27dc571865315d127de32c865515b921862e886108fab234c31088cc8fa32cfc1f98b0e8f97186c314862715c11e5e56c8c3715a51cd601987348f1f43740a34765843e0bcc132475b8a0e15c239fc6af095613ee2ec802e846b08d427d473581ae304c039473184760aea342c4c70ada16aa336c5850e0237da335c66b01a219b22ddc6b90d8906e63018d26808701a40dc80430b76114c22a8f088b7701a40338df108a237ca2c1c58b039514a608d8bbe894307442c140f981c23842021c0f90a52010c0ae81b9089e114c08d806900ce16ec0c38de709422efc2ce87d31b1e1f522ddc76501f112860dc845508a640b207ccde7037203e40218d530892114c2278e3b08aa002c06580bf00d613cc6ab84f90b161ba47c28db70d0621e4301902e81f306e402184531bc1010e29480430372046c07c87650892032c05f84f31b52354c74485470a9a219207cc15f02361124036806900ce061c2a18de301f216ec5df8def004e006c3cb8e332092107a07cc7d71aa6154c3f0405d98561502021c52901f206e408d844900d2019c39887351bfa061c0e8805d096204fc71a8d790e8a31ac3e991731c4a0fb402187d103ae12746ee405d8e62019c294811b00d21cd40c38dfd094201740dc458381c2303202ec7cb03a2019c5f3878f01f2112402e868521c603642c18ddc8d0b01ac0338e0705ce0bd47078e410d0a38fc3ef83750c5a1f8239ac449019602fc29481b90e621d94279848b09f201ac0338e0701f2128439a8ddd007605143a2874b22e6432c04b80db1c1e1a147208d7f050e34a4701473580ce2f9c3c784490b07160c430473180ce2f9c3c784a10a52112406380bf02b2056c6fe87310eca086a398c3b7042a032c05f84f31aae4122250c52900ce1284398815d02be3852398c1b900d2019c6f584531dd912860338735037236c4033873500d62f4c0828449019602fc39f84a11b3e1cfc245852900ce1cd4224810517a6160c6eb803b00d237ac07c87651bf2074439881d68e7f14a408d8449019602fc013801b09e62efc20f45839c66032c05f84a509e613d438085830dd11cd60368da285af03e409f41b9837201b46d182d7037214a403687350e7e3f0422e8fc28e7f14a40dc89f701f20574036806b0e7e11747bf875b0e3a44140cb8ff68e7f057439f4c6b804e006c24b904f0f8e107a4fbc06d00d23bec22e8efe9023077c09f477f861a0eca3b2c5bd183d1cfe06f806d00d601a477d8f7d1fea0b9c70547358eca1cd439f4765889201b47198dc88e7f01b408d8449019602fc013801b0e7e3724279841f0842170429686a9050e17ba39fc58b00da019c3bf8449019602fc82f8a4509f11cd6224806d0f2e27da2dcc45b1b190b5e0dc806d05ae3d0c036845d1e81129e07c816701ba00d43b242d785ae0744034806d03aa3bf463581b90a52019c3bf811b0892129c82e85b91c0a072a253c06900da059c06e80350892032c05f84f309163bfc22d8ef300e6129438f8e6722e6075a16bc1b90a52112406580bf05ae13cc6ab84f91022129c39f858b0916059c06e803500da019c3bf805d0dd229143418d1908b601cc38e871f22e6075c7428e9b1d220b9c24b87351d2934660b380351d323f0c0eb91e30eb51cfe08d86e50395129e06580bf089213e46ab84f300da129424e84a70e7e27de6c6845b1b551cfe0b380dd006a01b4033877f00ba1ba452286830e7e0bd44fb845b200636ec03949f785ea059c06e806d00ba40647e1873513ed204606580bf089213cc0dc806d0a5201ac4088e77094a3ddc22d8f7e902301a4036806b1dba03e406580bf09e6122c01a81d70e5a443c3e0473fa012116c81142d7837214a40b380dd006a0b5c408875c85af16b40dc852902ce03740fe41b980da019c29481b91c5d075e06c8096837311240dc8517004e006c03680670a3a388c20f8db50a9a151c2c581d705ae046c0e542d780ce01b45ef877f0dd2379c03680671c6216fc6a9886483af1124013801b094a107a0dcc06700da01a46f6815f02361cfc6ec81d71bea06e40da8187177a1f4a0ebc11b1d1e019c03680691bda057c07c81d7027e1d1486a90f30e7e376408d80cb0252066402180411c46380468c8e2d0ac238c416b81870fa63a962c48bbc85af02fc16b806700da2f7c3bf80cb018e06fc37485bf0b551cfe01d806700da01a46f680f902521cfc88281971c393a3e03680690f8e150c2ce8d531d1321142a9884e8b07009c00d85810b0539fe2f686a90a61381636f80cb017e12a470284f49cfb01b4035861481330b1404c4e798c8632fa714c21f04c9387e64c85ee8c0b19643024c9980da01a464c4d9f9b3e13e2294c5291bcf163460f4ddb88a2115c7114dc99b92401422e90069b9311646ed479b889e1154229900e8a5311246e4879b1bce38a422784531c3e14a42dc900c9c3f379c7148e1f0f3539ce11187fe9c6f092c1ad4e1f8892113c2298e3b1c3e38da71dc7971b2538de2298455089e002c22486e91c66403a714c79b1bce38a470f800b089201b42dc8e3b1b4a407422d8e37200938f617691609c77)))) (q (q (ReplayFast.packedGroup 6 0x44ae8958b52a27b0d3c1a8802ea2770eb47a2481f903e1fa289cc1c50392039410d50f9a1f212b289bc2f9056944d61a490ad06d944ce1ea8482a26319546cd512f88e232ca896c6b30daa0d3c2ea86aea2572c0c894c471091d449e2388ccaa24b2c4436351238aaa24ea5fec5cd0cba2ff2890c29b1fc1447e2c481350a65446e10883c0a22f09d42e886129d8b13f434b8ec4a2270cf41aa510b8caa11c4821863b05361a4c1ca81912075441e79385f0a20702642f650fd83220a6c5f050fb9fda0d5287bc47117e62eb2878c589126137de08d8df69d4f192475350ef8d6619248074cb394b632cc0c88693214943a614d83949d8b3b1429850e58d2a0d52871c6550c761a3437a4f859f0a2faa3f2c27506ea1f927bbcf77206143861ba86d0a1bf09042f850d9861a196433f50d7861a19fa869c5d10be1429e36a90a7005d3e467c88beaa1a30f5424350cf8dce14aa866c415218f19242f650c58b221bda861c62b0d8543063238ceea17b154c36450b98baa17b285ac24b06b142ce2ec86aea15b08d41c84f038b123c0a6d6c6b50c8a161c6d64c2b84ea30aa852d0a5072939fe09a8e7ea157161c20a8930a14f0d3c39f50a585361902851c11b20d1413636a834919d90d661ac904d0bc9420e1ea907780ae1082839c5d504aa17ba835c5070af614aa834cdcf0d8d2c4635b86b916213dae3218f6aa0cb175412b85ee952b092c54a8c2ca0b70dcc7fd505787aa21aa828ca2d206e092c4b4504d87ce046c298504997163d445c0503d8af6141c815c05900aa14c2813c11b0a5940963218e949efb0c1c7be501d87e6363a213c42706a93fde4f78979175e3fdc5c3501b87e6147a807c6d520913eee2718fbaa013016421150078d721b1a802c65d0e85400e1f685471b1d3ff60c88b669ff709d43f243538a3a0d4c6164ff78a923fce12590369fdb0cf41c84a05824628127f1c24101260a6c16f4fe183220e52765c81b1d953f5e26f894e9fa3092c6454fcb8d3a18427ddc4bd09093ec635586109f5f41ec29e4fad87e637727d2c549139d29d62fa85ef083229d27cfc33507793e6e0d483929f2308d43f24f85846a3e127c6c191072d148e1ad83570d2e1a4429185df0d893e161b787e49f07054c81e4f7fa10e27b27bec1f107650e9e19b83a69ef3110429e4f7785362faa66dc62b19b53dd613a87a69ee318ac66b4f6b9d2a21aa7b4c6511d813d9628e8c2c9ebb0fcc3a3849305863462421c57f10853d661208dc49ea3173432e863a9e9b194430b4f3f82362812795cf2b06b13ce619582da9e6b09d430a4f2f86563c4a795c6970a453ca651689ee9e4f09041aa4f258a2a06bc2b84f238a1a14f26eecddd0a453c8634f853c95332a644f74f1b8daa0d246014f1987b613142414f158d5a0e4a789c25b05b53c460c885689e1b161c24b84bd0a56142428384889e0f12f427c4f058a0a14f2781d0390a5614b41ea8131005d3bfe0d281c89de3161c7784efd8c4e18ac4ce4ef98aa6155c4654ef58b0e105c4344ef386de0daa778c4150a553bb602188349027010c409482f808620ba775c11b07313b8e0c8896e9dbf00ac010813a9dbb1a343204ed98a921b2276ac6b717b13b4e27080d29da3143c0174ecd860e0eca765d07b0a7a143c87c4ec985361d1a4b5c12312d53b1608d83569d870cac170420381e6080c0694ec184ea185a75fc6b70a9a1b1a75cc1a1038d3ade1f1848897c32f843204e9587c63a52759c23d045e17ba757c6210d893ab6288802e959715242a68aca9d5715242a68acc9d4f102c65f4e9b87ce17b274ac3d50bd93a461f884dd15cd3a3e0a985429d1313243384e859b9e1b1273bc1910725399e354853c9c83172430d85e09c7713fc2914deb864e37aa71acb430cb22cea719c6550cba2b7a718c6550cba2cf2717c5110d5d38b65c2859116d12f963588be49c4b033410d4e238ca62d0270ac39b148d384619382e093ef27dc5724e0b819200ba703c40b0be5381634a83569c0719648564e0183c6034a6fbc24106b537d6328868a9be70e6c1d84def84b617d26f6c5470a922b626f5c25b05c1209e02188269bcf18a466d4de18a42377634b83569bb30c043384dd78a8e15244cf4dc98a92152c4544cf78b0a33da0e0c1d90381200e06d88029b77132462a4db78c3a16ea302c6bb0c0934562868a909893018c6244a4981ba2922331c1df0cc510ae179842a8457037c11540998d560e4a01ec03d01311e6e3cd8dc89997195466541db83b63452676c6b519d9315e25c8c569873187461c480982ce20223e2c0e10f89166e0f0859a90eb15fc43a468583d61a120ebc03b03ad21fe30d887e903715fc40d430f80c20c3a3dec0d70f790ace17f82b2907f20fc056801f00420ad4068848299a7180c3854be18d2615aa43ac1a90ae521be010886b897a120a421c1a90ae21ab41cb4841811a023c4b7483f8186031415a802d090520f62e686408fef092c66947ed864e0f023a8c7510fd91dde08d835a8ea31ddc048808f0ea2190c324883f10822eb442147518ea220f4322886f10d602440478bad10e91d465f087510c9a1fda3f2c34906c91d463a887e48fef1d4441f47ed8eee1fb23f8c6270d911fb63f686490fee1d443f84db58dbe421a2cbd125000600442cb4da9820e007401584231b52) (q (ReplayFast.packedGroup 6 0xd24476891d923a0e428e6c5571275472e11a82929ecb092c71b8f65206d471e2a490371b1e177c36451c38c4e46f2824c58d20920e4a8dfc29b231d46f6645867d057e463a8ddcc2d0dff14741ad437b8dfe0dea8dcc58d0ded46de0c881c4927b015449e4bef97de18f28dac4711eb946c63478566a35f110476051ab8dc224c28d3c1f70b69448632a859117de44828d2c54b02463782890cc73224218f28d1c12306b54686818863721ad467e0d98f3693270c344c9519b87ce17928ccc655231d373e6e786f68d9f11fc89e437b86f61b3a8cbc6290cf5463e2e5863ca31b014c8a04ed389a23b4a178c06d05e14626125835492af422c4ab5187a1162292640c589035232028b2c3f11b1d45361f98cd6a26b14fc2a084cb0b5544b60e281c7224b013c09d510b8aaa2ada883c0cf09e543f6079821b019e13da788c54b1e21415628786ae9cef39dc639504983224232788c1f70b653b760728d3780a6072204cd0e1013132ce65385ec993309f430a4b53861a19f258ec4130be12c1637381c4953311c47a849b182460d5a4d2c65521ad268e36f83c281332e8c04c48d78a1a1aba290c4c70905026604c85211392270489689b10a9228b44e54521813214844f68c99135a11c44ea8cb313e9148664c8099225a14844308349225a326404c89a5134644bc4df4861953226e2290d12d136613fc7fe914c8133326404c852110c22dc45b4834917fa2d8c2e88441215a1852430c86109fe235c58e8b530a962c125e8c26f0c292c165b3819120762c1446e4b53a25a3ff45a94b1d970a152c48d8b0582a644d24a2c19106920e5c48ec2350f4d235e4308d8f07ce235c48e8ffd21f924765818b8b08e2442c8248e791711235e5c290bd175d218689690548a43026429088d710c215244a285490a3e0f9c51686c70d221ae45b285d1220d218689688d716462c7435b834917fa2c6c516855711c2054c220854317a2218246bd12d163244d40a988f10e27154450245219932026438988d70a922c141a484ff0d661b54290811b02460e4c0c88c73211a40ec48e858d0b6e054c0f88543030e110469b4b058692152427f852102460e4c0c8854918e6423489288df0b1a110474748d786923c4427f8edd11ad2c063218dc491af0d245828a2d0aa2235c0a98bfd1602110443085430ca242562c68d9a9e230d244b588ff02a60e4c1b98087031606cc0c64af58c8617d2578c5d1194120ee1bc818e8e2720ec389912d06922bc42388cb315ea155c4778edd09fa2a441c9858d1e213b7673b903a95eb11c457a8191128a40ea57ac349072e0a6c76e86c695e30d245a38391046a0db40a98a2d0aae23a241dc713225a20ec57d499383ee0eca41dc83b15ea1adc2c886f3200a19545798af71cf2190c209840122ca3712389d12d16ce2fac0c8829b15e1026689680991bae32648c3871306921b544d289931391269673b9188932726944c983ed212a147c56589c2a31331cc39d89af08e227ba389c9a7132a1c4c4e05187a25a26fc4d889b3217b16442d840999932026485e51798246234a895c5470b612d4e581917916a640ec5c250bda25a41548958b671f2206441b8916d217a43f457e8ac311ee0fb46c1512ba25a41541a490bd17d608d4895839281cb07140e480e5015944ae1a4819121fa29e456191230f4e23da87ecc730e762c5c2388baea17b2c0c5678b8507da44aa82acb21168a2be42388b6721fa2faa755c4ff2075387e32a867a97c3007c016841e962301341494af195e22c645948a9f88e22f8204cc349193244b404c8643153e4152565c4fd18f92a7e54f8e1f0a921b1c34786910d72147c1aa83e7048217c42e88b1107da2b8a54fca2d0a9215345658eab153e43dc55d5055a17a415455c862d169541568c39189145a115c5564099993202641f3918d069244b436a8bc718fa415470f85490d8e1a3c28f4c7d8d6631f28c6d12d01320f9c64c918715f62c8c8948b46a30f461c8c4ca2d0aa62a74555912f1565461e5788b1922522ca285ed0a9157242f45974099a306026270fcad116aa387c2a68d8ea0ab28b42a4854d0aa22b2c82a8a91159216348024c7389fe31ca8c1c25d0be9026604c85ec9c3f2c141f68ad08133387c04c4eb39a860d248a08eb3072145b68b69102a30315242a68551119145f62c586490042029c20c90f8a2db152c2a78acea2a32cbc2a98ab8a29f2cbc2ab88ee9c3f06940d081a90baa174c11991512281326664c84050832387c8a7516ba2d629b28a7c393072a0d3c8a74e1f9932106420281a9034206948b68e1f04aa307c8a04e1f8c92387c53a517b8d7227a28b6c6490b56032c8b68232a2f32d4c27f8b2c9baf375c4cf89d50a8e26f26ebd1771bae154c4c85177932a15344d9516b8aa6297a881c90311a6151c4765055a0aa15242a988c6a0ab45ac2a688e29933192488181a9034241540d2858b0c921acc36a8ecb095a029c2f685f50d521aac64c81faa2e3010c3e7516fa27a0e428a7d14f228145b612a8a74a2d723245568acf12d62aea8b2c255228144b6878841b080e141489691619a8645028afc093092945762ab85531139456e2e686530c79455630a861104e619c28a8c5ab1931453e06482b4a29b27044d3903b13a1452e3168998a28f44f41c95141a27a00bc89fc1a50725) (ReplayFast.packedGroup 6 0x2e92361c705042a33ca272c34909ca1b0c51688f28d871b0c27287f11f3621844be901d131e28b44a9498f9f3625f45168d8f07e23f5a4beca2d12c9218627286c30fe20264430901d1b1e0fc47b2897d09d2263a4bec4df145a2682430c4e51f3628b47f989ca8fe3139454a84e51fe628b44df46c389ca026442f87f10d8628b44be46c39fe627cc4e386b710c21b0c26e8efc952b28b44ae47f18fe21392479c9ef1fe625e242fc9d3013113961a484e48ad70fcc42f44e5813215ac47f89d3152a23cc5b484ff09c923ce04c856b11fe274c54a88f30e0a08542c285c50b1a0e4c0c8908d157523ce04c89d3163213a44798abb203a254453589a516292c6604c89d3157640748b28aa69577258c8ef8afc952b15ac47f8099168a2be44e98b2108e22d3487b8b4909d2123c1f78ab693a7167440d456b91fe3e142b549c192f6092c4f8456b81323e6c484856b16d23a446c7456b8ad6138c04c456b9f3615ac48449a789ba2baa492c4dd124915ae04c856b127725ec6f384dd129915ae04c84dd124a24ec27f851f0ad60fc44d28aea92772db46f38ac2924b2a5c6f38a66921302644ad8b4d168a138c26e8b49156e18a432a91bc91ff301404c48f396e2407458b456b92fe2a6c5d88f9b16e20e4c0c8856b2342092c4fa48e18482179242fc3f1154d13965a2901b16250d4e27284d301a502661a48098847b1624296409986a6026411e8b7510be1b5489f88e10d6a16245bd8bfd16e614145de852b02721cfa470c8e106a6026411e8b7521c22de45928b7b0a9a154456388fb17fa2dcc2208f9b02a62d3c824854291c30d4c11e809921c22de45168b7a847b0d4c8708099047a2e5447085490aae2ccc845890891c302648708353047a2e545168b9691b3173431e423d9f0a0d2411e8353013223847cd908b11fe155c77c88f3121e102489788d891ff28b447f891d9276243a47fca87117e23c635b8a8a91c308f41a980991f3623842a48557123a2392470ca2d13c22ce45ae86c719061ae44878f7517210f3e2ab88e4847b02641a990e113be0f3c2c4823d0d5a0cf48138356847b08f41e7435386920d4a44cc0fb23e50fae10683ea8e53110c3084353847a0d4a27dc6af07eb175c27d43538e520fd41a983cf170e2ca4854861d16fa3e6c5a8896b20b623fa291c24b23750d4e1fa8729079e3e6c44c88e10d6e172c492854d0aa223c427f869906a6148a478c8f11576021c1b981530316046c291492587ea1ca41e78f9b11c21adc4aa8b190d8a18743158b27155a110449249578bb22f42492ccdb0b1a30ac29e48e1965e3d944b44899879e1ca41fa90509123021c14a472987ea1fbc44885890d6a1ca489f86d5113122461fa89d107ea24944d98729112223848bb8f9b138246d444f89a709be274a470c891145a1ca244cc505177a14ac09c873f1b6e273a448c3f513ad1ca61fa85b3a1c227521fac5b311c20fd454a85570a921ca4639859119b6255c44c47298b662a542a485570aa60fd447087290b22336c48e8893111e1024897889099b7092c3e6c39306aa064484c47298b662a542ab83f5227e1b5439486b50b12336c5de8505211604e429587cd0e7e36dc44b4cdb84960d6c61687a582361e92639c23d0e51300e8518bbc9357229484589b8913f19548e14861937640744d543f58b662a542ab83f5230e21821fac5b3152a155c2a988e107ea16248458505113a14ac20483e72252227a1fac5b3152a152447090e10e52375c35b8591072208d480286f307ea26da54ac23d0b6628b43944a1d86de1c0c7cf48e191c208f66a186d519da14142c486b517d63a9411e81390a5612ac8a048e18b661ca47cd86b7145a155c2a488e10d8a18741b98f83163526be60190b3228116ce7c285b28ecf092c3db45b3879e141484587670b121ad487086d5072606440d089af0b2216cc1c88567046a08ec34b836d056a01a40618ec506ae086c255811b231a072a2d9c59113da262c45481f7225e16cc4d685550812267a4d7c9f50f6e092c4bf47b786b60d5408d8695233614c23d2c3e70a651d9e1e7858921c214141c981a91392258c54a8b68887709d42eb843b0c291ca61e790e11f361ca42a48ff719b61d9c8e3901d134226bc26f87f113e51d9e4b28f6513951ca64ae89bf049640dc6db855716823dd447743cf86920f3c8708099173a11de5bc8b371f3639dc5ad43cf869243841e7896713aa092c5c285cb1716469c5fe8c2d17020fc45f58acf053608d431e83f588823d321e7d1a7079e0d24870897f1f363ff21f5c37914390f3e3db91a721c22e8c8ea83cf128a2da21e7d0e123aa0df45f5829b07d647841e743eb96ce064463989c8879f092c61683f507d6172c3a3863d05960b1c32f80db012e1ca41e787a508ee164463985b50ece0d6a8eac9f516e2092c6418923041a2fac1b8829b07760c1c16347b7a34e43845d187b712fe3ff64b189459ffa31ca3dbc34921c2469c5d187b7175e27b45b48c8318e6251448d47b7a1c2469c5d191d523c22ff41c9819118e6272453c824b1fa230b41f883f517e6092c1659031058e18c406d809722e61eda8f0d12f23bf346412589c8a3ab27d454d8b71049646d46168b1707e22bbc1c981910e76468426f8bb0a3a7164447b51a79f0a43845968b4d14e22e8c5908591234e))) (q (ReplayFast.packedGroup 6 0x52c14484f29003204c417883910023e0c41542898836101c0658de70512032c203841b1bce08cc0aa91c906cd2f0e1b5827b0bde258635583668513175412a826d047d052e32186b3178e0a248c18e790bea17b435186ab12c2052c380868b09b619d4064827106da05540fd414b8c860a248c18e7912c22f7435985f50bda1a8c5e191030dc244bc32182890d662f1c8c185f50bda1a8c35583731a7607ec0a5836697871c0c5ba910292c3190c14488498bda1aac2fa827b050e0d923c5d0f30e3d0a26321907f10921c04144868b09b6258433a82710f16015c5e1813a8f172124321896120b22f1c3c585bd0a791e2e144916d10921c0432184db0d16258433a9159019a41fc3c581c297870dcc5c34979842a16623c5c1b10b3a3d4a144c8490c861acc4bc85e905122f0c3c58b7492f3212432186b30bde1a8c5ba48498c862f1c42489611d2225e4062915920b210b488d914122ef054c2a049798c863a444248bc722ae25e488d512fa25e450288dc64312c2440c36b86b31cee17bc35582a9009a015c14c81cb06e644ba748c849066e455c74849618c8637142e882750c2a09744b04e91866e0cd43218bc71d22097420f83d30a82055c0a9821b22813a461918337066a190c35985ef0d461aac154801b00ae3a44885c37311893a467488b3303953a4606991db039139de3818e9101820844074910a9093190c5e386e10db621247489103017e37142e88c7d04ea185412e83d31bcd21263218bc7066e21244bcc25d19e639da424c33722ae190c8b6911b178e37142f785d319e6212468e853c90931b843218bc712f213cc4fc88491665446e370833522363a428b6c6430d6645ae8068098a2cb1aac1b24e25818638928a8c1e3036145060e581c70212306a897cb330859441e02b813a94630aec0618a309bf3441c2d54ddf85be0b8418f82ba9ac70a844b74829904e010c2a488289033167440c4d5f9abe37e46b18ddea01b1b545ba4f93880e14242984f8b857e28027b5c6430bdd3d5e099805a9e9f40347f74c9b9f16326c7a74e8b9f263edc1608e8a9ea7190c5e38f6b12e93a06369912e9ceb39d47c78e8705863d5a73ace75057e0b147404e759cea0b047a9513f87360e22897cde711ad403680686f1202124ee0d3893a856f0be415b510b8dd247740e35025a04a120a883c0c1220d440e7488ef50d153b5e02c85ec9bcb0a8416347cf9bca1f3a758cde3038e072c853810900ae01ec6fec3d5005d282e5058a0d0a9a288a505c549141537c624385d307aa17ca4bcc58b0afe190c2f785f50d16174c83f80f509e6107c067805712f137966f88eb11bca05847544df19bfa37c40b38ed69bfb056c0ae8dfca1ef3d9449450a7805a00a436981b1019e428e902807a89030f84240509980d200ba44cc2ef1131416e43b85210a7922661c18898a0a3132c2234f4d9e9a25fa824c23309e540762bf901ca04f144408c501d8a2a069c80e85210ae940762bf89750ae2120c0d382329ffb068c2b84e919d221a2a7fbca29231626f27f9cde70d5d282e2a98a0a9faf29c41cd8a289f3f0da408986ae9f070e6c6304f5b9f6e3d6c15f8f929ecb261415089ec9e9b2ebc1508a5c928f25242a489469bcf0d2c6f34efd929a259c2a3895a9deb030c06286749d8b14344ba4e91898613ca73bc41f07a614f26f3c34d005d33ce26084f2955b01ec5ba48c99192231c2ab8aac919315442a488c899cf1bcc37c86bb149e0e6c5464cdb8b12141c2ba81b70f8d269e4d39138992b45b4881910b165931ce288834d0d5d2f562c49039005e04c42964b758b0a2f522cbcb750b2e4542615c1531522150c28784468e1f1c3c2d54bd1829e061a5c3c15306d52df65be8a6714e2151c53f4b7da2d615342a48a6096eb2bbc5a685471715165e2a6854915a10196032859696a30e6c1c34b4f821604343574b33818a033c10d4b1983d6269e0f381c4931f162c13349798362070a4bac57f0add25661cd8e029297027c0e3493b8a2a15c247fc1570a8923ce36290a922f5227e2c28ce08a473e1404c84e30a461ad41a480990b0a1b545df850519da04e42958d7911e6100c4c745238a46227c4ba897919ce02646028976913f13942918099113e23fc2a6893b09ba2b9249dc6270fee242685489ee91ff2d0c6738b46913f148c04c889f180a2eaa44fc0990a46227c1a488ff13da092c5f99030913f3014549452389ca02644848523113e153449d84dd129524ee04c854d0c4e42a426e894e924b083c474c15306e6325244fc95919ce2572291c099124a148c26e88e88a47227c291854d09ba2682492c099124a2d2c854862b09ba2ad2492c627113e3f444df4909813224244928c0512752496602895a921324242e58099180a249458c89f1049617941f889a6963302646f384dd21ae19545774925924a0262484c099180a2422559d08b115523a62a685231339223e474854d0aa2223a474c9470ab2224a467c8e90a9a154446748e9956615644744abb89361ba254ac9230a9e2bba367c6ad1dea06a436749c78c3a189c4f2497d853625f24d7c1a90ae9139627286b50132161436a8349227e2efc2828ced027214ac6bc84ab214e263e2ed823b072125f6234864092a725c412589e68d9f1ab4367857491e71b544d74861852e30f414847f18c3e) (q (ReplayFast.packedGroup 6 0x34c27684d724b90f3e35983cf0aa249842749257120e498e310890aa4c315442a488fd0c3a23ea1e7c6b30d6a4944274925f0c3a0f3c592525f964e155c4735259a4b2277c30d89f0963322a4125890c813b41d421e843924aa492408d86e50d3e00bc04e80d302ae2c6429f48fd8a92154447e409d82361b9435984ed013a072c109925d24a2495c2a8854911f5497635986b10d6a496c35892591b92275292bd2510c4e187492b49018a921544480525b966e2d2430d8b3ea4b31acc35892450246247c30d890ca0eb1a7c29e854103da492408d924d01a603cc83a52578aa2244a92ac69d1e69494e08d818a9077083441d418b86e6062a928c6b30d6a494431086271661494635986b5166a187459e524f8d3e054429f81e7030d493634f843d2497130429e52498d3e01a40368540a0eb1b9483a81caa48f0c8c1388296a48b1ac4921c9150246279a073c6e50406034c07381ca900319a440052418dca1acc36e88cb158e48fe10785c4a14f0c1c853472f8d6a1cba91dcb4f005d48e611d82b4a46f092c6675235855e0e5a4afc01f12bd48ce12d92318c9617ba0cfc19f005d48be0f5839289031434240522d875a0ba41124025805a009400f916ea45314148bb51bd8d6a1b4c2bd86e881c716248de4047808e038a913c05117b9489685183d500f5488e2828a90a4432efc2c0921f80ae14aa7c1c64b1f05487632485f4a43712740278bdca4330c0440052178dca07128a1c2f304d1355e8a18d5688df17fc179846e9e2f023c0468f16a42b255c8ea802e843b087415a4cd38972334a909c0d700ed07fe0ff8e0f8ebe1e0a6f4cde902da05847734de99bd2058c70752118da6413c03d520f85e61ee2903c3cb096210c2902c7850f891cce11082bf0e6518e67298e4d0c723942525c1d1149604fa0adc15b1ca9480e32585eca40303ac8ffc1e5043547f6024813aa3f703ac10d4d2996e62cc42a48b8e8f6b17ec69487710f6a18ba8fcc737086247d600887ff802e1ffa8f9c3d50a4147c636f82daa3db191c16d51eb8b3e12f42b751e982a606328f3c36f06c935ee06f8d7b00ed08a602c822904c147868ea8de7212d477e2e88f34a12314f42a081ed21213cd62208f34a3bb016413051db86460cdc14080d30cce184a8eac5d7088618528e3c6a90ae215d41f18520912b1ab429f4893a38e22542a48892a393256c4b3854b1135471e2ab855112a947161b791c384ea0a428ded0390a5546ee14d8a009deb0cd43818b010d1617d426186751dea0c0c148829306f201342328088a34f14442a051a186e208341dd50a78b96429c2f1506f8e060f027d7d06f1f5d21ee24e887a9b3f0b9c6cf518d8dd6461e25f853ca2f70ab404c512f83c603cc888511b80be487a16bc1df05ad066625883cb085d03ee07d81cf0331440e2d781d5149121960ef81488eb715ec3ad485381be01da422c1a91e291fbe19f83888faf103c6c5436986f2063200dcd5310ca378c036806b00d2006c0128dbf0a8235e434f86ad0a1a21141b4885306e61f5c4b587eea14f463c120829b05b542663238703065e1a2a1a2c21f068a1d924c7c0ab131d26be2bf89ae9bdf192c6f74bb58c922ed201ec0db007920662bc8818927715fc49d50658c964192840c6d5214d41fe83d807a817b0a8c05e43699f3e0da482a9098a093450c134502589c6120a196c32d063a034a7c1c25b1b893d4e02480889cff17b48398ca6900303cc8d647cf855a0e520c5c08702a6062a1c2c0cd019e19c20a6c14b09c60532144c39b0de905360a588010b16190c839814d082a08cc2fa85ed0d521aac2988131005e01a4167414d829a052c1448801070a008c0338069017e031c09d821b104e3bb402191810f9d0e160a588010c8641cc1c28e790bda174c73f4dfb8f3637ea1c2c14b1002190c8398405070a174473f4e9182aa36fa73fc6a9005e20e60aa854120a214fa1c2c3850296200420286b31d0120a60aa8368870b190c839814b1002101401786b302aa14441c2807b1fe50b3e8e28366833f379c717414d8296162c321814d082a39fa0a6c14d1dda010c4148a2d107105360a588010c8641cc0a685ed0d521aac2e98f530c8605342f685d30d561aa4839814b100200bc09682cf0c8617b40cf85d31cf2135445e8e909ea700bc09681a7059d3a462d58e66870b41ec1c24e7782a62a44705c6ad06cd05360a588010c8641cc202802f029a0dcc424cde706cd2006321841923050a262c586430d661c0c84086e90bda125c03d414b8c8641cc359814b04b60cac2fa85ef05c21a8c35585d300a6027c5ba82a92092008c5ea40e381c602b2119c5d3080e17b20fdc5f50bde174c20f414b8c8607ec0a58e79080e174442490731cfa2f520fdc14b10921624119864320e607ec380868b09b60a242f686a90ba614c433a81311c150a260fd82330c861c0426d868b0296212483984070cea03245ea41fb8c8641cc8b686b30c86052c2c482330512200488186d7109240e473b85f50bda14c4355813103f539de8b686b30c86052c2c4823305122004424840717a9200602188009093190c417c41b23050a2638191cf1ced08ce8b682b70466175412a826d069608fa119c6431092052c144841b080e1acc417813104664094556482f8c8621241448bbf02950a268b682b7066e) (ReplayFast.packedGroup 6 0x37446d586031a1145d602c84248853014c35986b507aa10a26d7c2f522e9342e6d28085188d33f667e85fb0bfe36ba67ecd0b0bf233f2848c085176d37b602990909bd703bc7a94d8d83ee37ca643c5cd190d33fe13a829699eb162c0e34be58afe31ba5e5c275170d29d6238874691cf192c6f548a1881e24c2426c32b0d1520ee15f8e528f7b39342ef8e588f5b09d48b286148aef14342bb47618c9229d23a1c2750656191c148829306e6347c170470d8c8e2f92367c02f035e451a302c1a90d9e0e4a2add1e30f79057e0af89bc89cf03ac61e44db899a0a72235c9c713b218844ee415f87e626b208ed1d10c25021608e808509ce14740af812308d642a408e808509ce14740af812308d61534359890f11aa49546db891688d71ac4359890d19ae246a0b4c49d01d212f427a415f8d661ac40af874313be495465d89e682bf1acc2a68551113a1d84450411d810a1ac435a811d137a42a44df411d823a139c04286b10d6a057c41d88ec82bf02140af816902d635a408e85ad09ce021463b8cc517da0dbc900411d823a1ad427386b1165a238c2ac88c924aa2c9c3598db71649047627380850d6a047423588ef0d621ad485488ec88d7139c04286a10d621ad40b4816b09b62d342358d1f17a62f041b781b507263f5c5eb44db810a1ad42ac90a9157111ae6b48bed051a0a2c1428d4d19d230842358d08823b139c04286b10d6a047447690a911dd047604286b10d6a495408e8b410b762d32090c2150b89047635a84e90d624954090811d0892021435988e710a22cdc5a4855b167e21343d684db0e1a32ec2e483c70c09136e35886b30d6a136c59b48e7810a42a241dc553118e49542dd88e6900333fc06947618d6222a492a8db71145139e1b984e68a3311646cc44e7810a35a226dc24710fd10a624f8424861f117c6cc426b8d3e14fa105c26b24921a7c8c680d2824b1ac435a8dd70d663bf412580e7966e37b45bc40a18a9a082a04ecac71bda2aba042c11b013a0494050808501e62f2a050c0a1061e046c073430f8d3e1462105c5531649049604e820b0142492408d86e50d421b7435a86e30d3e139c46481250852150429e85a50b3a1d242de83230d160c041c890bf0389049604e820b09ce028408d86b30d6a049428e88c7155e05a40b5861d15620c3c2cc8d1f17810c3e26d92490dba1b8c13588010ec2084a092c09d0416139c05086b30d6a138c20e8d8d1ab204942a88169155e32c430e8cf51561049604e820b0d6a1acc05084e3083a3564273924902361b9436e889d1196231c30e8125119a20ec5ed80790e3a441467a85c5196214ec1878c6699eb492434e86dd0dc609ac40091db0d1520ee372869d1a3e0a140e481cb0c26078c40044e78d661ad42a692568417028492486b30dba1ac435a86e30416114422e845709ce325426d84ef09c610746c68bdb0112347c01088bd107609ac400876101a520ee08d859889cf139c08d883b00fe33d48489217230e0dcc0c45217830635628c3c17b1ab1424635986b50ee533d634f854102f6357241dd2490dba1b8c9278bdb17be12fc82c80d30cd21d86191868a89cf1acc35a808517b6139c20e420b82361ac435a8ab7133e048c469883b0dca082c3b0483b8d3e039c28cc4c1230d039e92486a10dba1b8c073921706461a2c18187a681cf1a7c54840a1a492046c35986b10d3e33d492090910a3a14645758ad90f964914050925d0b1a14f422284f881431b9435986b10d6a030c06080c5010a082c073883b03962df404f80a11dfa10741868d38a4bb492437286b30d6a1a7c92e853d0a7e3654221844502a2108c069807f00a6016413981cb02f20a5292ed2490d3a497490b8445099e184290bc20301a607ac90b525d8d3a1a84139911d0c29491635886e50dba083c2e292170b1a16740c8908d1585146692090910a3233d408d86e50d661b743588547248a2de410785c5242e16342ce8191211a2d6a922c11b0dca1b7435886291712083c2e292170b1a16740c8856716d9424635986b10d6a4242920c6b30d6a4904922862b0c5a2cd2920ccf502b2046c35985190a9a152492e8ac72482083c2c6859d242e2af40c88566a4bb046c37286dd0c4e2b3410785c5242e16342ce81910ace2b0292cc6511b3533d63598cf524b215342a888d10c4e232a92cc6b30d6a491492bc5590c562392922c6b30d6a345e5578627156933d635986b10d6a33d468b9091966e2d243148ab69a2f048c3a14cf58d661ac4486891f0c52234a3a1c6b11152153c4cf409d8d661ac49299255079e027434d925924891a6e35986b10d6a496a04ec09d05c603340619255079e1a8436e86b10d6a1b8c27483230d1619441808303072242442c692570d361d0c67a8b4d23ce3f5a67ac6b10a96048c4ea47438d6224543a189228d3733d468b82231ae2117c0f78d7517ae05ac01a869aa4af1acc35886b50a3a26f459b8a290bbe462a848c6a10722137c27486e50d3e14f429f8f190ade42fc84891e70435424608d9216813b49541e7809d20ea4974276925724921a7c06790910d42447427692570d3e49860ab853e84d71a7c1355257a49213640695075a49241d4109820719ff168c67f5075a4921b9436e85c50b4a135a04ed24924aa0f3c08d86a10d3e41d421e826d013a055429f811903d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec72782f91ca2088c64a81130382394c17d8e4f021e392472b82f91ca20e0c088839720fa398473186f10bf62942155c10f1c92044c0e08e531cae0be4728838305f6393c11181d901a210ac07b802b22ce43cc155819d0c6e414a0e0c7ff1c9e22cc6ea805f021e39240898e5705fe394493680f718aa0702459c10f1c92044c3ff8e4f1cae0bfc72883831cae0e9472583ad24da1ccc13f8e4c8fff49b40ec810f1c9202343ff8e61097622cc6ea927b24da34bc93c48b383b222cc731893f88ba397a459d2831cc51ffe62a806324da07640878e49011a10ac45987851cae1ffc6ea83a51c961f1433c8e628fff0764031810f1c92023421591490a76396c93a905683b3043c72481d91cad19d68a281988227395c0878e49022203dc01487ff1a3a440408984cf0992398472e81db070624fa089cd1d22021ffc62d810f1c9249947278113022200a45fb8bf50cea17dc1da8e5b127e076421580f700560e0c7399061833a12c4829c55d0912397233ac6750ffd368e24484830afa15c268ec02b0222044c3ff8723021e39240ec808d08564994727806318b61d5c011817b095e034c68e8e610f061db401480f30d9a392c72983ad063219dc33785f71c7a24fa68ecbf717ea12dc72d83b524fa347262dc02302f646ca3ffc10f1c924994727802302f639943ff80d501a612fc26084bd1cb6398472e856118b524fe49f8e5098b7316c940859a8fff39940878e4903b249947278063011a10ac6d18c550eae45243ca914520a6396c30187ff086d414e0878e490056008c0bd853b1cc2166c2ae85611cba22f476990609b4717dc732810f1c9207649328e4f022210ac014893f1ca239cc62ac111021e12ec25c8e6120fa396a49fc3930575183630686ae885710ac6ab8e530f7b0ba472b478f804603bc376442b8046393c17a8e6502f6130c91e43f983c2395a1e3c6ef1cb506e6727821f1cb606e43b887a30972180c8c08434856b0bf48d6407581ba05b403a42698f1e450a127d0cb1c7905ee0bd8e53085649a46ea417b9cc610ac6ea83a51c960fe472781cd05ce03840bd844908c6119472d8e590bfe0f1c8fc893f04d105ee2158dd507f2393c127817b1cae395414587651c9905ee0ac81cd1caa05ec3c78e46849f03041fc8e4f05ce398c2158dd5019a07bc0448c3d0f7a007c01080311c9a087c62a847b0ed21c5412782bd057e0ad47284c558bee17fc8298e5a98931e043e28e568857398c1fc8e4f1892037472581e503c6391c7248e5724fe4464215874b20e2001c865872324ba17dc8a14c49a4ee0fe472781cd1892396c2ff845523f20bcc72b4c49a4fe315472e809124ee397c1fc8e4f1b46398422e91e52326312472b4c5587f2393c93b81cd18aa112422f8e5900724a0c73290b705ce394c2208562a16f49fc1fc8e4f00c6073485b808d1c9207a4927528385ea000a62ac3db07f2393c6d180cf019a2fdc5fa88770bee4a0c72c803908b601dc38e90f51c7a394483d8c550a1a06b43985283892e3c6293bc0b51b46398425b92771cb5368e1fc8e4f039a07b40f38e471b46395a134c0bb07f2393c2ff8268a4ef02d41fc8e4f039a395c93b8e6103da079c7238da39b46392a93bc0b501760fe472781cd019e16342598e5d07b6493c0f48c5487f349dc93f83f8a4db038406f8e4b074a37521fcd24507f1497603c845b08aa396482c8e5a87f339341fc926ca23307940f18e470f3a39221fcc46f1baa00dc06f8e5506c2398c72383f92232497472452818f2a1e7a93fce5f184605b40f28e4aa4ef11bc6ea526d9aae394a88ccd5724da39946ea80dd1cae073406780cd1ca60ba41d691190f0a0c6433b8670a4db375406e8e571aae394c33c87c50f0249148c9910d1c99355e1408e54907703c414e47b58606133433743a588de0e9226dc30309b511be1428e54874b397c3da8e4f1cc6019c93b8e5908ae0e9472d83c7107639441808e570dd6398425b846e9077393c73183a51cb617fc93b8e5908ae355c71e43a588c6393c3da83a51ca2088c731927701d649b461e80891c9a1ef401080311a3a17dc71e87690e2a3954127828d10751ed63da9277a4da07ba3dace631c9e399472c92771cbe115c92b87b4a4ef398c33c926a8f6b39343de87b4941328240a347218892116c22383d31cb10e9626680eb00ce0c0472b80d3053a0bcc0f18e471c921c843a590cb1c5249e2007c1dd00c2003c8a4917f233a49da007c00d001e0e92699c0371a6601ca93ec44901aa03cc0778e4b1baa397c0b691e4a4f717ec7315279a4ae393209fc015002e04fc86e847a8f431e7c3d09071219604fc93bc01308f549d62298e5ea4e7074c17487b8a4e3023c1779148a47b0b9c1768e53247a3942604c4ab181149be2ff8e62a4db060c72a526b9ca649a61468e54a4cf0afc18a526586c2395292ec1e31c9539ce0478e72a0af180c25c9145233a10c400b81b89b5f125c82b40038bf6000c6d7525785163952343ce470a763982001c003001e1a1a927ce472493308c86d524584fa39528c0ce5f08a2398a64ac1b91cb507fe39c83ad03a607fa471cc95119323248c085590aa6238a920c5510aae2c928e4c3ad1e61385670a8a84a32303748c848939126472290bc5390d5d3ff62bf8ffca4032e142a58b44a3b733940428c32a30f) (ReplayFast.packedGroup 6 0x17fc22a87791b3e1f8c3e48e5d1cc2008c0138e511c7a43d438e8c2323c9009e90c8717004e20ac26f85208203044417f8e510606399403c926d017a37547318679248a393408181010c6e1e0472e91931b5e195c72c411180d605ec8888e5d022a044472d411580d605ec376411180d605ec08886351cc104460358e6300f202f46ea817b01a6130c73285f905d60fe43f1410185ca499a03cce531cc6044c03c817b0bf617fc7328e5b05fa0bc203cc0bd1baa0404034806b00da01e47278e5b08aa39541438e4d043e00dc03b871d21da43d423d80bb0869040609f8e65017a37540bd814902b6393c30b81112412034c72881151c7a395c3b690f524161e5438e8101017a24fc6ea415b84ea0526089813f1cca02f46ea817b05ea044490480d31ca2045471e8e570eda43d490587950e3a052472d84b90289052605e8dd50e4202f46ea8101a3ca0404611411185ea02f46ea817b01a212bc08883c7028b11543854111817a37548248110827f05ec03040ef85d6452205ed26b24ae02f4732806701de05ec09f84bf01a639340cb8e630cf20b8c1d28e4b0bf6087c23d919d189102f603380ef02f604fc25f80d324da0c1c1d28e4b06060c047278e511cae0eb492b8e4d0c7202f4399413f81de0e94725806702f6396c09f81451cca130c06983030602393c7288e571c7a46743c08d2724f1051692b8e4d08de06e209fc0ef1cc6019c0bd85ff0bf2393c7328303235902ce01b80d500ed001e1739193233a001a058ce4703ba493a03ccc231c8e49b4729817b00de04543778e5b08aa02d405880b300f23984366806b1c9e17fc09f87a1086101e66118e4724da394c0bd806f022a1bbc72d8455016a01e4088843500d617fc727407988aa1e7c3d190710e4e20440028078822b37549368e5305fa0bec17c8e651c9e39442fd8e3d0ee21e8c08a8e5b08aa315a08acdd524da394c17d8e4f05fa39942fd82f91ca238f43b687952416395c08a8101802205ec29d8e610de234442cd83e506fa157408041159c8e308c9368e5305f6393c72b82fd1cca17ec0588268822305ec06a926d1ca60ad473286ef01a6396c25e80f707963972080c1b11c9103de22a8bfe80cb0754625406181ea0ad2011ce4b1baa058405a80b90176008c03590db1c9d008e0bd802305fa1b32011ce4b1baa394c0118161016a02e4257817b01a61efc7278e57075a01842d687491496080472f8673000a1d7430791931cb6373403a40619c960eb46ea8023027a02e4257817b17ee2fd42d580610aba14340808e49241a08dc3a2874b21e611b40ce87b106fa0aec7284061895e05ec2d586851cba12c472d860f0ce6397c0c387c709da1b2c471402386061efc72740118056051472d81c11c92004425784b70962398472e856d091100460e08e490222391c21580f7004605ec0088e6100ca018473281af099e034c079819b01de392c7298dd502c21282030c1451cb6018472786030022398403281150222391c215802304e607443758e4a80cb018472781451cb60444723842b0292056c0328e648293018472781451cb6044472380f7016249b472982fd05f205247328e510e96180c127415b8222391c21580f70602395c72881dd0f190196301800f1cad018603282ff1ca2023c21582fb1ca649b40888e4700c2395c0ee9149221e03dc0ec8e4b181a1f040ad82851ba907661d28dd500ca0bec729926d0222391c72b81dd05fe3944047842b01ee308c60640658022398408a81111c8e008c0bd86eb0982392c06981d101de37540b080111cc2070472481451cb60444723842b01ee30340328091089e397472c856d209d0456011817b01aa18d2008c01102220704724811506cd00460a28e5b01ee044472388650e9a1e8c0ec8e4f03be10ac14081db1ca610bc936801122fd076e1428e6308aa37520ecc6631ca6051472d878f1cca180c0ed81111c8e03dc17c8e5103b221920edc1db086d1e3e3318e530222391c0ef842b01ee0bf462d917f035f0704724802b0052023c0488e51035e397239bc60304e5198e93684378222391c0ef81451cb610ac155d26f04e506be26482bb035e1222139c73723ea10da0edc1451cb6044472380f7004605ec06a80d3098212f473086631cb907060c88111069a409a0cbc46f1c9d051625f81111c8e10ac015801d02f6070422385f7028a37541d2878f01de392c04481d104e605645048e4e828b065c729926d0222397c611814520e21c8c4a08e628383044422481c120e21c8c2318dd5032e394c611926d23c9001e429800704c907060888e470382074472583a51baa05160888e4701ee308c0a241c18222391c07b8148832f044472380f70056070417e82fb05f239947278e571ca2076c73185fb1c7a432c231874b1baa308c0cb41db888e17dc68381d9a1ba38f20e0c17b0ddd044e6ab8e4e822310ac07b802b021e3924046811303b2044473282fd06020c0c7298e571ca2393c936838300c6070472d853b1cc236ec72e81db096643aa0e0c113022239941818e4f06023944111842b038249bc23d41c18226044473283031c9e018c0878e491cae0c04728838305fa394c93681d901a2023421580f700561da48ce90f320c24522088c1130382394c17c82fb1ca2393c1558769022217dc71e411185561da408981c11ca6)) (q (ReplayFast.packedGroup 6 0x27bc47886cb13d911be2e88d3f0c220c0c38b414b93d602c44e8814b1336427c87089ec829727ac0a589e3088227bc7b486f2829735cc4f740b18cc627bc0a589eb08de163485480b10c4e276c92c91168e2f133c33846fd89fe318c2b38687823646da237c14b0e2e1bf44f689eb0e0a2624237830d124e24244f580b10c4e1a1a237c7170e0a26241d7814b0e2e27bc37e89ed0e0a26241cd898306920e4c0d290a9145a02c42378f75114911be382898913de0e6c4c1834907221bf44f686e10fea1544237473384ea3bca38bc71702422622394c4411e0904862c281208e2f052c38b87291efe27ac058862713b63e0c3bf89268e5327bc8438721a15227b238bc1f10b0a1712385c6590cf51bee3268cee8ddb1acc6c346879f06276a331cc0513d9065e35a81968297198c274899b09c630144f689ef0d6e052c86189da8cc713a44cd8c0513da15642a689aa8c73105473c446f88de26e231ac64b064e3c4a2feccfb09e9175e2eb8ba50cba2eaa2ebc6550cb22e822cdcba91762194c5d745438afa192423f8405095914de045805f01ae369a263c5a91ff912e62ec82ba8167196405944a18b0e14aa237c6b50daa141482692210a5608ec2fe40f181e2086a236c505177a14ac02b842107b20f541e9854106be01ec67644378692231221ad093145a16bc1d84433a1ca178a218c65d11b110be28387b6864b0c94837442b8c52189c57743f98d560d341a58ca71b150f1e37d884c874b102c90e42f5898e4612178c0571dbe108a15ac0930582326a155c029005a2f843b08422853f1c14677427386e231b2134c4592206465403a424f889e066210bc1c7009e0712100c05500a207220ccc29f0331077e136909683bb0a848ad41db821a3b420ecc217213507461b98271170d07062d184bf0a8506be32391bc800b001463581af0c5618945c641af98d606bc5cc41b98b423ff20d7c5dd18d61fc20cec6450e0241020cbc70110c5061e32382591d8505ee5b3810f0f51058673f90730e32329c8c1415b8ba22c720a4c15304ea0dcc1b541478c561b220a2c5d70e5104fe35c86b70d222d545b289cb027e2dac0a28f271601051635b89cb16ba1adc0a2862b09d22b120a2c6b70d722d947e8896509d2322c1208742827f1adc5b786b916ca09d409f814506e623e436486b70d722d9413a885d0ab215445628b23088214149108d7702aa48520a2c6b716de1ae45b287ad0d6e1ae45b2827523aa04fc0a38b5d10ba1a342208145158a1ab46f3922116460fc42f041478d6e1ae45b2827510ba174469f91d5028a379c12e8295009a17c20a2c6b70d722d942208ac5212e23e42ac8fe4827f1adc35c8b650c4e18b45ae8af1158904562ac86c88227193417041118482322a081c8fd24bd04062638c4281df1b7c1de40bd9c16151205bc349182102ce30d867a8163278c31089ea80f3103c29786a91b15009e32585f280470f9c234898e802f0f9c1208c2c8023193404c400f8daa1cba006c0e101dd002617e8a52800f12744378bdc800b1e5c61c87cb15d5000e00481131caa001c0028e47017a37540068e4b02c2000c06a800f1c9a443438e9105016e051a007c00705ce0a1c729400d800603c4004ce530f7a001e00380091c9e02e40028e470006035405e92491ba9002605c80051c8e000c06a80bd1baa491472680f31c96058469940079cae000c00380f51ca5001e003800d000a391c00180bd1baa03cc72583ad2381001e0028e4703ba000c06a80bd1baa017c3dc8759000a391c0ee8003017a375407980f51c96394c1d69190800b000c07a8e5f017a3754002845d1cc5001605e8dd51ca6499472780070eba001472d853b1cc2397c72980bd1baa000c06a80f31c9605b40ea85af04020eb472b40059ca6499472782e7000a1c7487690f5230249bc23d80170865001605e8dd51ca64994727800301aa02fc0088bf717ea001473085371cbe114c05980771c9a00e4011823118123962002c2e7000612dc00281d501e6392a002c00301aa0aaa001c009000a396c03680790202393c17380bd1baa49b402f817b097e000c73180d306023944047800f229239cc8c985f70cae416472c400f800a003c72d40039cc6000c72e80911cca001472d800900f2040472782e724da17ec166800f9cae07740f086868007399400480051cb601e40808e4f05ce02f46ea926d1cae003c43b84491cc602c4001853b03c23982007c5f70202001472d80791cca395c0048e4f05ce02f46ea926d001e391c29d8e5f1cc20784731845d0005008e1af8e54801301e40808e4f05ce02f46ea926d001202c472b4009800a396c03680bd1baa01e40808e4f002205ec5fb8bf50a7214ec72f8e61097612cc7328e5d1cc60f6c888845d0602394430090f50e3a214c32b80311cb2379c39f9058800b002405c8004801302f46ea807924da040472782e724de05147314005800a01a401184b100123972011c0790202393c173926d0555002605e8dd502f6444493a80790202393c17380bd1baa49b46698e651cc60c042ff8e511c7a1dc487a87a30e3a10cc0048852800b01e40808e4f017a375472380230bee398c22a8e5722861db487a90710e3a341c0028852804701e40808e4f05ce49b40118e6509721cda011ce4700f2040472782e7017a3754936817b1cc6) (q (ReplayFast.packedGroup 6 0x52a1d3c01b074d0fe600d83f88203006c08042ab80360aaa0edc01b03b50fd600d83f489f7006c27d4a7780364782192c01b0649284e00d9110925f006c604406180360182424c01b1091200600d880091c3006c7f946cf80361b3a302c01b0c091c6600d8718879b006c1e640e38036038a445c01b2429221e00d921890fb006c8b7432d80360cb243cc01b225d21c600d918c82c3006c0b042038036080a436c01b1bf9213e00d8e809097006c5ea435380360d4a423c01b1bcd211600d8ed2906b006c89e48318036451a3b0c01b0ec120b600d8f028e7f006c39f48278036329a411c01b24110cc600d83308427006c109472b80361caa3a4c01b0e911bae00d86ea8337006c0cd46cd80361b32069c01b01a5135e00d84d6805f006c017481f803640e240bc66d09c9204e1a4910a8df71bec291480d83220a6c4b747fb864e20723f4ca0f0c4e284a3f0c51d06ad1f7e32680ab05bd19f6853867c8fb724bc36243c78c8e0f1a3ecc5cb08e213fc1f9851f19ae40ec3a386c114ed1f4e37090868b9321144d7456b8d5a26ba1ebcab70ad62b62065c37907750326157858b015645841eb83e104cd031e00d884315120abc153406ba2a2072a034c4030941006e00d806b00d23bca05fc645145501b6382916280cf15ec416405d8e021d2a021c6ad0a81006e036806b00d20174021887d0036354c51688788037307c3ed8d79108e15442a58879180a006a021cd53018e1f4c60f80431026032405f806900ce20d43f088710b92032c0fb801b09d20cec40f8de88b93019c2fb806b0b920a4c12087fb2316350c40645c9860e0cac44388230d01032e43885c900ce204c03580cb1d9a0a4a065c87100ce01b4021883508ce0f9c47040c78fa6204c06580bf00da01a403387d908ce102c06384f70fbe205c6df9233111643643f448178fb2031c033806d08ce102c05f80cb180a13da3efcc05110d031e3ec806d00ce119c20787d309d21b2c0638c1f017e086c00d881300da01ac3f0884f03ee152c41847d98fa6354c77647d38d7236dc3e98eaf0fbd1f4e6db86b9183e01b403386c7104e119c40b84e90036155c3ec840f0fa5209e35c86c7183e45c4425855110da235c413486d9bc6365c41381971097307c02180c7017e01b4035801b1a96086c2ab88319e5a3d042ff8f488fbf307c021806d00ce1f7c418886d08ce103c5ec884a983f0dcc69d48238c4e186c43c481d8156044a40bc54909d2006a409c823102601b40348c1f1b7e163473e8d73102d204e40e88131ace307a409c4e91025252e108894a98d7015c69b4c6386f2427226ac4d52211045e08b80e498b7194c33d4c578dc61b743454c558d161b9c32285c513f1312e87f82da989329643148a1498871c142e244c596b616445bc4481898a120261cc2bf1ce1308e3248dc49823022c0488e6c816f02dc1c881b0981b15046df86a50d5a067a5fbc5810a652fd681c8530970f0fcc24a419fa0aa067a58ec6d30d5e0a9e28a82a6960f098c2878eac85db083c2c281c4854f144c017422384460bb4153478b81f61e2c0394af180ee1f0401a800289931aa47338f190add0b9e264848280030b9c06f80011af5295e5518af307e22c1a515c6b51455294e80a8fa30c6e402a4a0c94120d925262a685491291294603380492475292e125918a9463143429f4a2797522ec430d8b9c94132d342a58b8a93df25c44bd861b12d91ec63d881c280e700d406e816700e51ec669687b093db03d427c459b8bae166a49fc64b127e419465349eb8156193487c49e39de21aa45da49c58a0a14ac91489c52445276e04391e893a300f488a9152938b0f4c82849b98a0a2ef4914813713570f4c29540278b8e0f9c013499b8cf20eba4c4c5a524c124fe49f85ec93073bac5df411982aa04624a0d0511b7d24fe38c825f0be9249e8328cb29213094c12c802e91fb183c22384e90ce5235e2828856918b289c3108a2491671aac30948a5a316285243dc33f136121be355834d196521965c4854b1691218e120918a90bb096c57a485987361fba426c6a10d4e1ab4398482b8d561a9c356823b21fe06543094137825e04dc017417b869a05ea0ecc37903b109a601c82689023037c8f247ff83ce295a3fac6431de91fc62bc91ea8f2f00a43cb47e38daa3ac2291c5dd0a4513962ee84e482431c1409041af8e0606ba09fc5ad027d1ed630787b4801303d4004469ba4a21a6a3e4c32f23d91f060199212897b12f443d47bd899237623dcc57b10b11ece28292208f6307a485f47ad8d4619ac30a86d320fd1ea61178a308f43366c673479f869a3e7a387c6471bbd133e267870e8f2f007480e479581be1c6a3c7c6d311ad1e363258f2e8f030d2c85943dd87a60f74298472180aa423a0c0c1811bd5127e02983d5093e1082331c1e10de21eca0a5c13902620fd2058d0e113da27bc35b86c7016227444f7814b0b22271428690e113da198c39085530a92266c4dc8f790af6278c450861d13b5052e870814b13d91c864f790e10e411de632891168ee3188c385476d8c8e1cba3aec0990eb31934807474d888248a23a5c6b319211d1611781948cc716340a5c9ef0d6e198c452814b0d9627b479480b113a2154c4cd8549137214143a287f5245210e46f3910a8e8b04dc39bc4110a5d198e0a580b113a2) (ReplayFast.packedGroup 6 0x1f44598617223a10ac0a485a5076a09d48ea807d0c2e111481281770e020f9430986a913120e9c27188bf09de218423684830d16191c447841d119e034c17185d90b8e22cc2fb8c5503e20c1414d82b9072606cc16685590aa22aac54e8a75155d0b3636087511a6e0ecc31e8641073e1bc418584b5059a3ad47bd851d08ae231a241c9c70e9901f621583b50b4a052413a91d50ca22a0484a842b076a19a4333827500fa0db40ab84ef01a501f613a91d5108e01f444a43b587ca1694215814904ea23241da88b314a2185a1dac3e50b4a10ac0a488c90ca2120c84a86670a0a1ad413a91d50a7e14f4851860b076a01f4470448393b2155c3a643e587ca120a52fca5f0c5629ba241c5a5145a120a45fc6e70dc21a2a45dc8bf0c5622ea03ec35f00f90f9621583e50292169413a91d5145a2a06540874c94ef1ecc53b4a81938e29f63d984e314ef108446b49c78e26271a1f2ca2d04ea0f9430b88b3085605242d2874d140a271c528d11d04ea185c22286130d5214fc9308155074e0fd44da81390fb90f9651683e490571aa429c861487cb10ac33385a5029209d48ea89d90e9a28140fb89c70d6a14148518a5107ca0ed4267836d02aa29dc44543e58d6a199c13a91d5069220ac4238a772352079c0f58f0f1e5a3cec1f28f3094ef16a481e906b074e2c42528c27523aa10ac33385a502921d348518a05138e294428286b5076a14f2528c5a513b205243a68a05138e14140fb827523aa1a9c355834d0696211c2c486b51d9a26d4298872114a20a4a4dac059162101f6334866704ea0dac0ab80d3074e01f467f45a5885609d422091af136a36c43348a770b4a034c276842a8b4b16942d484ce94ef46bc3348f350d5209d44da844111fe298627680d2936b199c21f8616932b265431589cc9323264431589b4949b268431589e0948729f43158a6093b32dec3158ad0938f2ae43158b388e9b243c31588d4899311a43dc448394d218ac543442b8d7e120c21580050e9a187431389d924a22cf420488d707fe1ecc423861d0c4e1afc83c8bbf023616044e384c9173e2d842e584710c820d5c14d83990d2e29344edcf8d20752766313861d124a21a64898ed5174d1d3621584830d7e1d3400241d986de054c04381d103b247a410480d3087a1bac747474d8c3a189c5bf874d167a422c48985570b122ef408d9069138d1d36313861d16fe1524313861d0e9a244c50289c68e9b3cfc0c5442b8d7e120c315874d0292189c13a8a770856234476a8a8115691d36241862b14ee1d340a48c1e8e9b120c31586bf13b510462c486ad108e104443444838e9a1afc4ec800509062e342c28b9b124a242c5218b3524a210244988b0907fe13245ac8a99172513263d988470b3a13243c74a438aa2401a4ecc48314ee2b5c0a4890b0ab2352a4b5c15506d91fa60aa8bd489072ddc310874d0d7e00143f4890709062d5c2c2896b24a22cc42828931177a1ecc1ff89d90236212c1ab833f14861b5411d802492d725ac4ec44838c4205dc4ee8b91087a10e45168551166210242414b778d7e1d3431687e914ee232c13a89971502345c4b5887b157a274c5074a81a3aa1ad42828bbf0f66052c47087ad0c2529de220827508763cd48d789571d22399c017871701060bf42338059052527762ce8f228fd3054c0a4800506e6021c107818c8e9b1d345bb8d430c422dcc13a89cd1e6a361c3558b250f4e1c4c47d474d8fd2277435f874d000a29dc4858557140a2cd42c48c0294ef1fa453b854921162cd253bc7e92116062c79f8b348e9b1fa453b85490aa6365c59a874d15ad29de3f48d4a923b0abc8b047e9923a18843f48d6717211fa63f4836f123a18b435f8d971aa6276e516842a923b1fa410683710d7e24744ed8004923b08341b8827502a629dc099807f03091fa654086210fd2290c4ec891d120e0e6408d81231d4a2cc248ec6bf000a1884845818b191a2cc200dc13100351fa631687e906e6365c516862d1b2e247454347e9950218b45e58d530d7e1fa42158a631b1a232a540ca810c420dbc6bc8b910d6e10dc54589069503362c3108373172e2a048e68906972f18b46c58373172e365e35f8549194e155c4728d878b12361c79a4b978c5a1afc5cb842b11e2232a5cbc349145a0e4414d8f35235e171c328863d172d362e3108ffb13b22a0421b89070aae07dc5b3871316621624282919f0a59361e0a58bbc9af30dbc7fd4d6791e2241a6abc84706c9354e13a91651e69352e5168b9a9a872b1c3168b769a531afc5c88d291459086628784fa819708640654a318b3a28c269bc3b103e234da69dc6471e7134de8dc85c499eb02ac67a4d3385424662697c3271a5b1c148e74d1d841e0712683c6550cf910ae56d842b15d933ee11d82b899df1db404c4ce786aa0cf48854cd3879a0eea659c50509f5329e56c8ef9158d325618d832901a53246061830301120a4a035c06b039131b61f387dc983f189c4688557159930365f48f7d10392fd614a8bf50521302614a8291009a2fd607680888fd31fa450a43cd86660f3200dc01b17e92f6600d8e0097ab006c60644d58036135258ec01b16390a9e00d82a6833f006c0cf4b0780362c1a4dcc01b13711c8600d87209213006c4844137803604da49fc01b127d249e00d892690df006c437414b8036)))) (q (q (ReplayFast.packedGroup 6 0x2d0c8c588491189213e4908919231622d4424c34917f91d860bb8f1913b9199e59e87131225179e0e8807d00fe0fe433885a90c4a401c2f38551156a2d2c5a183a51ea22bdc2348a9902ee2c7a2f3c921123223447a883a508d2236c0bb8a9911e916a64348b3c83a301f40e8824107f201fc33885e70c42040c03e83f90ce222c20e8c1d107f201f403f86710b52179c31081030cce0e942e386a90162273c4d489e90caa449c4e185b10b1a18ec23489748ccf01f41fc86710bce188403f8103145a245c5c18b41024632222f3c3f900fe0aa41fc807d0ce2401c4ca45a980fa0fe403f86710be20f9c2d48621020622ca2d4c07d0be20f9c1fc807f0ce222cc154c9011656155c47541d180fa0fe433881d10d52174c41c89910ec213c20e8c07d07f219c435985a904ba09540e8878f033e213c36c8e9a83a301f403f83f90ce21afc19e81d10552234455a89b1133916a603e83f90ce217c41f3884f00fa01fc35f88e307f219c4359878f067a261c0e8c6210c5a1f544cc89b1156101fe0a9837300fa1acc03f825d04aa07445ea84391091074603e807f04aa09740a983f90ce21acc0e88a310a6a2f5482c85ed218e1b640cf88950b1a16a4310862d15ba2afc5588c17154516a61548ac1156a2b9460b8aa48553189459e8ebf174d074603e83f90ce20aa432489cd00fa01fc12e82550d660aa42f386d9033e0d241fc86711a2a16342d385a90cce07444ff86bf0b2e282c1cd8b7c85530fe403e81530ce20aa442783e70a6a17b2427c84f0c4218b45648abf11f62ac2427c84f15822b3455a88fb89fe152428f484f8c4a2dfc59e8b610aa6363a154c3f900fa19c40a985350551199e33386210c5a424c57146678cce18945768c6115c9199e8498ba6855301f403f825504ba054c359884f142217b203fc37300fe021c14a82710ccd01fe0a9837300fa0fe433886b3138e1b643248a4d0a6a17c45f088fb00fe290c15449cd93b22732526c07d138e19241fc84f0939b27345668ab515da2b045728c751549290e4238a1187a62f524ffc9870c4218b461b8d9b15c52766310862d15c62b245518add224e2afa4e6c62516fe2cf4586900316c1074636f81d118c6034a4e3c15300fa17bc1fc86710a6926565168ba6930f28b45768625174d19c635985d104ea445c79a8d3f23aa1eb42228c73029226444c386709323097412a802e930f0bf486989b51921249e086910688df371437386df21a6171422f846e91f7083c8f448e58be217d435490ce9193192c49348b18d8e28b445848c78186034427b43e58ba2106c1f248bb8a0a262240bc08706e60a621fcc81700fa190c0b081550a2215041fc82cf08be17d2459ca2d0d8e1a3c35c851f168122c634886b906aa27a20a7c371029e0daa457c46104fe34fa40bc07d0d7e05323a8c505152241448bb474d88361c623a4c5f5080a1d82308c5d5026d14d62e989408a6709540cf442b8cda191c3698fbb155901f603e85350a6610ac27484e30a0a262446b87b30b021ad4236842107a614f42d18611244a19b2308c4e312be47745fa82710e9116be36a881680fb01f429985350b0224944e245358a6a10ac27485328a6b14d42d7862515b61894557842b0a66265c38988cb02a6138c5188aa1157a2a6456a45af80fa14d45c88ad31d7e2cc229ac62b00fa187455889990c5601f430e85330856138c55183f30e2623341b98153041e377408d81888a6710ac2d786110c4a1d342998ac7139a162429a8bbd1dd628da299c6110d7216bc29987511516243a299c74d0c221ae431285af08561d4429986bf0a6a329c36345338a661d442d78a2d0aae22bc1cd84348a671d342d7853313fe16245de811b0732261a3a8d08b0e9b184431285af08561afc3a89241013a1d3440fc8fb0a9223923a8d0070c211d361b9874c8c2316bc03e8b730c221d442ab908b120d1d462d7807d145a2e42308c5af00fa34a22d7c07d0c3a1d442d7881f1162184421585358d6a14d2458cb83122e155c5a08a0513d114d628286d519de162436f8bbd12620ae409883ff10961c8404c8c5d047614d240fc5af0ea2184430e807d103e141435a83490daa16241c88931057208ec44ec3ff1095207e0818a2c8b5f1d4430e807d0b5e28e45c18a2d020614142c4852d02360e644e745af8ea21874299807d0b5e245c8e68a8e8b5f187403e881f145a155c458839b076216bc849481f8c3a14cc03e88f111811d4621583730c221d3604392470ccf021c1b991e90dd639da308c07d0c3a18ac5648ae30c2223c4466461180fa18743158ac90c221b541a48a2d0a922ac435a922324520f7c828461180fa18ac30e8ac9142218ac30e807d0a66299451685491562488c2c68d908b4b15e43744535836e0b7a299ca1d0855068e102857f0346330a263c50d098d13be02981ca896b1ad436985070d5d120e15c802e87cb1ad440f88e0876b136453043a7855e0b6a185c587061614b42958403026d0c2e2c38509103e04dc20b8532859b1aa429a86108573487c296407d885609d48ea807d06de0cd41488cff0096355a03ec5a500fa0ae45168a4c8573169403e8149057245744ca42b980fa1694215814904ea475415c8a7d13210ae62a8854d113901f62d2842b029209d48ea83e500fa22ec2ab8551148629f452f407d84ea) (q (ReplayFast.packedGroup 6 0x2ef420d84070262211c38c8a25096a1b646f8807a8feb1fd427887f5122201f406588cf15ba387c4684af3a1522b7227ac0f509e92b9687f916524612b7e282815322692ad60a985348313054c0c44a21840a0eea482d0a90b2d0da607682e082a305441b4455b8ab62882475c1eb01a515262a4890491a3234447585511569169638085a495bb23bc55c855111a92b5e255865a844718048b4822295a323dc23888dc8cb708c432d43318c8e0cc2566c0f509e52b2659683f3160527ae2c589ea955701ac5558edc9583014c15d4abf855a21124ddcfdb13763f4a55ec27f06c9289e4c484d691cb103c47243d7944e0f5a559ce1517392a2e5458b14954b2a945ca4ab1966e152c5bc4aaf92be12ac2ed48b58b7642a445a4aad8cb22d4a555c05301591eae2c0885705721eaa550cae7154e11c45614901992a0a4a44bc91b123e19544914625944e2a84312889688972aac225890095573fac70d84531fdd112e22c844b1c392a9652382a112d92a8e78384ac815b01ac05680c10361290e5a28a43145119ce5518e311c69146e30d867c890b1b4c6a3433b8a4a146c28f40e78186031433940a185fa0cea016c021005a2c74242409d813a02840734aa39696388c5a34aa18c4a18ac5984a9d8e021bd437b86510b1a22fc2e24a4d969219545a64a27944e2cdc1f683f11615289e1f783f115f118863108a269217186c48f48bd917a29322d2c6d30b4922f6316862b12151e6e45e879a920338842278ff48c4324043108627172124162a8890495232824491486590ca247a545c3f316910ee637083b9038d2a1e1f988ec95030f7c2a04a7d81be093a53ac8d707a629da537c66b13ee3fa252bc037033113d626084f48f3737ec3cd8ddb14ad08667178219005d223e447895b0a9e226a532c1e72351293648f8629121927de52689f694c3015c2114a53893221aa528ca5f14a6113c52849ed897e27b2526cc371499297e71c8e0d0c6e391252bc79b1c25294681190190c6e3ea2515c649145529367198aec94870a844ad4a319fba3dcc2ff8fe88d27147c34985e093ef27dc5744a2d8da615fc3764a258e32211c6764a19974e40cc4b94a1191ae36bc0bb46b78d721adc45948498c8e2122502c6b715652126195827510920b824ffc3e70929279603e90a886630cc45fc80d293bb1c6490149d9927e05321d3c02d0656242432383a6939f026451148d191d6234245cd0a91171273626f814c938f1e5c0d4912c938704e40988718937737ac2278e1690e3034443845358ba214d24dbc6d519dd249e36a8d468df7162c37d45278a4e249a402c57f10091ffe07987fe8f2f00ac3cb47e38db61f8a3eac5d30fa90b7e0468c1082831b64170814105bd18162c38604868b018c1a249b187da123a127c039049d26a601b81bc856b0c1c15a42ab803e0aaa4cec0e124e507fe07081fe841703cc1054947928e3bf24bec7df12fa263a4a4c7012181251e4a389490aa625524ccc6490bdd26563238196930f404c810844f1c850aee17082df06360aea4bac4ab1233015c21248ef8a9a15644774291856e0a42475c54d0ab223aa2a2c6d30a1a13ea17ac07b20f60bd42a2491180fa1b22137c07d0d89045e37386d90d5e2d3c08b423f84de08fa0d1c0c1034524065cd861d174d08fe157823e91f711a45d648f582362fda478c40f1bdd236e220888a919b06940174187814a061a0d6c1ad119a15cc356922e919b06b42ba487d98960a4a0d5c02b003a21f441882ad0356034a40fcecb0ae5040e081861d103d231678c8daf08cd230659c8551121d22d65a08551122d22ce5a08549170522c67d289b6903f490440f48a7a2ae072a451c6430d662862334c58d1d89198e25d86628c2f19a430b489787da295a264c58d099122563268a2a90d31744866484f8d6a32ca424cd1f052520e68ac897887eb0fd430947d5880a431a3a8c05100aa072a3a4cf9d23923e3a338c41b080e211c67688390e3116a6324874887cb00ac288883883a30554167407f880e0f9203ec07d00fe1b040e843f9881e1d420e8c1d107f201f433885a90c42452a2d4c99d0c4a27920e8c1d10c5a188403f83f900fa19c43608ae30b52106c20388471096175483986d919d916a603e85a90d6e1b1c2ab88d7159116a62d488cc8bcf06446b141d180fe01f40e8840f145e37dc47241d18bce0fe403f807d03a2189457687d5082a2b945528a9911e22b043b08acc8fab0fe4576807f11e2235c56641d18bce07441fc8adf0ab20fe40e889948bcf07442f3475190ae2394284850b1321179e03f807d0bce1b062c488a08bcf01fc1fc807d0b52244c31288d08b5327143a886e7046507461fc867100f901fe03f807d07f219c40e885a90c4226da03fc07d07f219c403f81d10b5218844518ed513d116a61fc81d113760fe403f81d1114e154403e83f90ce201fc80385a883a301f41fc86710bce188431681d10faa2124360855115622d0459d8e3109ba2bcc3b08b1b08e21fcc821829b0c761a4c81d819107060e5451248498faa179c310807d07f219c45028a2d16811f5603e83f90ce2179c310862d03a201fc35f89170faa2444898858d1092225c325923302c2055483648498caa44c42c6812121ae2302333c64b19c1179e03e85e704820fe403f86710cce401c42785511696) (ReplayFast.packedGroup 6 0x65e32386d5032e13a42718b3f15c22c3c1f6848f08d22e840bb8232963f0ab416e4273963e05320bdc273171a25c4370817b149e2cec4f3833f041a0d5c08d81c50322358c5d04b8d96762dde19391a084e709cc59dc9e7167605ec1cc8a4e9677046c9218ea5167d2bb69218bbf167d2bae3358f989583381431e417b97d63e1415782bd143a05ec1a48b670daa0eac1b783650b3619ac6b68fcf0e9e0c9c36f83bb1f720ba40da8e111d1a24bc13f80db1fd23f5470c831323de195a555d0ef0a462e3a4f4d0d30cd51cae0d08b66862f0c5c4ef419b93ca27a435c826e831b08341bc833306420cd40cd84c116be419c27b80870e5607b40c64325864a2a5610880d28097012c7b54a91a3a6248a448c89115da43848548aea9333096c04c48efa06a1b12448d0e100fa2baa24cc6d3093205da3e3cc3115c107d60fa8caa8f772fcc163479b8ba22664056425f8d8a42a412f4751a0ba37e22d7caef14ce0e6c50a425f8d722b8a12bc25f04ae00ba2a2c5491521142e5708aef0cba2b9a0fbcac703ee298a1a3c1cb038e04248fe405580fa0152117c059158108062c487c7047a1f742858aaa80ab14144488d208097012c2748b7e80971b2c1178b7f0b0a1c041a386d50e962ddc01080590096015402887510402083c0c882350f7644dc18085bd0d161b8c5fb84e3100a1c042c286d50e9619dc3cd85db0bee2e3459d85af00fa23bc8178e9f1c7e40b47ff808b00be035c2a245af8e02161436a874b173a2d3454a85ae971b2e344f283d71e9e2e4c22e8e271c361bc47154b93a0263fc43789014971b27945618ab7154e3aac573479b8c261e6c59d89e515862adc56c894d154e46d45734b3b95de2b7459d4b7f81320d1a5bbc22f04c125f666b8c8b07ce09044be4b738caa438c37c856110b11f2668c824121321f2432891be96c306a42428b598d420e5a5abc6a32465146e329851a969f19247034a359dc631ba2ccc24b146904d609a820f0b312d0e44d82a1116d275628284a12156161c15c80690812211c4ea8da907ca2cf613a836c93ab275428284a107ce42ac5bc8069170a2cf44b3890916861f7c5c4829b231e19545c54b3d84962cf25a1c32b1212207259ecc2d17092aee2ce857918851c6e01a871a8933126455d4b3b95722cec6c78ac496772b6c1138aa883c7072c0f181c882b70e940ad4291868e0a4259ac32704b6207258ccb1911350f0e37083c291333f347cb8ebd11323c7a598c27b05b92c7e20789c30bd92c6e58d864b05752c76832802f04be16a258dc64b0baa095c2f94b11853618f209bd229087204da0f1c1e301e12c3648482d8956b0a6c8ad4119869a0462547cba517622db458a8a9917551f5e5d18a4e8c2316044dc40cb98ca032a119d12916c501e632187d700f208cc3084671975e3d3446c8ba880ff1b4c835807f0ce11e7e55a89c4899b174488b82750c2a13343cf8a8f07991e7e13a85d10d66445c3d6879f0c2a470c4c883d301de17b23a6c74d13852bde2f685ef00b2067a3b7c58b0edd22d62bf81a9072e22d46374af385364662011ccd7004618ea55ac5050f0226e244ec6ad06960ae444e4aa3954613c2547c15706d520a68bc899e83cf0d3441440bd82ae079c05e4737913a10fe09c8736862f27c430d89e6829f021c13a8cff029e0cd419083cd087e0c5c76040e7962e0fcc5a640a181ce028250cc6e1077d0e9e1d3802e8a231afc6eb82631161076e02a82608267054c0c5812d026600bc0ed84390a81077e1a581de8233144408c49c78a1e00ba4dac1531c16098a012c2af0049227644e80e2851f0b6c87f828e8fdf02ac2c58be90fde071a492c1a5072d006e129825900362422482d1e30f8115262a4914e91fb128c25287e3113d0f061e683c08fdf042488343859dbe441c87c4061870a0182343c3990d0e1fba470ce7b0c063a62468c24b058d22d62348ec891230f9c3ed486f84f6184a3d2c95f23b91ade13a85da8ce70de41938c9e8cc709d444845098606198a11fc5d9047d01a628480688cc7133447e454585ee198a11fc34f047d149e1a5886e89df0f9c46b441f8b021e9214ac57f138d089e1f983ef157102b60ad8f8302b602b42e886b31b8a434c36c8c73119d01fe35986d30a0e41ac3c0807e815b056c58085d1015a0a548698275222e1854113846101420a4a14ac15b160202b413a90d3222e4754113841f014226d2076cb01238609d488b829501da0282232c46510f9056e27788e502b61ada25ac4070836211c3cb8719096913be277858912621414203867120b601ea277c15b00fa2344364446f814a3d5a0adc15b11ae2efc3d9876121a204c4203807b1449056e488807d116a24940ad41c1826613ba0adc0ad0a4e01f4488815b0a8a2bca0adc46f15e6054c0e08c2b0b1a366c0ad86c48a8b2ad491845278d7e13d6274814c88df19cc2a689f682b71ae408bca19151d02b627a89050ba2434c0ad8dc5246211bc04c86e70dbe1b6420085d10d6609cc47088470a4e045c76e8545015911be580821508dd241627a88e51209270e35489c30a5d24161b78b5f0d6f244435b826e8feb197463d44f592221fd435f814d09ea01f4468858912622ef420d8131119e1c6436c85ee91a31afc48244f589ea0482338c5050ce1233e20d840714491fd63fa85891262))) (q (ReplayFast.packedGroup 6 0x14144dc82b9138a00a41a5822d099e0fd208ac8fb21c228fc08a88ad028e282c1858587069627140a9827706d9051e51b90e1147e051c5064115946e438451f8a0d0c56045247dc8fb147e1b2c27848fb941a286c51b83ef0c561f6a470c8e11d45113e6d5844f1b3122ae06b8c1315e122a644d89290246256a438c07d24b5219603e817a90ab22ec4004543a1c2150c45547ff8c6e02c22f6c5f50bda174c4c844f5980a13d2367cad1123515f676b85ee8adb16042e24483816219744fa40a9926e25fc1cd89428147028c054870101310ac61588bea815319142be86d303521b3c374406980d2120a051c0a90c8a15f436980a30dd206b443286a10721028e5f580a90afa1b743ff81ad01460ab416a80d281532154322857d0da615b436780a90dd11b3e350839281530cac367847f0c8a242417091f101520abc01746cf88fe00a400e86ce90cb0ab426a48559d9615f4792856f0d3e144c3ff80a9074d1ffe2be81ad0c8a1b4c5228b1f09a91fa60d486552332432414d84690ad715ac1cb40238caa008a3ebc5a710350d1e68f83468ccf1acc33347d180fa335a2adc9e513e5150e4f288a888d7162c05585430fbd0c5e2358316878f0f1c3eb87d112aa1b2c595855b210e3e0c59786df164a341c594455b8fae1b2c5958375078e2c9c59786590ab50f1e59787d70fd229b41e3839b14461b2c1a487e516560e445938ab516511fa684487d6878f26cc3eb83c706ea0ebc37a83070d221aec1aa8b270482470a1e3c7d70fa2255432883c713362caa3e8c7d70fa2422453647d196521f443ebcb2d13ca2cba3e8c6cb0fa20a841d582bd16560c343408b2d06ea26cc8c588d122b6090459280ed164d1a06186807d0d011f4615e89ce8f5700a43f4411d81860bf408e477d8b7a33ca30ec3ab001117f63e2899d0ef905ce0708854827701f43194075807201d2024c107009205cc09d45c18b82498c48645c18c3a242a251c9f919e63c1202ec5c10b8616f446b8505094621c429e85fd00ba1eaa3dbc07d0c610aa615488648edf0f4c42346758cea1cb23a2cc51189e1ba2011c5cb00451c3630d8b52899b0dbc26645a98d661dba2b3c07d246d156e3358fe88a8720340e4452984b602b2041cea70299016e041805a80c3018427cc81d0e8a32aa053c0a7083212b2269c7d5132216a2205c39b16e505760ae855a80d701ac67a8be90212096c2d4412d8b161c344e6406b80d6102c055858b0c96096c8328b1d057604b477f440b880a174c901406b8156162c32586b30816134c0158021080a150c4c7905f07c21b54691806a89a7102c32586b309a6428c82f440b89f22cd4599840b0faa14a2205c0f3081514a658e8b351666122459a87ff127513e62c589cd16ae1c32205c98f081613e2206c29b11f5065e08d8c6d0bc905ee5c68a4f032e05ec5468529174a25c41868027171e279c4a988d107fb0a6c87d41978a52009c5c78b8d149e065c2b38ba10b960f9c66b85e5000a090420683fd123a1f7a2b3cba1161e065c1f389e7171a1edc527419793ce2e345278567161e065c5d087b7892a123c04984710f6e2d8c59f8805023637723bbc469091d159e4f385670eee2cfa2b3cf0d131d065e0138b8f21e21f42013c1970a52245458787d7171a293c04c85670536192c5d086b302f6009c5b18707124d009e2389129004e190248ac529171a293c0cb817b0e0e43ba3ebcb8d149e065c4cc4567971a2fac5274529971a293c0cb809917422ea45c08567161e1f5c59f8915171e053449f87970a5124560cb8ba10ace2c3c3eb8b3f171a293c04c8d19122a0a6c3a3846908e217245b14915848234ea3ebcba10ace2c3c0cb8b8d149e02643238273171e1edc3a3829b17422c3c3db8b8d149e2ea43eb8b6303520e523ebc19717022e345278fe114b51ede5c68a4f08d211c46408b628acf159c3708b8d149e065c04c89cd171e1f5c59f89e70656061c655881d019209043db47d793ce1dde0cb8b81171a293c8d288131229159e5c68a4f032e02643238ba1175226dc59f85670d660cac5c78777161e32ac14d8df5231d1dde04c832b0c8e346412082db0d1645ec8504567832e2e045c68a4f0eba249c587852998ea2d8a0cbc9e7171a293c0cb8ba906920e4414d839303221ddc5b185290ace1bc440987d715822e823ebc11b15d914a634b84ff06ae14a459f4777971a1f5a0cbc17b151a16145c68a4f15562d8c0d48197174a309c4b883b103e2353c10b811b018e0d5c348858d0dee2ea20cbcaab16c616145c68a4f0daa05ec546819700ba25c45c7824b076207c43bb8d4e95572aac5878be1171e2f545d2819712a60d5434a85e507de13a45704bd595562f545874be18b0a2e3452786d500ba2e945eacba117522f2e23890e2955705ec5468aab174a309c4b88ba787620ebc0f8830717d237dc40e4aab971a293c0cb870115552e7e2c28b3b96760ec25cdc3ad0cfd2e5e8c58241075e2804183829b23d92e4e7758d0117d12e365d489e7231605ec546839b140209045c9830705360afc4b882d90fbe024c16d8b0f0c962e3c5c68b87167d2e4e0bd91d715192e360bd8a8d073616246f98b3b83e21a1a312d1d7060e218c40e42338d1e43120cbc23302f62a340cb8a4f07362ea2119c4f509d22b8421586b51b0a138c20e86251ae1) (q (ReplayFast.packedGroup 6 0x52c11c834b069a176c42488d713da0a4a1a6c2d300ba0ae467682ab0bb22502111ce0d1c12297c111434b85a635da155c05d05720b4c35a82aa85730b4c0a585050571052e02e85050a8214fc1e984cb20a2428c0a58cec85a708e402e85050d6a0554878805705a612ac210802f04761f7a169c6d300f60f547d742b98db614aa061c0c3000908e6478864b105e01745ab8ced0ba6141463e83e5144902f685887d306ea017435a8913095633b45de8505057204c401782391aad017605e805d069604e407141b3800a0e82061c64706560da443e40bd8fba01762c480bd06960d3402e802f07fe100c1e992291a3e1a9c46785050a8211b41b1829705a6302202ec05d069214140618989142233da061c0bd06960d3401780c303660ffc27840c386960d243878647069a06cc484832b07fe030a0d9c50500d3161c03440f18656030e3d482dc80bb017405ec5050b120ae202ec6a70d6a02f40618581113a017437440cd800a29ba061c0bd01860334323834b0dce26e4353889521f9033635380bd0e5d030e193880b017b141405e88d70b7e1dbc29e40bd908e1a9c37086df0d6a02f440a870306f60eac1a589b9122a0d2429a821101863e4c066836b21fe0b740da8733000a2262066c36310c1030e48a86b50dc21b7c35380bd102a28841a583490a0a06ec0d982dd0e6203440618f05105a11ca061c505135502f6370834b1372245436f8349123a02f40dd80c3019a055c4268b3106d502f6370834b1372245436f83490a0a0f7447f80bd036a030e10d80f1018623ea48ec6e1069626e436f83490a0a247248ac34d06962454017491d857606ec0da83dd11fd24561a586e10a6a0d3435391ab0806233c23646838d0613c247fc9a711fe44e21b4cd1f06d20222489c7d31261242e8c58542920f055459e48bd917a198a47dc84d05b9235603e8e850d92150c2ab831e916f3fdc8c591a3116d009601280988433104c20088470d6611042e889570431233622089569197469c4e38540917f30fc62086e89173462c3cf4113883a108c0298112915b150c1cc879e80c7018c907488f85b243fc14948378b1216d40f881cb0fba024c4ff40678a0e019c24f85748617170418b8123061621c22e0c5c11226241c419c62702f51f960918ddc8f8f462c03f414f86e2053a2b5c1a90ad51eae0bd8cbb09472c2c5ad8b9515322e72250c8d70f56141425084f10f56141425180f5117e14aa251c4a30f57238c817415184120542006c1d5097600323cfd0e10efb22dc03e88b9116d1d3e03e88ee8e6f0ebc8c58307048246ec16d46818b221be2331d0e111a6279446a45eb93c602b22f4cb57145505ce0e98172803b00743d545e795ea27a2053c58b014d14ce1b9866280eb116403a450f81e61df20adc79b02b5077e1b981de886f0dc421b423f84a608fa20cc55b13e10e8622489ba8557143c540425fa4822ac212ec93111c50886224888e81db048c7d640278dc21b5c3cf401983ee009c00c90e101da106420a84050692079c12a82aa83cf23341c940ed81da2bbc553834915ce1b547cd83931586064454c903b159605ea076c0ad04aa02b42f485eb06921b54065c6b315ed009e0fb80ed00320d2436a86b30196009c2f840cba1c200641a485d10baa053406580ad15de2b9c0bd8aa715323e6c56140ed83ee43840a681f701da192485c85f50197174433589f70ba6438400c834904b6097406582211f7209ec0f3802e844309f44b5802e819722447c8836f0196299c186894c81db431c0fb402784ba14ca00cd0e100321a0401340cb80fa097a013c737142a260c2c28a15067e2bbc55b8357004e046c414864b041e07144a685e715cd009e19f889106ae462c41482411b8a05ec3e389590196299a00cc73711221a045738aef142a0cfc567801921562a9c89383571586046c3698797119e019a00cc89115ce0cfc5778833106e2adc8c583571052047c091824100820dcc0a98019099a3e0c07640198caa009c33586bb0b9a456c7018eef0d3208841d0850100311a0603e87370d02133412f468191221d3c4f28a690d02253a3a7c25b00d602b239bc6cb029910d66ee83e721be0d6a0fbc1f70d9610d20fbc1f714c61cdc8448ad8886b1cdc56c41f78e9e07dc56d889106920e4414d8ad513ca456c3f28ad883ef283c56d839b132e0cfc56383ab06ae0ec421a811b03e207dc56c83750312232a3f2c7e515a51d3e39b8c0515b11cde4f28ada8e270dbc3a7462d8c8609ca315c401197d16ce08d827786e209da29ac5050e6d0c7e4eb89e50b65051e18f8b1e822b0c9c5b3836f01de0eec0da8e1080ff051c03e811513020c2c08d83c70e2622b40c5807e8617046c7524277841a062208ace85130101fe03f8535022a28fc5059037130104563658a3d0c56045413b89331f060c2c51c4277a11227f4315827714722ab452042779302045403f8277078d18ae03f83c7022a28343118a39130209de6da8cbf07ce377409182768a6b045450682410c5628f429a862d0c4628fc51c8db51b8918ae120807f022a2c0451c86cb147e282c8034535848228f41858a39022a1e6c6e28db5147d0c2e62d8a3a84ef0ddc456407fa1c228fc488807f028f438451f407f941a15644568115215602b412081530a6a01fc36d8ced2226260203fc07f2446) (ReplayFast.packedGroup 6 0x292c3cf41e39236078c48682310446226c58c830d1bca148c3be423183c6243433b891b00221b3c44b90c88447150c111811b04621e7c8c58241181908c60f1890d1236193428d817b047e088c08d85cb0cee25f460688bd04b210ec8b042238022150c32688ad06b60d5c120833d0726162c0558c0d034a006c1c241e383c601ac0f1891b00221b3c65780f083c7246c008889b061a078c3cf8b431bca088c367915b0c7e1de40bd41e391360c342a181e311ba088c1fe82c68447192448d82411b8a0e940bd86630ca6188c5a941e39136246c00888f708e232bc0bd81e30482434c0fac3e7091d078e2a183fd206106ce485879e832f004447b854312062a443e640118022248a071c11b08d5028e86484c90de50046071877d13a6038c3be8197121a028c2a183ab0e0e246c44b80d50b9600445888b60832f028c071877d0756065c3838a2d0131065e07189d30ef905061a48bfd01e33e0c0bd40a381c61df4078916d01c61df405180f1022b1e5c4ec40f181c61df41d580f11136028c36985430afe06a43cb80d5103e25244ca859f16b244b4156821281e3038c3be80a3121a150c12588dd0756246c06a8d190af210bc47640e38736150c2bf8b3a81ab2374486891b01aa23b41f98d191bba090458c811b091e2e1c36780930afe131c0f181cb100a47ec44740d5921a246c2e5801b1632065c1ad409181262e1a047c08b0a3e140c28090e68117022c04789e51109023e045808f0d1a09ba047c091011e1902066c35d2159023612d81148117438404687eb019a038c410808b011e0b2444484f510e60b2c3fe408d819a4384046808b011e03c436a80d50352223444181411cd62fec16f866d11121ef432a8e6e828303c406a80cd014a027c063859f0b42034c1568bea81ab438406a885a81e34384078880e81ab43840a040cda1c2035442d80cd0fd6050604680910e76006c42840d5a1c20352078d0e101e1033687087fd019a0af404c4137893a2f7207cc01b078d038e36180e281e321043fe40e3a112223407180f1211229cc42d40f1a112219a071d08901ab1ff45d180cd9082203a061c56700fa1b2406185570a8636dc84588b102a6422c81f85108187159c18f40bd8d6a238c6b240af846a0a4200cc019133d01761e99076807f02ac551402da3ee0b82015c02f106a48d200dc0c30036094c29a401b826e030c11c80bd00ba141435a802b003600b432d8ad707be14bc1b780cd0e061db2016c6d706de1fb42738104803700ac061823900ba141435a802d00362b5c3f1849f00f5006e07180c3017a08e4015828700361b5436c86d70da6050403e800502f61a2c27c81b280371ad42c4805d017a08e4061802b003634344c78ced0a0a14bc46b84f10c8e00fc03e817b057206ca01fc6b50b12017411c80c301c600b400d8d0d131e235c278876d0d0619dc67685c707be1414297827d050e0a2c12082bd05560354257803f05a206dc11181f500be3c5c07c844b14a217f40578fbf049e3f0a01fc0c3026e038c14580bd0472017414386b50b1200b400d8d0d07be0aac07c80d50982263c46b84f10eda1a0c323867719da171c13e8241057a03c4250837d007d03e606e80f881ab1ad42c4805d017a08e4061813701c600b400d8d0d050e0a2c1ef82ab131e235c278876d0d06191c33b8ced0b8e09f412082bd09e6035404f80f109420df46408751007f00fc0fac5e303ed00fe22589871a220bdc37884bb0f121e4490591730f261e0c332873911c23efc01f8094805b00ac061823900ba141435a802d24222b5a016c0e30b1204dc061805d0a0a1ad446b852f1c4a2ccc0dd801b050e08c468683e303ea00b2118c98f0859038e06182390a0a162481586b500ba09fc118802b15ae038a15cd1c7174606dc07841b38946187c5538aef15862a6457340cd83660332155cf471bfe3cf47a18a7d1e6509fe55e8104828335ac14587748057030c12c805d120e00ac02e884e8057030c09b85050db640ac0a082ab005609fc082827d018604dc0a091d5055509fe13f888a8557141415590a30da61a8c0628c3d020a18541b082f485571b6c35185050a62428c0628f53193204120a0c443088a428a09bc05d2452488c26581370282110c85192290a0a1ad430687a68283488c91484cb0d6a271422386db07bd04de75281df026d030e84580c321e20ffc282843f1d4a04c4017826d0a0a030c87881410a7a498421e84611201050602e836d02ae050418d86cc8283141406180bd0472102475290f107fe050421f8131005e1ad48f9807b0476046c2c683e7161a47b466d809f0cd60c1442a82ab00fa18840bd8d73151d0aae46a87aa829723340174141818605043518f348283030c28286b50f0214d2061c0c302822efc0a58587109213c20a5c505028214b2061c0c30a0a05044fd40c38282141429782ab0c8e050411c80bd00ba257c15c86d5029608bc06142b98d6a2abc67642ab82822efc278414b8a0a1b6436d87750a6201341b441418472017428286b502821b64326864719da052c11b82ab0bb612ac46b84f0855709d40a5c2390282193409c86e708da2fd20a0c23900ba141435a82d30296007c010804f0576050482685db069618341b6414b8472017428286b5057233b4155814b046e1ada0a5c2ab00ba0ae467682d306d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc391875f03fa0354056800d0e3e45cc0eb910321aa1d8c38e87870e6a00ec3b5919300be06541d784a700ca04a416182ef24e2462c2c983a882532344163824302510196247806505e605dc1408f8682ef3ba41b08f6e825304a400a811f07f504a604581770251065604580d900760b14184810d06aa019408f8341091e05de1f48708815b075403987230ebe440c39a803b0ed607c40568307058a0b046bf82bd1ebe1f0c3a4410d825204ac07e8354815b035401d81d50ed61cd41d783ab057a002405640f186be1e3a056c08b00e61c7c8b981d709161c8c3af910303aa036438e805f01e20bcc0318065096e3f040568fc481e301cc391875f22061c7488282d71eda0d84773400d81160754039803b0ed6464c02f84bb001a043429b40d583aa1cd401d876b01e20352086c2f7075d03c615e80730e461d7c881830907563edc1d7800905ee3f9a06ac08b03aa036403987230ebe1c7c8b981d70916440c38e803b00be48ac03284bb096e3f647ef8fe7015b0f6c17340918b820aa4081825f0c3605ea014cb4f0159005e26088ea8023004448f802911ba246c49188970cfe005c234848f09222eb4864863b07ce0b0448685c72406226a00bc0110052248c44b801701221ee42c686f301aa41ac00d84b51631024601488dd002e1b3c24783e721e1004601488dd02ee240c48d8091121a172c491801111ee1b3c5488641208e0a6c3478a5b218a06441c183950ef90046048890d002e004446185430af6141c0d787671135024631680168053005c48d80111186248c01487031b5a0244486863902f6173432e85e9168618f2048c543002e004446180291b5a1e7c19f86450e06161c48d85cb209642d41ac889b04820cbc40e4029923e225c33d8029002e102445e4029912e05dc00b891b0022230c20a806b138602645da8b4316fe21a41b78aea802f00a4476891b0022230c00b8091123e03c446e86cf0da615fc451890d16323462078c58b0122247c2a18177002e026400888c3005211a403d88a3163222da048c017123605dc04c8b430f3e150c014846911da25bc0c8915b02f602442c58c6f11ee158407881f1038a44b437e8107021a098c47140f18a8605dc48d801701321e7c5a1890312de00a423481910122162c63788f70ac216d2048c54302ee246c00b80990f3e2d0c4b78191005211a45f286ce802f0044461802908d2005c03586cf0afe18d414d80f0802f00a4234891b0022230c4868017123e02442c580ab04ce1fbc1028195053618dc6559197063a21144694195802e246c48685cb112e18f2048c017123e243415e8011005211a4476891b0a86237436783f30afe0244078c0f10b921df2078c02908d228d42a140918b9611a414d86370ad61e7c15185e5092a0934401867e802f243400888c3065e00a423488ed12361f2446e858b0156207400b82668053068c078891f01220a6c476891b032e0044461832f0c8e1c0c0bb8903145a01ac47b88dd2006234c276893f00521a2c26c81ab032903c6048829b0346246c3a3915b01e22432048c0111186068c47681b3048206e448683270e820b6404888dc837300444618635034506ce0d181b3002218d446141b38022230c0d1890d064e246c4768d19195623720d1c1771236068c04c8b428347246c0d181b31632190431f85c71ed6225a0d9c543046222e20d1c177013209040d941978e8e24320bbc1970022230c3828585042a05dc0dc8a2d0f2e226c0d181e30a0e1fc400883c11185078e2a1891b225a06440d48d630f3d06e647b81b911da065c00888c311ba246c090858d182d06e60cb86cf11ba07d446b417782ee13bc0bb80111186246c2a181e30a0e1fc40dc8223032206a43cf8d6311360cb469642239032078e00888c3042a16140cb88dd0d9e078c0e380930925078e0bb8011118608540c881970d9e23dc00888c30e0a15a42c6856c82ef078c08d890d032e237447683f30446065c0f18edf10d605da111ce3b11ed078e48d8011118608542c2819711ba07140c881e3003623b41118eab11ed088e00888c3042a2aea0f1c0111186161410a81c5032225e4049891b121a065c46e85431136358c3be8d4f0d9e124c41c87dd150d065e0cb80111186150c3fd889b03c62434291822283c700444618197042a1c1435985a90c921a8c47e85f2832f0044461824f032e046c0f180ab12f1078e0f1890d1236090461683e711ba346446b88ec849f09042a1835b03c6226c48680111186150c08d89790446148c91341e38482150c45c81e3046300447c288c283c71acc12080111186150c325918b0efa1b5444f419784820d6c2a140d5a06a150a008c5430756004448d81e3123e08c4323824f04b2240c06a80ab12462a4431290050efa05ec0a38b670692065c0d08241108a212212cc1e3123e096427188dc84b3246c127890d0462004447b8471003623b4129c3f3091d093e118824f00d62372127c01111ee078c48f84f5120608c4323891b08e209cc4768a91125908c61188011049e237448d889b03c6247c47b8543013213d44868b190b9646d41ad85e5083e23b2118c011049e1b3c48d81e3123e150c3cf8b430462462c41e890d04822c040bd424f9236226c0f1891f0a861914127890d0d6645ac3cf833f18be0e6c491424f8a4608c644d85430447) (q (ReplayFast.packedGroup 6 0x245c03c8ae2816b010c00d807d0d9209bc35c90a9021e154c09380b512e6030c5c8412783ee030c4a7410f96f6030c4b440b58a0a110413180b502ae0ed2021c07d0d9209bc35c90a90d7e165c2a488b302a6477c220826312ae3a3c021869f0d4a143416691a914ca2c1c0408bd108ce137c4ba410d86921b5435a8505177e1ecc09884fa81ff26f412d824109ea462c04c8a288117022c1a240fd8116446a07ac08b0e7903c6045875681b3022c38840d5811642ea005c00b1ac902ee58989510542287a05ccd5f030a004205ac2790c2d02b610687b080b7029402d407380362c82032c25b02b5018e03190e116e1018e4e5807d00c604fc362406380c62d740328ac516aa3b643608b2280c7018c2b3896480c701f40328ac500c62d740398ea70b762d92039c0630a522d72031c6bf00e629ec031801b164501ce6678241064e47146db8b6480cb43845b8891100ca23e42ac855516e230145aa406580ca0ddc5b840658a9a154c5918b5503be1842031cb7100c62bfc1f987d116d5018e03e80631db22d52031c4e321c22dc45b78627139648dc667896504821f6c74283f30236303457f404f809e0b0c1628d0e809f33341608cd08027326c15a82c31ea9002e0428c3e800f12cc25782bd0026018c0398007001603d417e80091fbe284c41d81e914323cdc78e88091d76486c0e3400b857a0dbc0044007801612cc15e80071fbe36cc7e280651d3a013c7638ff91afe3d140bc81e500763eac15f8f63244e06fc0da84a90eaa1ba41db9138809f0af40328e9d22b2013c0db8bdd015a3d8c15f8fab06020ce482240ad82ea041c6e98c1a80cb0af416282c11ec61f0c7d5403b83ca221a003c4b7096600ec0328d451aca1a7415e907b000e307416280d50f863392032c4b7096600ec00584af0b1a02b478c849b1b5e0af400383db0a72368c08780651d1639d41af85ed0cb502b683d82bd000e002c30580ad0d5a01940788e8a815b182c005921680e712ec031858d0966280c00982bd000e01cc7da8ea105860b047b38fc9050e3f9a039c4bb1b8e163425780bb017212ec25b84b3140602b480f8daf057a002c1ed907b1e3214e443b8a530ae213840f48cfb10460df403940ad9b8e0af411a80b50912143415e800b047602b467d40b587b60f8c30c40ad857a0df489b8daf00e740447e49001205e195c38e87870745018e25d8f0b09663c0425b8efb00de0af4039856300c63b9a039c0b501760af42c685f70c1e01cc01a8f091dc214fc06c80770e3a43d471e80ad06023b9206cc45b0902125c77b40ad9c7a11ec10e8ee480e70af4754921b1cd2064c77382c1058a3b943e18eda80cb0c0491c4051927a306a009c0130756002c25984b7097602ec25782bd00ca371c8148fe7203e0f6c056853901b23b3c03980511d4200347a580f302f207941af821b0d5e170c75b84991e3101ce00583db10ee14e406c8ecf1ece01cc15e8fb50586001c750407386c23d9c2fb806f1f0e087c23d90f50e3a01cc7a580f303ca208c14940d99b8e0af4083921b0e423a847b382c505863f247da823b226d02b625b84bb203e3f9c2599029016a02ec15e844908be404401c80770e3a43d406c810702ea486c75080fd1ece0b140568fc881fb306c835907a81b312ec25b901f096640a41ed8fe707560af476780d900a23a840068f4b01e605e40f2821b09ba21aa06cc4bb016a112425b901f08be404401c80770e4a1ebc8178f670bbe03647e4830d0275036625d8f67016a112425b901f08be404401c80770e3a43d47f380bb015b0a047148f8680cb004c25d8f0a802701bc25982bd002601947738f0100c7018c77282c1057e39a40288eda80cb004c03784b300ca0af47ef80631d163d6c028c051026d0196009800b096612bc0328fc5015a3eac18080fd01e6036207ec29d01b344ec7fc40ad9b660eac15e82c1057e3a747b180e9244e12a47fc83ad1e8a05e40f2882480cb0af400380ad096e12cc01d80b500ca3a1a006c167001901960198fc71b5e3c647de848b08b601943e040ad896e12cc01d82bd061a02b40038daf1e323a7c749807d08b6195c39287af0c6217dc43b84df0cd502b615e806f096e12cc01d8063016a0b0405640d58582349407840ad9f6600cc6d78f191f42122c32b80658e3e45cc04b40638f86472a01dc2bd202e3f0401d8e97058a0b047b087c31f4d00ee15e8006802b19dc2fb87b680270af430e400d80761cd4039871f22e643540eb8013001a12cc4d8810d05860052006c08b00261124056800d03aa036403987230ebe07f42d6871f22e6075c245873500761dac38e853706120ebc253806300ca3ee456684bf1fd211547ee40658b5a05dc2248acd097e0a047c084551f110056039871f22e6075406c87230ebe07f40eb873500761dac00990d50e3a1e1c02f80bb0b2612cc2c789b10f1604ac4b7819507520eba009c08b001a075406c80730e461d7c0fe871f22e6075c88187250f5e1c5486a871d0e6a00ec3b5919300ca049c0958015002603fc07e851f2036435c246825101aa0ebc16083090c7e48ac25b859321ea099409440d583aa1dac86b90f50f0e017c0de82c724e212dc2c980d505421804094c129032e1b1c3198608832f1a3435c86330c0d04a631785cf0d921af434c40d585de0ea2032c1d501b2) (ReplayFast.packedGroup 6 0x117428c411d9b26034622d8dc2814300e401b8cdc812f025c2dc8bde812f113422a8bda80e3297452c865514a90026038815700121a8459e407180121a7403880d1023901c6004827500121a7437786148013002435986b100e2025c190800502a21ac4359800520ea056a04bc01d00120284358866b012d028600480a10d42442c0adc69b0d661ac418b86b501220c2c6f040a1803a002435986b10d3e01c40028621131205dc050815a82ef0ca418d880082b71acc3588317000a1a844f784d705f20bec5f583650bae0a1c6758d8904963852038cd6906e6007400486b100e249340bb40719ad20a34140815b003a01c20bbd063012f166c6e840718d6200445f6801900e200dc68486e50d421b743718d8506da1d940aa876922e6025c3a28173810a370a04bc6b30d621ad417891251b32308404b848b07ad05460438151249a0f3209bc5ff10c9002609b86a10d620cd400e817b02e634240bb832306561bbc6d58603001237420b9c335026e1ac400e817b064605cc37786a102ef055c1b641738656002467e41678d420db20adcce9050e35a20a5c0570ee504de141827b05f60cac14083371aca2f4c6b4813708ba04ee2748018826f1a8466a8d6900fa049492680d302ae0d9a096c54b217904a61cd85910aca431434086910ffe0e1a032c39b0e6d006600c83750da2006600e899f00ca2244096812900322bbc0fb8ae7154232da094c57f00322bbc0fb8065112204a43f48ae6825304a45338a150b5e2cea096c01915de07dc0328891026e28541a4812c826f2bbc0948a6707362e4c09d894c825b0e445798ae68253019444886c3025a285409481f715de2b9c04c8137004635e43e541378d8604b450a8ae715de2b3c0328891154e449c0a58ac282532b9c0968a150d8602640358137025a285403288910252210c43a840d15dd052e094881a826f1b0c5678aa700ca2244561912715dd04b60328891133e04b44a6813715ce04fe19f83571ac6462c08d8191048207740bd8dc521a61b9c3248edc826f04dc4a6412d933e0cfc03286c306ae462c08d824108d613c2095cf830c6a2ad40bd40bf82360d5434a919b17ed019609584f503ee267c09f894d04961c0403283490daa1614096858d017e2adc1ad923f105102fe27a8701017e33b446b83d914ed04b6095858500ca04fc4a684f503ee1c044cf86d5025a2b0c0a58ab7017e2a9c573904709fa1d9a0a5c12b0b0a13d40fb899f027e2534125812d158642341ad819102363474414413f825613d40fb899f00ca1b540968ac3132a2adc27f866d09c62a9c1eb901b010a3772095c0650132191c0968ac3159e0194577859102562a8405581470e561352095c12d158624b40954065827e2534032899e827f267c50a813b803204de52581f6825b267c096885f025a25340a681f70496229200cc5dd003104b64cf812d00cb2b9c50a864723160904195874305b605ec2858064825b2b9c04081f7069222d2095c01b156d04a62c68aef143a22446b98d7902f5036e06d82c50625049e18f8a0100fd00a62a68028822b462c52a4113948e092c4c240139936004c61c8e82821f402408940f18afe4502061c5d320ca192c12b802f045e17d2040c0b5010248bc3c6825b055a130419840b58d5648ca040c6b320ca192c1a486d515ee174c354885d0656096c1708053074e055429f40798da604b408a40658536236202dc01d21c229c2021c1d305d205cc3af80f0803b016c00e804311ae0f9c5df811b04de1a44346807d21520d5c2f089e080b70074021807d21520fe42f58241018601f43648559003a09bc3a78a0480870074282908b047a046c46a40298aa60f1a00ec07904de1ae4348868d00fa1b24854801d1682066c2a68ae3016a01945c8401d80fa1b24854801d02922b7200ec43b04de01f4364805b005242a408780790d1a0074021808109ba049a040c5850882054c7479177234e1a7c35286e90b7e052c2c28081038211ba021c10f00b600a4220807d215201e402186c904de1a34326812702a63a3c6df85a322a9049e2a888c11926237a00ec44100f2495400e890880b73e0c03c4029888201e402d86b30c961744014801d0c56095a02dc07d215226fc03e90a91672110403c86c904de1a44346835711de178408d808504820f9c00e827500b6236a087c07d0d9242a435f8597021e152208bc219197d01e6021807d215201e413786b9024e045c03e88ef048209bc34883570d1a1b24854812902921e6c46087f70bc214744ae4129808601f436490a9169615440a48920824f010c2ad807d215201e409390331319049e03e90a91255043e0a9903f04c502d63f085e080f301e41b886c300fa1b2413786b921521afc2cb89b5116501e6361807d0d9242a42a4405586e22d7a021c0b500860d2403e86c92152043c03c80551eea2b72021c04309c602d4087807d2152010c364876100c601540938aa915d22ae43ec8a16824f153457d8b47044e3dc2087c04309ea01f436490a903ee15342ac8b39121e2efc46b922909c6017205ac4e9008501e613786b900fa1b248548ae311e6153491b8b41003625ca021c07d0d92010c05a85eb048201e42a9874f063d01e605a804304de1ae403e86c92152043c5c1855700f1043e03e8043016a17ac12090a923be030e3a789a080f3))) (q (ReplayFast.packedGroup 6 0x2e646bd824b00a500f6028807d0d621acc01b811d0066119c01880090d6a1a7c01e805905fe205c513809080b31ac43598b9900121b8c16d89c10f6a33aa01ec0510d62010c01e40538dfe3372021c61b106500f602886b10d661a6c18b8037023a00cc233803d00861ed46ce40438a3a0e6201ec0510062002435886b3053200dc08e803308ce12fc35086b5007a0bfc03e881706c2291c048819b072613ac0b2816d17b2316201ec6b30d421ac400e81b2806f0474018803300a2119c6728d930bbe016401b86790f6a371a01bc6b30d6201f45cc4033806636bc6d9811d089200cc5f380091a8a00c4672803710a61c74876845f1b4a016402883cb0f2a03dc2fb81931b8d00ce08e845f001204940298033012e037406d8ca4806700c4019811d08be1acc35a803d054a014c09280df008600dc0508d0b0d6a441c0dd8159196a26a46ba404381be017c22f86b519be12c405080351866441c0dd8159193a010c66c403380a60494018811d08be01dc04b80e919be300401980a081d301dc224803710a61c7c8b980a102863052050c4490331025e018811d0892002404b403d80a604940188051023a117c02c82710892002424584d1094a01dc01e80979a7a295c668403d80ee00f466f8177180100f601b88530e3e45cc01e8c150f2a17dc2fc866f1849014e092811d089200c400480530916125c2528ce31a82028460c4053824a00c4028811d08be0164138844900121acc35a809701d210a40298da119c63504212803710a60f1438e872321da1d7c07b8dbd098613dc06985ad042607345248cb8812f0494018811d00b209c422480770012025c6718d41183211d48f18142812f1b9435986b507aa025a092c05904e21b9435986b5024a2f8c1ea8429092e025e04b891918d621e40e5412582d600245e7811d08be04940c280e922b213dc15e85ad04262f040ff8bd6830b047422f8bdf00622f140048bcf08922ecc33a814282d7047422f8bdf079604940188bc500122f3c02c844900a2122c2528bb3007a1cb48a28bff240e2fc42fb8184823b014435986b1023a00120a8cbc50bbe2f6a027c009009e302c60082bf180d01660188058824b1a7c925405180a20476018800904ea0a4a084ca4d168900a600c86b50052049202bc6e50dba1b8c00c815102d2015c06bc0850e89014602880311b9636140f08bed19d200dc0048d4d05d2037c6e181091b5641640a8866b01ad042622984b701f9036e00480df00ee06ec0428c3a81af00245f68d4d19d236146e58dd101be00dc17481e1097603f2050c905007901de00480df01ae302a02cc009052501462608031001201440228d9917da353467480df00b203cc3cc85bd09ee112424580770e3e45cc3b1803d184212f46dc83c907ee1b9436e86e31b8614740dd874480b300246a68bed006233a406f80511b32011466280a10e4a1e1402c8292814301dc03a811c80b300246a68d85075a0ba43508d270e72036c69582bd18420bfc15980e9002e0e4a022c0a117b601145e24051a0b200c40048bed1a9a33a46c28dab01be00dc02887990dd616f422488c700ee122c252871f184245cc01e405197da00dc0048d4d05d233140e98051096236e4214922d184101465f680091a9a037c0b580fc8063014402c8169006209f4358869d0c2a00740bd866b021105ae2298dc2821333f48c3405180a20dcc018405180621a740288c9900620424028816b0d621ad413e807d02f606e404a416b8d661ac40d5830a82b717fc0bd4095988e17fc61a405182d604240ad803100121acc35a8be71a8a364c06f80390cae1c7c8b981bd189a09f460d80511a06041c15e8c71012a30740dd87bf197906f635986b108820c2a0b5c10902b600c4233816b21221a8435a827d1836041c1b6416b8d6a05ac0dcc27d183606be083816682d7066c0b6816b02ca31146148c2f04fa30d40d786b30d421ac435a844101220c5c34d817b09ba17ec5848c5307320fcc01d81b38722291a0d7c441079d066e35986b1088217020b9c0090d6230ec0b5807d002104260ad84490062002437286dd0d6a1b8c0d7830f17da35346e1803902e61d14429871d220a066c60d8107021231dc64b81650f39066e0048d4d02ea31dc13e8d0902fe066a0d7c46702b506ae34e8c9882b700640ad8bed0347054408e419b8f7e33120adc15b0032065e22d845717cd056e00c8bdb02a2364a04bc6b30d6a0f5424b8424806300c45e98d5900b2056c6b481691aba025c2fb85f91ada064e2618185860619ba0bbc0330331025e6ac805902d2357422a80091a62037c37286b30dba1ad4371809722ea0f546b0871b240e22fc3d18edf0e4e05644084097801234c406f8d59092e025c63f8d6082d31acc35a845f0ee5056e0048296806300c400486e50d661b7435886b50dc634c45e98d6d05d600e414b8d69045a19e422d8d7b057a076c45f8d650a3a33fc438403180120a5c0ad84c3060600c40b481850cdd05a61f3846702d100c6116815b07ce00243598177032609843e181db006234c45e98c0f1a2601bc16088aa832b002436e83bc8327002437187bd05b906162fb8d69001234c45e98d5d1ac200e43ca417787ce1b9437184ad0d661ac413a8d69181e35842468b0882b700243da8296812f35642528c0e80df01bc04b844e82a3) (q (ReplayFast.packedGroup 6 0x7740bd402980c62da432a800716b645f403589630052171c35585d30baa079c63c8a328053001c8638b5a8017090401b400780c6001c4b1800b006a28ca005c523000f001c4e480430156193400582dd0fbe0a1c120918b1ff628ca005c063053646645b44007805228cc003800a806f462c4e440359a662da2018c2051d7100a62918007800e018a00fc0010df643bc5ad40078c9a001a00bc3f1027500561f88018801b018c3fa8b688017258c004ca4b1391001e6838b68800b270c2e985d50836079a001c0230a45000634f86e30d6a1ac436e86e50002000c0058005010e118c7e58541010a01246298c470e8a0f3c0044005801a001c00180010d661a743588017002a001200bc0070002060400586e50dba1b8c06b4015850a184a005c00300021acc34e86b1001600346e180050c260a146b2400d800600e2005c00108c6370c0018dc70d6236947e585f910c900262fc817a80070004005828b003a002c000800d00060a140044003810a000a006c01708c60002001c017003a002c0008003050a118c004cd031b861a743588da50c2a056a001c00d0006000435a800b050a06bc8fe40038dc6002400a82e1001a005c00e800b00021b94359869d0dba1ac435a87450006224c14284e9194227ba00ac6b1003a0034008801700160004359869d0d6a0a1400f80290062005461985df04be13a4650866a802b000435a8049002900c600086e50dba1ad4371874503760124662816318ed00a600086b5188a06ec0248cb102c6319a00fc1ef00010036006801780160dcc00b4003801230cc61d82c50005005e00b80010dca1ad41a34017803a002c00080090d621ad437180eb03060a2c0be80891a3e007c02682e1002e22a4842804e802f1b8c00482e10dca1acc36e86b10e8a30cc61d8c450006177c162896c802b002c00086a106fd002e0038001010e000435a869f001647f408384630a8100360438000800f000400c8d69000e356402681691aba11446b240079ad2006422b8d6480030004018800d0dca1a7c26f8007118a15d2003c0310dc6002400684e90dba1a2c3508029099e001a000c001001a001c01880090dba1b8c34584ed0602005a000c0150d3a00a430a86b100022f7c5e4813717d90006018800d002a00a400386e3089219dc00486e50d661b7435a803b09da137c00b82e3052608a415e82dd036e00dc6bd8035186a1d1404a80008077003400a84668073002462b4029806200342768007098209c4069800703da005434f8540802b00540b3803100121b8c36e809b0d15005629d8006801b003401c80290062138c00a400d801a006401d80288073003434f8007003200a422980390a8200ee22e80568073021435a86b111c614ec62381751ab900a60068029177601640428bb702ea2f4a014c019027a00a45ed819717d900a600686b30d6a1a7c042854102962eda006cbe7000e002435986b5001a00a46a28d93083a37b41e9853b09163074530900918e2313402f8ce48053034400c401580321acc35a841d00dd00366d2801908aa370a003c69f0a7a001c00c805300621acc35a800d09c610740d1400d80a6001c00c81a3007200540038053006219dc00486b30d6a107425283d309162984804810f23b600a460e8c4d13a20034171820b197900e6003801900a600246a2845d1a9900566e080070032014c22e8dca800f1a7c29e869f0a7e00c4004845f09d213b403a80530cee001c6a48d951b96360406f82e90cae1c943c283190f8a0eac660817923fd001e018867700a601d427684e9001201f422f84d9000e35c469a8cad1b0a037c32b817903ca1c9410d83250f0a0eac1718318800f00c433b805300ea13b427480090dc61b74345807d027a11240f08091007200546a280df05d235ec00380fc802b00c400486e30dba1a2c27484ed00ea014c33b8015198a35340bc81e50076086c69583ab09b608ac684401580a600e401880090dc61b7434584df09d213b42248075002a32940bc803b09b605cc6878cf1037601dc49a40158072078409e867701be0ba432b80fd0e4a1ebc00a8097010a014204bc6b30d621ad42a281030b262b24319409188be002469c8cb102f2079401d84db0436346c67c83ab045501f622f84490012037403e8d391b2605b48f28d71240a1c9203ec00904d235146e186570e4a48146be407580a600c433b80091a6201f465480911aca3c8422f8d5900ea1c943c287c51aa9024600c807d00a61b9435986dd0d621ad46b285c508b2114c05e8d591aba052c0c7407d8062014c13581951aca01f400c845308ba015c6ae407d83ca03cc274821b02e2002a02fc2c502b9014e34f853f00a62f9c02cc009179e00c435886b50dc602145db8107224a306c5d982e1178a0b1444982210275014e5e9817521222f9a028c05102fe05d462c4051985e05e46144045803a2a5a01ec01d002100de0048c3b010a3512019c07d13dd00c608e803308ce1104018800900a200cc01b8bcf02a20a4c35986b100fa2e6433c819317e100de028811d0066119c01880090d661ac435a80371a8a334469c85df0526323c03e8b99087200f440b8090807b1ac403e817b00121acc31085090cb2354201bc03100120a4c08e803308ce110401b811d089200c4019804500a21acc35883170d3601f401e867905d6) (ReplayFast.packedGroup 6 0xd2050c01d066a042401a859b0142174421a8105803a0cd42cd86510ba200d419383330236048c008820d10de371486986e70c92229a050c01d066a00d4084859b0ca2028408d812304ee0042050c01d00020c9c6f091af0032251c1f8824b1e5500d600e89f5006a1062024c01d06de02848b28ef30222477c0bd833502ae01243358a31087a0f32050c11106de09b413d8283020a045c2f884010826211c050411786de04444b0828304da0ccc0aa8157104e474421e846682230dbc19a84f10c922f0c0aa84d2821f24ec00341038a0e001a07ec6d50692014203ec07d09a503de32a8471199240ea079c40301e502e61958816816f162c0d281a9070902b60d08abf1955027623480958ade001a048c75b000d020e0ef813280730fb400c40138db61b6436a82bb2102071a000c001010602da000c083150a00e44ef800100222de40098094807300040088b790122291c0418a85173a04440098039098a102400c85550b61000605c8083150a0dc4056809d15be000410483be813b2e742628b79013a16c2056c08303b22a12048c0b9010602dc04c8b7913be0244008809581fa001a048c0f70107277c04a8b9d020602440418b66812302545ce810301222e644b689a5172902560878a4707562e7404a80ac821f0eac5598b9f148d041e891801881fb320c08b40f7886e2a1205cc57f00262a144ef8b9d0172291c5598b3a8173004c54289d3020500de1cd8b3a80271b4c2bf80b9006e019c0098b9c80cf191438180528027019c05c8099154a2e540098371041a2e6432a83bb031a0c8415b8f951f323a24334403780ce2de401c803680cf019c07b80fd041a2fa408d810e81fb291c4ef811d073103de5ce80b916f206a43028cf501fa0834486406796ee143400889df00362cdc0918067020d032638180f680cf15fc0d48a89135e1f3c4a581010529004e00980378132291a009c01116f20444283896d0afe1b4c1be803908120dbc68280370192004c26383cc8027004c1dd81bb036a019a08ec90d0246045e00d8b3681730eac05bc6c3150902b6542896d06fa38541d789df008f3e2c8c5403986fa2e7401c890d0222045c100403992da0df44ef833f2316011c5428ab300720eba023c9df06e60e6408d85ad06fa0834056804702a602e2056c3eb041a02b42788087017102560818a47016e0eac08e81f113be0e6439b809502362c1208ec1031be6291a081c0b701320ec45bc89df03e2040c05b83ab023a025467a411d972a2c2c37b8dcf0d1e046c8238d4f000d02de1d58ab3016e006c04c40b787562acc1a48476812b2de454289df0322025400381a910b2291a04ac59123624312041c08313a606840d280b7055a0d4a041c19113a6001c585808300362cdc7558b948107020c327809193a6001c36a809516162e545ce8b6703222a6481d817b09fe043459b408396ce16140488b9d01062e645428b0b13a62e5432a811d166e006c86b896c823b06447558006822f046c1cc89de82232cdc8d289de821f277c083c399148d040e2d6858d1036131207ec58b01fa02ac003803103521f3c4a580d308fa172207ec12d166d03de32380dc81e7105c42540eb803a2d22074c58b015600c455f839081c727d428b81231412378202cc05920ed009e8c583990482038a000c001004d037e00085a481bb000424240db800238ba06bc00108550346000889e8193000467d40bd800219b2050c001033d026e000875c812f00043ac409580020672048c001053d0226000892e810b00048b540838002403203ec00118e501de000905480eb00045ba407380021e02037c0010e7d018e000823680bf000440a4059800212aa02bc00120bd014e00086e880a30004357404f93ea0cfc52e404d94ba0e644fa404b94b201fc5038993126d012632890af0b3500ee8eb8039857e2d4201bc001205624e2003d0e1000d00d632a80b08053188c00c401f8aaa0062004c39b172d001e00e800916b600a401b85df0482007c01a8b6d0c8e0cac1708093000e125457e4035806a018c70f8b68806b00a401a800916b6272400c8241003e177c021853300221f940394037803e001c57e800916b600dc1f98072806f002401b8b5a806b00d40048b5b16da18a40038afd07de00de66b8b68806b001c57e800916b60fbc120801f0c8e0cac8af82e080532da40048b5b003e001c57e8d1900e5007e4e4800715fa00245ad896304960d541ad8695023617941f383f30fba2c82006c24b084d00260318009001a05045b4400d96d2002412d864b000e00345b68273030e2174195846503f500360048f8302f628cc0958a7912b2018a004c9c912c60034519800916da04fc5b4400d9f0a00245b6806316d219544b190d714f10026000864322d6190c4b18a33001205ec2e88e791602012c0a68b69054222bc3bd81168013258c0068a32800f018c0038b6d003e28cc0048b5b00d6020c5b489630fea05ea004c00716da00a438180090e26258a014c01f1466018c53c839b0012258c5c989c88013007c0048a32803f001c5b6800b16b6007c5b480290a461a24088881c805300040038b6d00162d6c29184df0032187c0bd8187047e0cac65580c91e3627ac425842280170004322806b22d5001e0038b5b00d619248be8029080a3acc5b48963146600d40058dc4806b)))) (q (q (ReplayFast.packedGroup 6 0x5cc03c8001019204b40b8839b21921bd423480b080c301e400080c90cee01840088035016a05ec02186bb1c8203dc051815e816b032433b803500f2000400890c908d201840b280b502e203d43f980b18df21a442c680b1071103d60648677006a01840b280b502e205fc1cd80f502e5059633b803500f20004008918f053619fc1838caa81ef193433e40618022032403c8061063e001c0008655219211c40bf864d1a0e18a426e801880c3001c03080c881eb34bc18f848b00f200048cb8019003605b40af850d01ea16c42c687771d8903d622091771b9102d600d8677006a05fc03c800102da057c00880b50dce01e4000918f2192346414d8469048206b416a8c9522be0b6205ac17f02da004403c800102be19dc01a918f1a323f8c24a40799f0601e4064801102f602d45fe40f1979a277203cc0f70da605c4064807909ea15e433380f5083101e611c80f700d605fc06480f100f21062078c31f01e20c7c68a858d0b6235cc6eb91df02f503c60b68dc90b6216dc2c681f11d8a11a4247849107ce024c0788b1a81ef006c0038171019205b427f80f7143a13d40b98129063d03de035817f000e03dc0b840f582e6256407a40f7883203240088035179603dc1c1904281db06ac008816502e20044064816702e606ac26680ec82cf0a241cd869118bd059601a88d902f5055e0a98859143a0562030c011224e05fc035801b02da1644000912b0032449c0bf8ccb08d219dc0ab898f0046018422f8ec10085055e00d912102d904b609685c9000e1b543238075003605b418f8945019104b636a864700ea3b2c3428b66824b1d9c000410987de0062076d18f000102fe0bf824b030102c60c8857681430d54064404986a22492023c1a7000d0046008801b014100460ab801102d6011c0b3830d075e055c008816b008e059c1868049073604b41a48391053602fc00088d1016102fe008816b00920e6c096834907260694050874d2099011e0ab8047014218b40008157013202c412580bf06b5011e023812c814302840ab80ed000e011c5d1812c808f00440b5804907360ebc02380b0814304240588049002205ac096839b172e0282084c0ed1746001a076c16901da00440b580490212055c04c80b1025a0e6c8c58f8b075d0426024855d032600440b580b1211a0644084839b16ce04b2084c01102d601240c98ba70762373c0be81f1023604940e1851d22bd03b6058801102d603b40248109073604b40b281b9000105960ab824b21ca05920dcc049002205ac0b480ed02ae04241cd812d069213d40b3877f0726064484686f1173505960ab8169049638dc2f2851d09c90426008816b02ae01241d883af184e07c4183816709ea000412583550d222a7207acf8302f503b6008816902d602c4084812d0daa012405e816701ea2e9c701817d02f63e0c0a4800101da00f207ac01102d602c41a482bd009205941cf839d072606440d2908d0e7616543788b9b07660c4407a83d103720f242af8479170e0fb4000893f003106e63f2881300790426008816b00920e6c2c28df303e21a1c058401d803a0422000c01d0001038e00e80e280970074025404d803a0132027c01d009d01c600e807081ff007407f4113803a044a09fc01d027d04ae00e812a8177007405d41b7803a22a20dac01d090502a600e80a882f700740bd41b3803a27520d7c01d0ce106ae00e90f681cf007407341a3803a27020afc01d02bd067e00e8a8a833b0074521419b803a31220ccc01d0b35065e00e8fd6832b00747b24193803a38b20c7c01d1e99063600e87f8831300743f34187803a281a0c2c01d14fd060e00e8af8830300744a8417f803a26b20bec01d162505e600e8a6a82ef007458a4175803a2c0a0b9c01d131505c600e898482db00744de416b803a2a4a0b4c01d1689059e00e8baa82cb00744404163803a256a0aec01d12f5056e00e896682b300744a14157803a25da0a9c01d12fd054600e8b888297007454d4143803a2ec20a0c01d162d04ee00e8a5c826f00745c54133803a2d32096c01d14a9045600e8a1e8203007449b40ef803a296206ec01d1451032600e89f4818f00744944049803a2eba008c0b1003a031c0248d2f170a2ebc71680c914aa0e64013811b162616d42d8883703e2480407780108193007421b80110162031c00380491a5e2e1400d8c831689031e06e80490afe06a43e7894b018e029401887d701a5031e06e8049018e15ac4d782af054d031e00e804901ba06a43e780c9018e1c5c2c6857f12962eac5d78101072633d478c8d731f6205ea06ec01d14aa037402480270161037600e804901ba15fc5a28a551626045410680b1025a024c24a8b8707ce37bc000412d9dd6072a08ac01d01ba2d1452a801110f602c206ec01b009300740588977009200041258f8502290126361801d170a3e1452a80b1067e0124381862d0c862d1406e800719060d5c2d9801081df0dc40c44049803a2ebc5d584cd06de05ec6b987710b1a38b400c8049127603bc0b04125803a2e145d78e2d0b61047600e852321de000208bc61f003104163e780d28143007452a8bab184e0ec44bb81f10e6e1b9c3434055803a0cd401a8327022204240828001049601548d1801080ab01540504111803a25ec4bb865512fd041600e8335021204142cd85d1086a) (q (ReplayFast.packedGroup 6 0x50409b81330192320c01e804f000200ac9298052809f161409b8589026603d406486e70016013c641803d0b160504050824100a605845dc85ee80a704cc2cb80391b1d00c6823801080170d240058392801f05ec63080108017003c1a486d500ee002a017c01103322362007c1a50322003c029803101121c6402f873b08d201d2005c1a50342064400780530062000c04486d5010a16a40058f850e0e1cec2348075005e0ac41a940858322017e00180850daa026406880110062003c02984ff003240ec0bc817f00be05da007c089001e09042f780058d560012007c0030daa003c0688098801f003c04480a30e0e00645df811b06b605cc7bb8418811300b4010c0890102008404640918182081c0d08cc6811b0324000801904960224040842706b60f9c47a80e681130004001808d0112148c0a040898112023601080010006148a044c019000203241258091084d00862c28003011a04a404480970d5a001c0b28521004203945ee8c691dbd025e0948392811b02340bf801900060004272808d0b0a092c1ad8427023614745de8182811b0004008801908e20234125874706aa0a6c34b833d13b5023600884710002000c2728019011a32dc20c409187ce0fcc46b8052811b11c43a3808d0586124c2748108811b172c2f18c2d09d206a200cc003005a054c1a48011018e2ff40bd8149021a00f40db816306b6378405f84dd00310226081809102ca215c0a3913281031b7c001811c80f30e4c1c8819102520a6c54f405f86920c341c8829b11a2000402f817b22b6004202fcf592061014e00186d502c605b402b80eb005a034402d830d00a6000412583490f75014e36a805302f617446e282550692032a029c00302c6015c07581330daa1aec32c805301a2016c386800106920e4c0d2816100522d4a02bc0030109014e1e38031026616446b74049807a00fe04181a6806304a40168031025602ba018c02d0daa03d402980031e2a001c2df81c7042e0e5441f815f106100b60018098804b081454a400380360d241c8829b055a012400086d5000602f40128129005a00440d081912076463c1a981c0805b004427f8133233203aa012c0030daa0094326805719e900960018049004a1b5405e800106920e5c008829b0b9618f464281c0805704cc0738ddc804b000c2c28025038e16141ca8393055a1ab41098147000d00960018585014a027c0128147028a0412012c10f000e03fc01540038092000400885cb000603d409483930d5a059423490a480072d9c0c88003004a05d40168010804b00c40018327004a017c0a88049000232ac57980108063000c02f8707012e00c40ba4003800600c60c880308007006c1a4805f032200940248001007e026c383801101d201e40758193000501e60d390bc807f164401f405f8322009403c803102ea164400d803fa11a060a018c025002211c452d802d9d5603e2012c02502820124000802d006203d406a801b02ca039c3bb4031804a00440a08471009200040a0848f0036039a016c12903220094008801b02823aac09940258156026c03c8707005a00942c1801b0156193421b80b6804b01e404d8707005a06942c5864d0daa084402f802519562074056838f011200fa016c58b015600c403c809b0c9a33d40e487cf12960ee4106802d07262114551835101e6441a024cf8300920204008806b02f6066464385cd02821aec31e829b0036060c27f8fed0d310126040808d0daa04a407a80bb0dda1c1c0a281470b7e085c0e3809f01a60ab402483970e321ab41a7816510da480a05dc0f5025202bc08780070d520f84325802b04ae31ac2f940af825203d40b34079803602ac03c80af1d961a143758cf4815f02ac03c858b00d613544c780cf0342137c0e48cf504060bc2019d0890d8606641b7866b1fd200cc03080af0c6a096c57240af80020c2c02181b0806700f40cc866b1fd205ec0578f99031e02ec0d58a99033a037c4508931000200cc1f38598833b06ac0e6819d0542048c03f854b1bc1076e36184f083af057471b841883ab06440b341d38732045205fc2411bba0f9c869800107e602fa0e1c015000100d601a81110496070a0e6c163018e21ec080406d8242046c10a8585038a07ac1b7806d0b460f320e1c0110222379403841c182ee19540a041bf8b96179466b8193034506f606f8094837700042e585e518be044a0dcc58d012906c61cc80ee822f05ec08b800081db00d407641ad81aa025200cc54f003106a622b8018834f151c00c41938c5200620bec55d0b5505ae2ae848682d315740d840078ae2001a0b3c573000d05962ba800682bf11fc00341478b3e001a0a2c5a1000d04b62d380068257167400341298352001a07fc513000d03de28a800681eb15fc00340df8af6001a06ac50d000d02d636980068163422409540a78d9603fa051c6cb0c5901e6323814680eb1924053406180c210640968061083205c403c8647002206d40bd8075000e037c06480610832287403c86610cbe05cc1cd82bd031a0c7c6f983af03f207cc06a40758192018420c8a1d02e60e6c03a831f046604a203ac0790ca2018420c864700ea05148ec90a280f3018420c8a1d02e601e400080c90146001c058817100220e6c37a90c90d221be42b0913e816301840968418814700440308419143a) (ReplayFast.packedGroup 6 0x1a5c8c480010c8605840a64009801a003c00b800900061f9403f803d004201a2004c05b001e003400b87e5007a0cfc00481370142008612080b90e8605340d381170d26000200bc0030042016a006c05b002e05b400681630006008601880dc801b005c0b684f50002003c006401780b6003c00b80c900ca05c41cd802109c605fa010c061019213d4010858d009101960308024802f13d4000801700ca0e648c5811b02460904125803d02a60bb44068d3a80cb016c00b84f5000216b433b83992316048c125833f1be6475c42c8b5101c2073c17283151c1e07f200bc4f5001e022406b810109ea005a02dc06d02e6016c00787e5007a13d40008065030e05cc00783992316046c274824b041e05645f48373017a10746ad406d80ca061c0b9805b001e1f9401e806d0002462c120824b02b202e45be8743022e1a4a036c173001e016c3f2803d01060532033c58d021d01960018024802f0034000400f801e005c0ac805b00de01cc0bc4017801e05cc1f3802b00ae061c036918a801f0f9c0158057001e03740b68031002e058a018c0090265005e06e80310c86029c2fa400f8056015c1f3801702e203241cd806500ce0fcc0008e79001d019600a814d0001005e0158057002e191c037806500e70f9c1f9885d000101be03584df038501960a080650229005e037802b00ae01cc00b87c680e701bc1f3824115ea00041f9824b0302138c0ad406f87ce16b401691a5007a01bc080918b04822bd40008083002901be1f3806900db09041258af5000101a68d28ce70079019e26f817e802f13d400b800080af1b5402b80890dbe1d2a031d18f0cf619fc15185df044a125202ec1930d25016609f800080a72ad40bd404b8c961aa407b88c9178d001e0b28521000d00967c2809900161b9c025802500a60324044800b0022192402e817f09fe40ec0c8805880bb022400586430831016623890e91759014e012800502d90096044800b0c9200440028025030601361a48078804b02240058643004a006404c86e70096004432486df007200f410785c50b1a305c0bb81c121ae05e2025c0d5025604a400340398246004404483570fca0d6c19e83e704822ff4869817a804b001404c80190022022400586490122190c37386df004a00f40a1813302960504186812306920ebc1ad8ddd06ae090412483e700720fa41a18f910722434c2f384d7011603340cc82f91edd0096002820f026605042e2858d182e04aa00fc2410496308c000401b853600ba002d0e1003e43c420a840f000a28740ed4005800a04e400f800508361f72002c505047a04c400f90ab003e141400d800501f9006e00f8025029a046c00d88d7080e289405a816b00f5006e00d908b007a00940258173020e0c7a012c01f145e228436d8025245204bc21c8a24804b141400f8a2f081e348c0aa810b059e239200fc58921c22ef42828001026204e401284090022007c46b83e7080601a4423826d19ae045c27183f50f5a01ba00fc001177a046c044801b003e422c01e804d00da0c7a026ce3702b605640808d8d02a500965de81390262006c044811b004a43c41f3804d0a69012e1cc804a809b000413688db02f601342cc8076809b00440638195036a463a012c46d00362ef409c908b0a0a009446b8a7521061e9403d80530a81009600d908b177a04e4044811b0a0a0094026895f210601743d288cb00f6014e02c836317e90136000810904ba00cc0298084806701d40ad401f803e43c2012c1d302fd007e044908b00c6007c0088d87143a00ca00fc063177a0224098808d009a143c0f8908b007a04e408d85050a7e14f409e83d3108e009420481b3003e05ba012c05d087a009413891e6809b006c04483e7177a04c40008505009a498429e80110b96018c02e8f190e5206f40bd81691c82330c2f284ed0345018e00d83e7002200042048092809b006c0448bbd0262000408d85050b1a026c04b80b500c601a40338073009a05ec6b981d680c72ef409881390136025c05a812d00c60ffc2368cd280c71414210884b0822018c8f3409b8036141406080cf03d607b466192250a821024201806900e6414204bc089177a04c40468169038e05f41f3801b000203148ab84090022024e50e81be811b006c46b88bb02420854095915902d2071a042c0c700ef0e64080407580020c7c525807e80db03240b88d8d02e5017e023811880a70494064817f0b6216342c8809d091d013e036804f0286011408d820f0b0a07140c8812901de216420c404f891600440278471026a447c0498806809f0044075811b02ee083c2c291b71d5500c65258000805f00bc0bd402180c2031c06484f5006200042c2802102e200440ca91b51eba0e2c23481d48093031c37b869103760042018c4f5006205cc19a8d2c80630e6c01081708057161401586e70016017c018818700fe16c47888048806303d42c28589009e017c018805301c6020c01e403181ea1614015805f211a013c018839b070205cc0c28c8306ae16c401e811b0316069a02fc04f0b1200ac373800b01ea037402d8133073600c2027c6e70016162c0bf811502f205048c5833f0dce2d448eb8065057e0602018c6f70d1e00c2015c58501ea00ac2c886e7001601fc0c2839b063e049c1d7873723160afc0ad402b8b1a161407a85890b16))) (q (ReplayFast.packedGroup 5 0x10643f28d2f007a19cc278400f8022001c00786351f06006a007c143001a003c0bd400d82ba10c4150800c801f1334003400d804a03ba004c1a7002a0172003c009001a003c003813302820044009804d0275004e0a5801302a60044186837d0cfe032401a80588027000c09d80c910f6462c01e8241002e0c1c00880130002192c7c1805305b5005e001813b01920e6408d918b048221ec01e814b00560ecc0f881cb038a02940c880111d56011c00980010e3248c2009c5dd229a18842998192800f004400b80130032003c015800702fe00dc08a4007803e001c000800d0caa004c00c83f31a3219ec1208193008614cc01e87e500c2073200fc01700260064015816d01ba065c59d4007801a005c0098019001e00ac00f817f022a060420588590322192c02580071d2a059200fc6550056007c1cd90e30dea2f2c37c84690d2216340ea913e803f0064080825b003d005e0098019001e00340ac8179030e05cc8c582410022195400b801f8c96195491885f51b8a030c1f387a12252019a00bc1732316018c0004013857a0094009800f02f2003401581870022195415090430c7a18fc5f7869508d216340ea838c802700444d2800c801f003c009802700c1004e008800f001600340048013054203b400b80210296007c818402184ea002401085c70b96000488b87ad00f90086007800d0caa31e200bc01103ba05ea009c01100120444006800f02a60564063840b001602a401580d521c611a40dc86f8801f002c06e8187001200340b8800f020201c400980170002044c5a980690336137403f40178c9217446e287d50afa26444238275222e1eb406d4013801601c40c3817b0e1a00045a9864902f600a4293816103a20e92007c00b027600340358001001e05ec021865910fe0904651881c801f01ac000800b02e2037409d8009001a003c034807f0022008c26e819a801f002c0b881870482207418d87df09720c1c0558c0d0766046c0f88013150609d41b6882b00a10036004800d0285002e040800a801b002420c8009008a03ac015800d006e03ba006c003005a002c1a48081002205dc01c803d009e2ff41ad80bf02f50026007805b001a0024015805700c2031c0648171063e0e6c0b6818d1be6475c6c681f101c207cc184803d11d205346eb80010092149419d859300820914047400980b6003400b8009001e0cfc8c58021026600ec0b140218fca00f41cc811b06fa062c0a680332316053400082470732047c020833f034e363c28f91890a02054c0c4815701b237cc3a980fa802f0024006800f0056015c06e807f02021f9401e803f1bba046c6c7851f00be) (q (ReplayFast.packedGroup 4 0x4ec06e800104b6239c052800f217a16c407a80d50b1a0254087893f01e1003e2a581a70ce600f2000c0090006003406e813b000e34bc03f8327001600040078115016605ec008803d06f208341e18013029e069a009c5b10b1a094c2c884690359004600080090006003406e800f022a0fcc0038d2f00fe152c6c1400f8012000c00680dd000e0c9c40e824116ee468c01e400d8012009c431800f0012001c001800d064e00441bc820d010e268c1474011802200040058677000e0eac01e887b231600740318182801f00240058677000e34bc278400d800e002c05880108013001c3618009001619dc003802d001a1334005867702f606640d780290e150036016800b0cee00240068241074a0044007803d039a067409f802f01ba048c05f400f801a0904005800706f2021c14c830700aa19fa006c02d000e0764009400981120024006800f002700f48d1918b01b9003e005800110fe05ec0a78006801b002c00081930865002600386c30112000412581010016058c003815b10f600f40ec80088017002c50e80068017003c00580ef001e00340138418801b003400080ef0832068c8c5400d801e050c077806b083219248c582411b8a05ec0068010801f05dc0758011001e000468c81a302ee0044075800f00023464120819f000e) (ReplayFast.packedGroup 1 0x186d10001000e1ba8001800a000400586770006031c01280ec80070184000c007001234bc001800d00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40338 : (runProg 6 (evenMask 217) (s40338,get4 s40338 0) p40338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h78 h84 h90 h91 h94 h95 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4374,(R (R Z7793 u95 95) u108 108),(R u1 Z3 1)⟩,⟨Z783,Z5516,Z783,Z783⟩,⟨Z1741,Z6046,Z1741,Z1741⟩,⟨Z2629,Z6799,Z2629,Z2629⟩⟩,⟨⟨Z182,(R Z4713 u117 117),Z182,Z182⟩,⟨(R u84 Z1001 84),Z5638,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1919 u69 69),Z6244,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6978 u108 108),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6428,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3304 126),(R Z7279 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z586,(R Z5333 u90 90),Z586,Z586⟩,⟨Z1459,Z5845,Z1459,Z1459⟩,⟨(R u126 Z2386 126),(R Z6590 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,Z7617,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4463,(R Z7830 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5543,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z6094 u116 116),Z1761,Z1761⟩,⟨Z2671,(R (R Z6852 u95 95) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z288 78),(R Z4793 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1032,Z5657,Z1032,Z1032⟩,⟨(R u104 Z1961 104),Z6300,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2953 121),(R Z7033 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z454,(R Z4902 u127 127),Z454,Z454⟩,⟨(R u84 Z1213 84),Z5766,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6470,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7364 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5362 u90 90) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1569,(R Z5864 u117 117),Z1569,Z1569⟩,⟨Z2431,Z6630,Z2431,Z2431⟩,⟨Z3649,(R Z7663 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4543,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5571 u127 127),Z864,Z864⟩,⟨(R u107 Z1799 107),(R Z6132 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6880 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),Z4833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5684,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6338,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3079,Z7152,Z3079,Z3079⟩⟩,⟨⟨(R Z515 u43 43),(R Z5243 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1244 57),(R Z5782 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6510,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3413,(R Z7470 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),(R Z5390 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5970,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u104 Z2495 104),(R Z6690 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3825,(R Z7714 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),Z5591,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z6192,Z1848,Z1848⟩,⟨Z2840,Z6898,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z342 7),Z4860,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5700,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2069 104),Z6376,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3202 126),(R Z7223 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z551,Z5287,Z551,Z551⟩,⟨(R u91 Z1375 91),Z5829,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2310,(R Z6546 u28 28),Z2310,Z2310⟩,⟨Z3488,(R Z7548 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5407 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6004,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6741,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4042,(R Z7756 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4406 u117 117),Z7802,(R u1 Z7 1)⟩,⟨Z790,(R Z5520 u127 127),Z790,Z790⟩,⟨Z1749,Z6056,Z1749,Z1749⟩,⟨(R Z2638 u179 179),(R Z6816 u116 116),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨Z189,Z4723,Z189,Z189⟩,⟨(R u84 Z1008 84),(R Z5643 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6260 u95 95),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u104 Z2924 104),(R Z6995 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4890 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5740,Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z6442 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R Z7288 u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5348 u90 90) u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6598 u95 95),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3608,(R Z7632 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R Z7839 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z5549,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨Z2678,(R Z6861 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z292,(R Z4797 u90 90),Z292,Z292⟩,⟨Z1047,(R Z5662 u127 127),Z1047,Z1047⟩,⟨(R u104 Z1966 104),(R Z6310 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2961 121),(R Z7049 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z5206 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5770 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,⟨Z3372,Z7387,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z635 78),(R Z5368 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1579 u27 27),(R Z5868 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2440 107),Z6644,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3668,(R Z7671 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4571,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R Z5576 u127 127),Z881,Z881⟩,⟨Z1818,Z6144,Z1818,Z1818⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4842,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5688,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z6348,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7160,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5251,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5786,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2254,Z6522,Z2254,Z2254⟩,⟨Z3427,(R (R Z7484 u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5395 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1666 1),Z5978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6700 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3868,(R Z7729 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5597 u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1871,Z6204,Z1871,Z1871⟩,⟨Z2858,(R Z6913 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4864 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1137 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2073 104),(R Z6394 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7247,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z559,(R Z5297 u127 127),Z559,Z559⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5833 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6562 u28 28) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7572,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5411 u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R Z6016 u108 108),Z1717,Z1717⟩,⟨Z2596,Z6753,Z2596,Z2596⟩,⟨Z4246,(R (R Z7768 u28 28) u116 116),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4418 u127 127),(R Z7814 u108 108),(R u1 Z14 1)⟩,⟨(R u78 Z798 78),Z5527,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1753,(R Z6068 u95 95),Z1753,Z1753⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6837 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4773,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5647 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6272,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4894 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,(R Z5746 u127 127),Z1202,Z1202⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6452,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z5353 u90 90),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5856 u127 127),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2404,Z6608,Z2404,Z2404⟩,⟨Z3612,(R Z7646 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z35,Z4502,Z35,Z35⟩,⟨(R u65 Z845 65),Z5563,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6112,Z1788,Z1788⟩,⟨(R Z2691 u20 20),Z6866,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4821,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,Z5667,Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6318,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7078 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z5227,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1224,Z5774,Z1224,Z1224⟩,⟨Z2187,(R Z6494 u28 28),Z2187,Z2187⟩,⟨Z3378,(R Z7430 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u69 69),(R Z5374 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5872 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6652,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3755,Z7677,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),(R Z5580 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,(R Z6164 u116 116),Z1826,Z1826⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4846,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5692 u127 127),Z1108,Z1108⟩,⟨(R u104 Z2057 104),Z6358,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7182,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u107 Z526 107),Z5266,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),(R Z5819 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z6530,Z2258,Z2258⟩,⟨Z3443,Z7506,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5399 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5988,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R Z6710 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4006,(R Z7742 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z159,Z4686,Z159,Z159⟩,⟨(R u91 (R u84 Z948 84) 91),Z5615,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1879,(R Z6218 u108 108),Z1879,Z1879⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6949 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5710,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2077 104),Z6406,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3231,(R Z7259 u95 95),Z3231,Z3231⟩⟩,⟨⟨Z573,Z5305,Z573,Z573⟩,⟨(R u91 Z1426 91),(R Z5837 u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2344,(R Z6570 u95 95),Z2344,Z2344⟩,⟨Z3506,(R Z7591 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z758,(R Z5415 u90 90),Z758,Z758⟩,⟨Z1726,Z6026,Z1726,Z1726⟩,⟨(R Z2610 u116 116),(R Z6760 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4291 u90 90),(R (R Z7774 u95 95) u116 116),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4455 u117 117),(R Z7821 u116 116),(R u1 Z18 1)⟩,⟨Z803,Z5534,Z803,Z803⟩,⟨Z1757,Z6078,Z1757,Z1757⟩,⟨(R Z2665 u123 123),(R Z6847 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z270,(R Z4780 u117 117),Z270,Z270⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5651 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1952 104),(R Z6288 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7020 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z436,(R Z4898 u117 117),Z436,Z436⟩,⟨(R Z1207 u20 20),Z5761,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,(R Z6460 u95 95),Z2140,Z2140⟩,⟨Z3326,Z7347,Z3326,Z3326⟩⟩,⟨⟨(R Z621 u14 14),(R Z5358 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1556,Z5860,Z1556,Z1556⟩,⟨Z2425,(R Z6622 u116 116),Z2425,Z2425⟩,⟨Z3642,(R Z7651 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4510 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5567,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z6124,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2738,(R Z6872 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4825 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5671 u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z6326,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7131 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z5234 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1228,(R Z5778 u127 127),Z1228,Z1228⟩,⟨(R u107 Z2230 107),Z6502,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7455 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5378 u90 90) u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1652,Z5960,Z1652,Z1652⟩,⟨(R u104 Z2482 104),(R Z6666 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3799,(R Z7696 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4634 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z5584,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6174,Z1833,Z1833⟩,⟨Z2830,Z6893,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4853,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),Z5696,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2062 104),(R Z6366 u95 95),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 Z3197 126),Z7209,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z546,Z5274,Z546,Z546⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5825,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2262,(R Z6538 u28 28),Z2262,Z2262⟩,⟨Z3469,(R Z7525 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R Z5403 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5996 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4026,(R (R Z7750 u28 28) u108 108),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4702,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u91 Z961 91),Z5630,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1894,(R Z6228 u116 116),Z1894,Z1894⟩,⟨Z2885,Z6965,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R Z4882 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5715,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2081 104),Z6418,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7272,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z578,(R (R Z5309 u117 117) u127 127),Z578,Z578⟩,⟨(R u84 Z1437 84),Z5841,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2377 126),(R Z6578 u95 95),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,Z7606,Z3522,Z3522⟩⟩,⟨⟨Z778,Z5510,Z778,Z778⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨Z2619,(R Z6783 u28 28),Z2619,Z2619⟩,⟨(R Z4305 u90 90),(R (R Z7783 u95 95) u108 108),(R Z4305 u90 90),(R Z4305 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4390,Z7797,(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R Z5517 u117 117),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1743,Z6048,Z1743,Z1743⟩,⟨Z2632,(R Z6802 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u84 Z183 84),(R Z4715 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z5639 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6248,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u104 Z2912 104),(R Z6982 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u1 Z404 1),Z4887,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1174 71),Z5736,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z6434 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3305 126),Z7280,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z589,(R (R Z5336 u90 90) u117 117),Z589,Z589⟩,⟨Z1461,(R Z5846 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z6592 u95 95),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,(R Z7619 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4466 u127 127),(R Z7832 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5544,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z6096 u116 116),Z1762,Z1762⟩,⟨Z2672,Z6856,Z2672,Z2672⟩⟩,⟨⟨Z289,(R Z4794 u90 90),Z289,Z289⟩,⟨Z1038,Z5658,Z1038,Z1038⟩,⟨(R u104 Z1962 104),Z6304,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2958 121),(R Z7036 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z456,(R Z4903 u127 127),Z456,Z456⟩,⟨(R u84 Z1215 84),(R Z5767 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6472,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7384 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z629 78),(R Z5363 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1574 u27 27),(R (R Z5865 u117 117) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u107 Z2432 107),Z6632,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,(R Z7665 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4551 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,Z5572,Z869,Z869⟩,⟨(R u107 Z1805 107),(R Z6136 u95 95),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2809 126),(R Z6881 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4836,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5685,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6340,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7154 u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z516 u27 27) u43 43),Z5245,(R (R Z516 u27 27) u43 43),(R (R Z516 u27 27) u43 43)⟩,⟨(R u57 Z1245 57),(R Z5783 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6512,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3422,(R Z7472 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5392 u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1658 u94 94),Z5972,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u104 Z2500 104),(R (R Z6694 u108 108) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3850,(R Z7716 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4655,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5592,Z917,Z917⟩,⟨(R u104 Z1851 104),(R Z6196 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2842,(R Z6899 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R Z5701 u127 127),Z1129,Z1129⟩,⟨(R u104 Z2070 104),Z6378,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3204 126),Z7232,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z553,Z5290,Z553,Z553⟩,⟨(R u91 Z1381 91),Z5830,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2313,(R Z6548 u28 28),Z2313,Z2313⟩,⟨Z3489,(R Z7553 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5408 u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6742,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4197,(R (R Z7757 u28 28) u116 116),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4407 u117 117),(R Z7806 u116 116),(R u1 Z10 1)⟩,⟨(R u78 Z795 78),Z5522,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1750,Z6058,Z1750,Z1750⟩,⟨Z2651,Z6823,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),Z5644,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R Z2926 u116 116),(R (R Z6997 u28 28) u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4891,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5741,Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7289 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z596 u108 108),(R Z5350 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5852 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6600 u95 95),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3609,(R Z7633 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4494,Z7841,(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z5560,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,Z6104,Z1768,Z1768⟩,⟨Z2680,Z6862,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4798 u90 90) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1049,Z5664,Z1049,Z1049⟩,⟨Z1969,(R Z6312 u28 28),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z5207 u90 90) u127 127),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u84 Z1221 84),Z5771,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2183 u108 108),(R Z6486 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3373,Z7417,Z3373,Z3373⟩⟩,⟨⟨Z637,(R Z5370 u90 90),Z637,Z637⟩,⟨Z1606,(R Z5869 u117 117),Z1606,Z1606⟩,⟨(R Z2451 u127 127),(R Z6646 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,(R Z7674 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5577 u117 117),Z882,Z882⟩,⟨Z1820,Z6148,Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6886,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4843,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5689 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z6352,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7162,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z522 91),Z5255,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5787 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2255,Z6524,Z2255,Z2255⟩,⟨Z3428,(R Z7485 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5396 u90 90) u127 127),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z6702 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3895,(R (R Z7735 u28 28) u95 95),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),Z5606,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1873,Z6206,Z1873,Z1873⟩,⟨(R (R Z2872 u117 117) u127 127),Z6920,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4865,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5705,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2074 104),Z6398,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3228,(R Z7251 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z561,(R Z5299 u117 117),Z561,Z561⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z5834 u117 117) u127 127),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6564 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7582,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5412 u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z6020,Z1720,Z1720⟩,⟨Z2605,(R Z6754 u28 28),Z2605,Z2605⟩,⟨Z4247,(R Z7769 u95 95),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4422,(R Z7815 u116 116),(R u1 Z15 1)⟩,⟨(R u78 Z799 78),Z5529,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1754,Z6072,Z1754,Z1754⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6840 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z247,Z4774,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5648 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6280 u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7012 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4895,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5748 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z6454 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨Z615,(R Z5355 u90 90),Z615,Z615⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5857 u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2409,(R Z6614 u108 108),Z2409,Z2409⟩,⟨Z3613,(R (R Z7648 u28 28) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5564,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z6114,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2692 u20 20),(R Z6867 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4822 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),(R Z5668 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z6320,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7101,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z5228,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1225 84),(R Z5775 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2188 u108 108),(R Z6496 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3382,(R Z7442 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z679 78),(R Z5375 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5954,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6658 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3756,(R (R Z7683 u108 108) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4622,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z5581 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z6166,Z1827,Z1827⟩,⟨Z2826,Z6890,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4847,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,Z5693,Z1114,Z1114⟩,⟨(R u104 Z2058 104),Z6360,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5267 u127 127),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1296,Z5821,Z1296,Z1296⟩,⟨Z2259,Z6532,Z2259,Z2259⟩,⟨Z3445,(R Z7508 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R Z5400 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5990 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6712 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4010,(R (R Z7746 u28 28) u116 116),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4687,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z5627,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R Z6220 u108 108),Z1885,Z1885⟩,⟨(R Z2876 u127 127),Z6953,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4877,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1146 7),Z5712,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2078 104),Z6408,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7265,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z574,(R Z5306 u127 127),Z574,Z574⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5838,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2345,(R Z6572 u95 95),Z2345,Z2345⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z768,(R (R Z5416 u90 90) u127 127),Z768,Z768⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨Z2611,(R Z6762 u116 116),Z2611,Z2611⟩,⟨(R Z4295 u90 90),(R Z7776 u95 95),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4457,(R Z7827 u108 108),(R u65 Z19 65)⟩,⟨Z809,Z5535,Z809,Z809⟩,⟨Z1758,Z6080,Z1758,Z1758⟩,⟨Z2667,(R Z6848 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R Z271 u14 14),Z4782,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1023,(R Z5652 u127 127),Z1023,Z1023⟩,⟨(R u104 Z1953 104),Z6292,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2950 121),Z7021,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,(R Z4899 u117 117),Z440,Z440⟩,⟨(R u84 Z1209 84),Z5763,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6462,Z2145,Z2145⟩,⟨Z3328,(R Z7356 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5359 u90 90) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1557,(R Z5861 u127 127),Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z6624 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3644,(R Z7654 u95 95),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5568 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z6126,Z1794,Z1794⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6873,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z316 7),Z4826,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5680,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),Z6328,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u90 90),Z5235,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1232,(R Z5779 u117 117),Z1232,Z1232⟩,⟨(R u107 Z2233 107),Z6504,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,(R (R Z7457 u95 95) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z689 78),(R Z5379 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5962,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u104 Z2488 104),(R Z6668 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3800,(R Z7699 u95 95),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z87,Z4643,Z87,Z87⟩,⟨(R u84 Z903 84),(R Z5585 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6176,Z1834,Z1834⟩,⟨Z2833,Z6894,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),Z4856,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R Z5697 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2064 104),(R Z6368 u95 95),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3198 126),(R Z7211 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z547,Z5275,Z547,Z547⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2263 u43 43),(R Z6540 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3470,(R (R Z7527 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5404 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5998,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z6725,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4030,(R (R Z7752 u28 28) u116 116),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4703,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R Z5631 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6232,Z1897,Z1897⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6969 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),Z4883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5716 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2082 104),Z6420,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 Z3301 126),(R Z7274 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z580,Z5310,Z580,Z580⟩,⟨(R u84 Z1438 84),(R Z5842 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2380 126),(R Z6580 u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z7609,Z3524,Z3524⟩⟩,⟨⟨(R Z779 u14 14),Z5513,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1736,Z6038,Z1736,Z1736⟩,⟨Z2620,Z6787,Z2620,Z2620⟩,⟨(R Z4306 u90 90),(R (R Z7785 u95 95) u116 116),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4403,(R Z7799 u108 108),(R u1 Z5 1)⟩,⟨(R u78 Z787 78),Z5518,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1744,Z6052,Z1744,Z1744⟩,⟨(R Z2634 u179 179),Z6812,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4719 u117 117) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),Z5641,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6252,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u104 Z2914 104),Z6985,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4888 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1177 u95 95),(R Z5737 u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6436 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7281 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,(R Z5338 u90 90),Z593,Z593⟩,⟨Z1464,(R Z5848 u117 117),Z1464,Z1464⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6594 u95 95) u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3550,(R (R Z7628 u108 108) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4467 u127 127),(R Z7837 u108 108),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z5546,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,Z6098,Z1763,Z1763⟩,⟨Z2674,(R Z6859 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4795 u90 90) u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1044,Z5660,Z1044,Z1044⟩,⟨(R u104 Z1963 104),Z6306,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),(R Z7043 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z460,(R Z5201 u90 90),Z460,Z460⟩,⟨Z1217,Z5768,Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6478 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7385,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),(R Z5365 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1577,Z5866,Z1577,Z1577⟩,⟨(R u107 Z2434 107),(R Z6638 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3661,Z7667,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4562,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z871,(R Z5573 u117 117),Z871,Z871⟩,⟨(R u107 Z1808 107),Z6138,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),(R Z6883 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4837 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z5686 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6342 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7156 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5246 u127 127),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u57 Z1253 57),(R Z5784 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6518 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3424,(R Z7475 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5393 u90 90) u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R (R Z6696 u108 108) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3854,(R Z7719 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5593,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z1857 104),(R Z6200 u95 95),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2850,Z6900,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z5702 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2071 104),(R Z6386 u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3205 126),(R Z7234 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,(R Z5291 u127 127),Z555,Z555⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5831 u127 127),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6554 u28 28) u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7555 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R Z5409 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z6008,Z1706,Z1706⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6744 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4239 u117 117),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R Z7812 u108 108),(R u1 Z12 1)⟩,⟨(R u78 Z796 78),Z5525,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1751,Z6060,Z1751,Z1751⟩,⟨Z2655,(R Z6827 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z5645,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6268,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z7000 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4892,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5744,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6448,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5351 u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5854,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6602,Z2401,Z2401⟩,⟨Z3610,Z7637,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4495,(R (R Z7849 u108 108) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5561,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z6108,Z1771,Z1771⟩,⟨Z2683,Z6863,Z2683,Z2683⟩⟩,⟨⟨(R Z296 u69 69),Z4819,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1051,Z5665,Z1051,Z1051⟩,⟨Z1975,(R Z6314 u95 95),Z1975,Z1975⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z467 78),Z5222,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1222,Z5772,Z1222,Z1222⟩,⟨(R Z2185 u108 108),(R Z6488 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3375,(R Z7419 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z5371 u90 90),Z641,Z641⟩,⟨Z1614,(R (R Z5870 u117 117) u127 127),Z1614,Z1614⟩,⟨Z2454,(R Z6648 u116 116),Z2454,Z2454⟩,⟨Z3726,Z7675,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,Z5578,Z884,Z884⟩,⟨Z1821,(R Z6154 u108 108),Z1821,Z1821⟩,⟨(R u126 Z2818 126),Z6887,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4844,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5690,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6354,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R Z7168 u108 108) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u107 Z523 107),Z5256,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5788 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2256,(R Z6526 u116 116),Z2256,Z2256⟩,⟨Z3430,Z7495,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z5397 u90 90),Z705,Z705⟩,⟨(R u1 Z1674 1),Z5984,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z6704 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3982,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4682,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5610,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1874,Z6208,Z1874,Z1874⟩,⟨(R (R Z2873 u117 117) u127 127),Z6926,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5706 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2075 104),Z6400,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3229,(R (R Z7253 u28 28) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z564,Z5301,Z564,Z564⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z5835,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3503,(R Z7584 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5413 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z6022 u116 116),Z1723,Z1723⟩,⟨(R Z2607 u116 116),Z6757,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4271 u90 90),(R Z7770 u95 95),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4437,(R Z7817 u116 116),(R u1 Z16 1)⟩,⟨(R u78 Z800 78),Z5530,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1755,Z6074,Z1755,Z1755⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6844 u28 28) u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z268 u14 14),Z4777,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5649 u117 117) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6284,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7016,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4896,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),Z5750,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7337,Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z5356 u90 90),Z618,Z618⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5858 u117 117),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2415,Z6618,Z2415,Z2415⟩,⟨Z3633,(R Z7649 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5565 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z6118,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2731,(R Z6870 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z306 7),Z4823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5669,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6322,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7104,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z5231 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1226 84),Z5776,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2226 107),(R Z6498 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R Z7447 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z680 78),(R Z5376 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1649,Z5956,Z1649,Z1649⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6660 u108 108),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3765,(R Z7684 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4630,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z5582 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,Z6168,Z1828,Z1828⟩,⟨Z2827,(R Z6891 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4848 u127 127),Z334,Z334⟩,⟨Z1118,(R Z5694 u117 117),Z1118,Z1118⟩,⟨(R u104 Z2059 104),(R Z6362 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7196,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5270,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5822 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2260,(R (R Z6534 u28 28) u95 95),Z2260,Z2260⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z5401 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5992 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4018,(R Z7747 u28 28),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z163,(R Z4691 u127 127),Z163,Z163⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5628 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1888,Z6224,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6955 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4880,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5713 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2079 104),(R Z6414 u95 95),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7266,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z575,(R Z5307 u117 117),Z575,Z575⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5839 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2346,(R Z6574 u95 95),Z2346,Z2346⟩,⟨Z3519,(R Z7599 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z775,(R (R Z5417 u90 90) u127 127),Z775,Z775⟩,⟨Z1732,Z6030,Z1732,Z1732⟩,⟨(R Z2612 u116 116),Z6772,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4298 u90 90) u117 117),(R (R Z7778 u95 95) u108 108),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4458,(R (R Z7828 u108 108) u116 116),(R u65 Z21 65)⟩,⟨Z811,(R Z5538 u117 117),Z811,Z811⟩,⟨Z1759,(R Z6086 u108 108),Z1759,Z1759⟩,⟨Z2668,(R Z6849 u95 95),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z284 78),(R Z4787 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1025,Z5653,Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z6294,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2951 121),(R Z7023 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z443,(R (R Z4900 u117 117) u127 127),Z443,Z443⟩,⟨Z1210,(R Z5764 u117 117),Z1210,Z1210⟩,⟨Z2151,Z6464,Z2151,Z2151⟩,⟨Z3351,(R (R Z7358 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z5360 u90 90),Z625,Z625⟩,⟨Z1562,(R Z5862 u127 127),Z1562,Z1562⟩,⟨(R u107 Z2428 107),Z6626,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,(R (R Z7656 u95 95) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z5569,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1796 107),Z6128,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6878 u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4830,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5681,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6334 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3043 u27 27) u43 43),(R (R Z7135 u28 28) u116 116),(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨Z493,Z5239,Z493,Z493⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6506,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7466 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z691 78),(R Z5380 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5964,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u104 Z2489 104),Z6670,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3823,(R Z7708 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4646 u127 127),Z88,Z88⟩,⟨(R u84 Z906 84),(R Z5586 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,Z6184,Z1838,Z1838⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),Z4857,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R Z5698 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2067 104),Z6370,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3200 126),Z7220,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z548,(R Z5276 u127 127),Z548,Z548⟩,⟨(R u91 Z1369 91),(R Z5827 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,⟨Z3471,(R Z7533 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z5405 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6000,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6727 u108 108),Z2560,Z2560⟩,⟨Z4031,(R Z7753 u28 28),Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4706 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),Z5632,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6236,Z1899,Z1899⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6972 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z395 1),Z4884,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),Z5730,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u126 Z3302 126),Z7275,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,(R Z5311 u127 127),Z583,Z583⟩,⟨Z1447,(R Z5843 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2382 126),(R (R Z6586 u95 95) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7614 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z780 u14 14),Z5514,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1739,Z6040,Z1739,Z1739⟩,⟨Z2622,(R Z6789 u108 108),Z2622,Z2622⟩,⟨(R Z4307 u90 90),(R Z7786 u95 95),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4405 u117 117),(R Z7801 u116 116),(R u1 Z6 1)⟩,⟨(R u78 Z788 78),Z5519,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1746,Z6054,Z1746,Z1746⟩,⟨(R Z2636 u179 179),(R Z6814 u108 108),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u84 Z187 84),Z4722,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),(R Z5642 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u104 Z2920 104),(R Z6988 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z415 65),Z4889,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5738,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6440,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3315 u127 127),Z7282,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z594 u108 108),(R Z5346 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5849 u117 117) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R (R Z6596 u95 95) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3606,(R Z7629 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4474,(R (R Z7838 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z5548,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1764,Z6100,Z1764,Z1764⟩,⟨Z2677,Z6860,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z291 78),(R Z4796 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1046,Z5661,Z1046,Z1046⟩,⟨(R u104 Z1965 104),Z6308,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2960 121),Z7047,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5204 u90 90) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1219 84),Z5769,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,(R Z6480 u108 108),Z2171,Z2171⟩,⟨Z3359,(R Z7386 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z632 78),(R Z5366 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1578 u27 27),(R Z5867 u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2438 107),(R Z6640 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3663,(R Z7669 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,Z5575,Z873,Z873⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z6884,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4839,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5687,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z6344 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7159 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5248,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u57 Z1254 57),(R (R Z5785 u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z6520 u108 108),Z2253,Z2253⟩,⟨Z3425,(R Z7477 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5394 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5976,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6698 u108 108),Z2507,Z2507⟩,⟨Z3866,(R (R Z7728 u108 108) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z5596,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6202,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2857,Z6910,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5703 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2072 104),Z6392,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3207 126),(R Z7244 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,Z5296,Z557,Z557⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z5832 u117 117),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6560 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7563 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z5410 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z6014 u108 108),Z1712,Z1712⟩,⟨Z2593,(R Z6746 u116 116),Z2593,Z2593⟩,⟨Z4245,(R (R Z7765 u28 28) u108 108),Z4245,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4415,(R (R Z7813 u108 108) u116 116),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),Z5526,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1752,(R Z6062 u28 28),Z1752,Z1752⟩,⟨Z2658,(R Z6835 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4772,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5646 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6270,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R Z7003 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4893 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5745,Z1198,Z1198⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6450,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R Z7303 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z598 u108 108),(R Z5352 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1490,Z5855,Z1490,Z1490⟩,⟨Z2403,Z6604,Z2403,Z2403⟩,⟨Z3611,(R Z7639 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4498 u117 117),(R (R Z7851 u108 108) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),(R Z5562 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z6110,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2689 u20 20),(R Z6865 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4820,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z5666,Z1054,Z1054⟩,⟨Z1977,(R Z6316 u95 95),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u123 123),Z7076,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z470,Z5223,Z470,Z470⟩,⟨Z1223,(R Z5773 u127 127),Z1223,Z1223⟩,⟨(R Z2186 u108 108),Z6492,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩,⟨⟨Z644,(R (R Z5372 u90 90) u127 127),Z644,Z644⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5871 u117 117) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2461,Z6650,Z2461,Z2461⟩,⟨Z3754,(R Z7676 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4582,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z5579,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z6162 u116 116),Z1822,Z1822⟩,⟨(R Z2821 u117 117),Z6888,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4845 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5691,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6356,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7169 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u91 Z525 91),(R Z5257 u127 127),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1279 121),Z5817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,(R Z6528 u116 116),Z2257,Z2257⟩,⟨Z3441,(R Z7502 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R Z5398 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5986,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2530,Z6708,Z2530,Z2530⟩,⟨Z4002,(R (R Z7740 u28 28) u95 95),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z141,Z4683,Z141,Z141⟩,⟨(R u84 Z947 84),Z5611,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,Z6212,Z1876,Z1876⟩,⟨(R Z2874 u117 117),Z6931,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4867 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1143 7),(R Z5707 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2076 104),Z6404,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3230,(R Z7256 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5303 u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5836 u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2342,(R Z6568 u28 28),Z2342,Z2342⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1724,(R Z6024 u116 116),Z1724,Z1724⟩,⟨(R Z2608 u116 116),Z6758,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4286 u90 90),(R (R Z7772 u95 95) u108 108),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4450,(R Z7819 u108 108),(R u1 Z17 1)⟩,⟨Z801,(R Z5531 u127 127),Z801,Z801⟩,⟨Z1756,Z6076,Z1756,Z1756⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z6846 u28 28) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z269 u14 14),Z4779,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5650,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1951 104),(R Z6286 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),(R Z7018 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4897 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1206,(R Z5752 u127 127),Z1206,Z1206⟩,⟨Z2136,(R Z6458 u95 95),Z2136,Z2136⟩,⟨Z3325,(R Z7341 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z620 u14 14),(R Z5357 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1498 u94 94),(R (R Z5859 u117 117) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2423 u43 43),Z6620,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3635,(R (R Z7650 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4507,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5566,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z6120,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,Z6871,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5670,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6324,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,Z5233,Z481,Z481⟩,⟨(R u84 Z1227 84),Z5777,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2228 107),(R Z6500 u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,(R (R Z7449 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z683 78),(R Z5377 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1651,Z5958,Z1651,Z1651⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6664,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3794,(R (R Z7693 u28 28) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4631,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R (R Z5583 u117 117) u127 127),Z897,Z897⟩,⟨Z1832,Z6172,Z1832,Z1832⟩,⟨Z2828,(R Z6892 u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),Z4852,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,Z5695,Z1121,Z1121⟩,⟨(R u104 Z2061 104),(R Z6364 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3195 126),(R Z7198 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5273 u117 117),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5823,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,(R (R Z6536 u28 28) u95 95),Z2261,Z2261⟩,⟨Z3447,(R Z7518 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5402 u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5994 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6721 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4022,(R Z7748 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4695 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u91 Z958 91),Z5629,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1893,(R Z6226 u116 116),Z1893,Z1893⟩,⟨Z2878,Z6964,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4881,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5714,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2080 104),(R Z6416 u95 95),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7268 u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z577,(R Z5308 u117 117),Z577,Z577⟩,⟨(R u91 Z1430 91),Z5840,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2347,(R Z6576 u95 95),Z2347,Z2347⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩,⟨⟨Z777,Z5509,Z777,Z777⟩,⟨Z1734,Z6032,Z1734,Z1734⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,⟨(R (R Z4299 u90 90) u117 117),(R (R Z7780 u95 95) u116 116),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R Z7829 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5540,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6092,Z1760,Z1760⟩,⟨Z2669,(R Z6850 u95 95),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z287 78),(R Z4788 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1027,Z5656,Z1027,Z1027⟩,⟨Z1957,Z6296,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4901,Z450,Z450⟩,⟨Z1212,Z5765,Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6468,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R (R Z7360 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z626 78),(R Z5361 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1563,(R Z5863 u117 117),Z1563,Z1563⟩,⟨Z2429,Z6628,Z2429,Z2429⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4539 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,Z5570,Z859,Z859⟩,⟨Z1797,(R Z6130 u28 28),Z1797,Z1797⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6879 u108 108) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4832,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5682,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6336 u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3071,(R Z7139 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R Z514 u27 27),Z5241,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1242 57),Z5781,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6508,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5381 u90 90) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5968,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2490,Z6672,Z2490,Z2490⟩,⟨Z3824,(R Z7710 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4650,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5588,Z909,Z909⟩,⟨(R u104 Z1845 104),Z6188,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2839,(R Z6897 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),(R Z4858 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5699,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2068 104),Z6374,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 Z3201 126),Z7221,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z550,Z5286,Z550,Z550⟩,⟨(R u91 Z1370 91),(R Z5828 u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2306,(R Z6544 u28 28),Z2306,Z2306⟩,⟨Z3472,(R (R Z7535 u95 95) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z5406 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z6738 u28 28),Z2576,Z2576⟩,⟨Z4038,(R (R Z7755 u28 28) u108 108),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4707 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z999 84),Z5636,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,Z6240,Z1902,Z1902⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6976,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4885 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R Z5731 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),(R Z7276 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,(R Z5312 u127 127),Z584,Z584⟩,⟨Z1458,Z5844,Z1458,Z1458⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6588 u95 95) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3546,(R Z7616 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z782 u14 14),Z5515,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1740,Z6044,Z1740,Z1740⟩,⟨Z2623,(R Z6791 u116 116),Z2623,Z2623⟩,⟨Z4369,(R (R (R Z7792 u95 95) u108 108) u116 116),Z4369,Z4369⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40338 ok40338)
